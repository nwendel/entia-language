import Lean.Data.Json
import Entia

/-!
# `entia-ref`: the Lean reference model checker as a program

Reads a Core IR program as JSON on stdin (SPEC.md §11.1, as printed by
`entia core`) and prints, as a JSON array with one entry per aggregate, the
result of `Entia.Core.check` on the lowered aggregate (SPEC.md §11.2):
violated invariants with counterexample paths (the initial state as an index
into the initial states, then steps as [action, variant]), unreachable
states of the aggregate and of its owned entities, and dead actions.

`entia --model-checker <this program> check <dir>` uses it in place of the
Rust checker; that is how the conformance suite runs both implementations.
JSON decoding and encoding here are not verified; the checker is.
-/

open Lean Entia.Core

namespace Entia.Ref

def field (j : Json) (k : String) : Except String Json := j.getObjVal? k

def arr (j : Json) : Except String (List Json) := (·.toList) <$> j.getArr?

def nat (j : Json) : Except String Nat := j.getNat?

def str (j : Json) : Except String String := j.getStr?

partial def ty (j : Json) : Except String Ty :=
  match j with
  | .str "bool" => pure .bool
  | .str "int" => pure .int
  | .str "decimal" => pure .decimal
  | .str "string" => pure .string
  | .str "date" => pure .date
  | .str "instant" => pure .instant
  | _ =>
    (do return .list (← ty (← field j "list"))) <|>
    (do return .option (← ty (← field j "option"))) <|>
    (do return .valueRef (← str (← field j "valueRef"))) <|>
    (do return .entityRef (← str (← field j "entityRef"))) <|>
    (do return .choice (← str (← field j "choice"))) <|>
    throw s!"not a Core type: {j.compress}"

def fields (j : Json) : Except String (List Core.Field) := do
  (← arr j).mapM fun f => do return ⟨← str (← field f "name"), ← ty (← field f "type")⟩

partial def tagExpr (j : Json) : Except String TagExpr :=
  (do
    match ← arr (← field j "is") with
    | [d, ss] => return .is (← nat d) (← (← arr ss).mapM nat)
    | _ => throw "`is` takes [dimension, [states]]") <|>
  (do return .not (← tagExpr (← field j "not"))) <|>
  (do
    match ← arr (← field j "and") with
    | [a, b] => return .and (← tagExpr a) (← tagExpr b)
    | _ => throw "`and` takes two operands") <|>
  (do
    match ← arr (← field j "or") with
    | [a, b] => return .or (← tagExpr a) (← tagExpr b)
    | _ => throw "`or` takes two operands") <|>
  (do return .lit (← (← field j "lit").getBool?)) <|>
  throw s!"not a condition on one entity: {j.compress}"

partial def lexpr (j : Json) : Except String LExpr :=
  let atom (k : String) (make : Nat → Nat → List Nat → LExpr) : Except String LExpr := do
    match ← arr (← field j k) with
    | [l, d, ss] => return make (← nat l) (← nat d) (← (← arr ss).mapM nat)
    | _ => throw s!"`{k}` takes [list, dimension, [states]]"
  (do
    match ← arr (← field j "is") with
    | [d, ss] => return .is (← nat d) (← (← arr ss).mapM nat)
    | _ => throw "`is` takes [dimension, [states]]") <|>
  (do return .not (← lexpr (← field j "not"))) <|>
  (do
    match ← arr (← field j "and") with
    | [a, b] => return .and (← lexpr a) (← lexpr b)
    | _ => throw "`and` takes two operands") <|>
  (do
    match ← arr (← field j "or") with
    | [a, b] => return .or (← lexpr a) (← lexpr b)
    | _ => throw "`or` takes two operands") <|>
  (do return .lit (← (← field j "lit").getBool?)) <|>
  atom "all" .all <|> atom "any" .any <|>
  (do
    match ← arr (← field j "each") with
    | [l, p] => return .each (← nat l) (← tagExpr p)
    | _ => throw "`each` takes [list, condition]") <|>
  (do
    match ← arr (← field j "line") with
    | [d, ss] => return .line (← nat d) (← (← arr ss).mapM nat)
    | _ => throw "`line` takes [dimension, [states]]") <|>
  throw s!"not a tag expression: {j.compress}"

def move (m : Json) : Except String Move := do
  return { dim := ← nat (← field m "dim"),
           sources := ← (← arr (← field m "sources")).mapM nat,
           target := ← nat (← field m "target") }

partial def stmt (j : Json) : Except String Stmt :=
  (do return .move (← move (← field j "move"))) <|>
  (do return .call (← nat (← field j "call"))) <|>
  (do
    let l ← field j "line"
    return .line (← nat (← field l "list")) (← nat (← field l "dim"))
      (← (← arr (← field l "sources")).mapM nat) (← nat (← field l "target"))) <|>
  (do return .touch (← nat (← field j "touch"))) <|>
  (do return .append (← nat (← field j "append"))) <|>
  (do return .remove (← nat (← field j "remove"))) <|>
  (do
    let f ← field j "forEach"
    return .forEach (← nat (← field f "list")) (← (← arr (← field f "body")).mapM stmt)) <|>
  (do
    let i ← field j "if"
    return .ite (← lexpr (← field i "cond")) (← (← arr (← field i "then")).mapM stmt)
      (← (← arr (← field i "else")).mapM stmt)) <|>
  (do return .fail (← str (← field j "fail"))) <|>
  throw s!"not a body member: {j.compress}"

def dimensions (j : Json) : Except String (List Dimension) := do
  (← arr j).mapM fun d => do
    let states ← (← arr (← field d "states")).mapM fun s => do
      return ({ name := ← str (← field s "name"), fields := ← fields (← field s "fields") } : State)
    return ({ name := ← str (← field d "name"), states } : Dimension)

/-- An aggregate as written (SPEC.md §11). -/
def aggregate (j : Json) : Except String LAggregate := do
  let lists ← (← arr (← field j "lists")).mapM fun l => do
    return (← dimensions (← field l "dims")).map (·.states.length)
  let lineStarts ← (← arr (← field j "lists")).mapM fun l => do
    (← arr (← field l "starts")).mapM fun ss => do (← arr ss).mapM nat
  let creates ← (← arr (← field j "creates")).mapM fun c => do
    return ({ name := ← str (← field c "name"),
              start := ← (← arr (← field c "start")).mapM nat } : Create)
  let actions ← (← arr (← field j "actions")).mapM fun a => do
    return ({ name := ← str (← field a "name"),
              delete := ← (← field a "delete").getBool?,
              priv := ← (← field a "private").getBool?,
              guard := ← lexpr (← field a "guard"),
              body := ← (← arr (← field a "body")).mapM stmt } : LAction)
  let invariants ← (← arr (← field j "invariants")).mapM fun i => do
    return (← str (← field i "name"), ← lexpr (← field i "expr"))
  return { name := ← str (← field j "name"), dims := ← dimensions (← field j "dims"),
           lists, lineStarts, creates, actions, invariants }

/-- Lexicographic order on tuples of states. -/
def lexLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && lexLe as bs)

/-- The states of the first `dims` dimensions in the states `explore`
reaches, sorted and without repeats (SPEC.md §7.44.3). -/
def reachedTuples (e : AggregateDecl) (dims : Nat) : List (List Nat) :=
  if dims == 0 then []
  else ((explore e).map fun x => x.1.take dims).mergeSort lexLe |>.eraseDups

/-- The tuples as a test of the aggregate's own states: one of them, each
dimension in its state; as `Entia.steps::reachable_test` writes it. -/
def reachedTest (tuples : List (List Nat)) : Option LExpr :=
  let tests := tuples.filterMap fun t =>
    match t.zipIdx.map (fun (s, d) => LExpr.is d [s]) with
    | [] => none
    | x :: xs => some (xs.foldl .and x)
  match tests with
  | [] => none
  | x :: xs => some (xs.foldl .or x)

/-- Checks the lowered aggregate (`LAggregate.lower`, SPEC.md §11.2) and
reports steps by the action they came from and their variant number. -/
def result (written : LAggregate) : Json :=
  let e := written.lower
  let origins := written.origins
  let r := check e
  -- A count dimension never reaches `one` or `many`: no entity has that tag.
  let empty (d : Nat) : Bool := r.unreachable.contains (d, 1) && r.unreachable.contains (d, 2)
  let unreachableEntities := written.layout.zipIdx.flatMap fun (list, l) =>
    list.sizes.zipIdx.flatMap fun (size, d) =>
      (List.range size).filterMap fun s =>
        if ((List.range list.tags).filter fun t => list.digit t d == s).all
            fun t => empty (list.base + t)
        then some [l, d, s] else none
  let dead := (List.range written.actions.length).filter fun k =>
    match written.actions[k]? with
    | some a => !a.priv && (origins.zipIdx.all fun ((k', _), i) => k' != k || r.dead.contains i)
    | none => false
  Json.mkObj [
    ("violations", Json.arr (r.violations.map fun v =>
      Json.mkObj [
        ("invariant", toJson v.index),
        ("start", toJson (e.initials.idxOf v.start)),
        ("path", toJson (v.path.map fun a =>
          let (k, j) := origins.getD (e.actions.idxOf a) (0, 0)
          [k, j]))]).toArray),
    ("unreachable", Json.arr ((r.unreachable.filter fun (i, _) => i < written.dims.length).map
      fun (i, j) => toJson [i, j]).toArray),
    ("unreachableEntities", toJson unreachableEntities),
    ("dead", toJson dead)] |>.setObjVal! "reachable" (toJson (reachedTuples e written.dims.length))


/-! ## `entia-ref run`: the reference executor (SPEC.md §11.3, §12)

Reads the run form as JSON on stdin (as printed by `entia core --run`), runs
one command with `Entia.Run.run` and prints its result (SPEC.md §12.4) as
compact JSON. With `--audit` the input also has the invariants of every
aggregate (`"invariants"`, per aggregate as in Core), and every aggregate the
run produces is checked against what the theorems of `RunProofs.lean` say:
its abstraction is an initial state or one step of the lowered aggregate,
and every invariant holds on it. Decoding, literals and printing are not
verified; `run` is the trusted definition. -/

namespace Run
open Entia.Run

/-- `n` is the number of the action's parameters: a let slot is an argument
after them (`Entia.Run.prepare`). -/
def val (n : Nat) (j : Json) : Except String Val :=
  (do return .param (← nat (← field j "param"))) <|>
  (do return .param (n + (← nat (← field j "let")))) <|>
  (do return .some (← nat (← field j "some"))) <|>
  (do return .appended (← nat (← field j "appended"))) <|>
  (do return .removed (← nat (← field j "removed"))) <|>
  throw s!"not a value: {j.compress}"

def fill (n : Nat) (j : Json) : Except String Fill :=
  match j with
  | .str "carry" => pure .carry
  | .str "carryOption" => pure .carryOption
  | _ => (do return .param (← nat (← field j "param"))) <|>
    (do return .carryElse (n + (← nat (← field j "carryElse")))) <|>
    (do return .param (n + (← nat (← field j "let")))) <|> throw s!"not a fill: {j.compress}"

def payload (j : Json) : Except String (List (Core.Name × Payload)) := do
  (← arr j).mapM fun entry => do
    match ← arr entry with
    | [name, p] =>
      let p ← (do return Payload.param (← nat (← field p "param"))) <|>
        (do return Payload.entity (← nat (← field p "entity"))) <|>
        throw s!"not a payload: {p.compress}"
      return (← str name, p)
    | _ => throw "a payload entry is [name, value]"

def nats (j : Json) : Except String (List Nat) := do (← arr j).mapM nat

/-- The array under `k`, none when the key is missing. -/
def optArr (j : Json) (k : String) : Except String (List Json) :=
  match j.getObjVal? k with
  | .ok v => arr v
  | .error _ => pure []

/-- `each`: the owned list of the aggregate a top-level `for each` is over,
whose members may read the values worked out for its entities
(SPEC.md §7.12.13). -/
partial def estmt (n : Nat) (j : Json) (each : Option Nat := none) : Except String EStmt :=
  (do
    let m ← field j "move"
    return .move (← nat (← field m "dim")) (← nats (← field m "sources"))
      (← nat (← field m "target")) (← (← arr (← field m "fill")).mapM (fill n))) <|>
  (do
    let s ← field j "set"
    let f ← nat (← field s "field")
    match each, field (← field s "value") "each" with
    | some l, .ok k => return .setEach f l (n + (← nat k))
    | _, _ => return .set f (← val n (← field s "value"))) <|>
  (do
    let i ← field j "if"
    return .ite (← lexpr (← field i "cond")) (← (← arr (← field i "then")).mapM (estmt n · each))
      (← (← arr (← field i "else")).mapM (estmt n · each))) <|>
  (do
    let f ← field j "fail"
    return .fail (← str (← field f "name")) (← payload (← field f "payload"))) <|>
  (do
    let o ← field j "add"
    return .add (← nat (← field o "list")) (← nat (← field o "param"))) <|>
  (do
    let d ← field j "drop"
    let rules ← (← arr (← field d "rules")).mapM fun r => do
      return (← str (← field r "name"), ← lexpr (← field r "cond"))
    return .drop (← nat (← field d "list")) (← nat (← field d "key"))
      (← lexpr (← field d "guard")) (← str (← field d "deletion")) rules) <|>
  (do
    let a ← field j "at"
    let list ← nat (← field a "list")
    let key ← nat (← field a "key")
    let change ← field a "change"
    (do
      let m ← field change "move"
      return .atMove list key (← nat (← field m "dim")) (← nats (← field m "sources"))
        (← nat (← field m "target")) (← (← arr (← field m "fill")).mapM (fill n))) <|>
    (do return .byKey list key (← estmt n change))) <|>
  (do
    let f ← field j "forEach"
    return .forEach (← nat (← field f "list")) (← (← arr (← field f "body")).mapM (estmt n))) <|>
  throw s!"not a member of `for each`: {j.compress}"

/-- A member of an action's body as the checker sees it: a `let` does
nothing, and of an `if` on data only the first branch is kept (the run
works values out with `dstmt`, `Entia.Run.prepare`). -/
partial def rstmt (n : Nat) (j : Json) (both : Bool := false) : Except String RStmt :=
  let two (k a b : String) (make : Nat → Nat → RStmt) : Except String RStmt := do
    let o ← field j k
    return make (← nat (← field o a)) (← nat (← field o b))
  (do
    let m ← field j "move"
    return .move (← nat (← field m "dim")) (← nats (← field m "sources"))
      (← nat (← field m "target")) (← (← arr (← field m "fill")).mapM (fill n))) <|>
  (do
    let s ← field j "set"
    return .set (← nat (← field s "field")) (← val n (← field s "value"))) <|>
  two "append" "field" "param" .append <|> two "remove" "field" "param" .remove <|>
  two "add" "list" "param" .add <|>
  (do
    let d ← field j "drop"
    let rules ← (← arr (← field d "rules")).mapM fun r => do
      return (← str (← field r "name"), ← lexpr (← field r "cond"))
    return .drop (← nat (← field d "list")) (← nat (← field d "key"))
      (← lexpr (← field d "guard")) (← str (← field d "deletion")) rules) <|>
  (do
    let a ← field j "at"
    let list ← nat (← field a "list")
    let key ← nat (← field a "key")
    let change ← field a "change"
    (do
      let m ← field change "move"
      return .atMove list key (← nat (← field m "dim")) (← nats (← field m "sources"))
        (← nat (← field m "target")) (← (← arr (← field m "fill")).mapM (fill n))) <|>
    (do
      let s ← field change "set"
      return .atSet list key (← nat (← field s "field")) (← val n (← field s "value"))) <|>
    (do return .atE list key (← estmt n change))) <|>
  (do
    let f ← field j "forEach"
    let l ← nat (← field f "list")
    return .forEach l (← (← arr (← field f "body")).mapM (estmt n · (some l)))) <|>
  (do
    let i ← field j "if"
    return .ite (← lexpr (← field i "cond")) (← (← arr (← field i "then")).mapM (rstmt n · both))
      (← (← arr (← field i "else")).mapM (rstmt n · both))) <|>
  (do
    let _ ← field j "let"
    return .ite (.lit true) [] []) <|>
  (do
    let i ← field j "ifData"
    -- For the levels (`both`), each branch is a way through the action.
    let els ← if both then do (← arr (← field i "else")).mapM (rstmt n · both) else pure []
    return .ite (.lit true) (← (← arr (← field i "then")).mapM (rstmt n · both)) els) <|>
  (do
    let f ← field j "fail"
    return .fail (← str (← field f "name")) (← payload (← field f "payload"))) <|>
  throw s!"not a body member: {j.compress}"

/-- A declaration with fields and dimensions, as the printer needs it. -/
structure Shape where
  name : Core.Name
  fields : List Core.Field
  dims : List Dimension := []
  key : Nat := 0
  /-- Per dimension, its `start` states (entities only). -/
  starts : List (List Nat) := []

/-- Everything of the run form: what `run` executes and what the literals
and the printer need on top. -/
structure Input where
  values : List Shape
  entities : List Shape
  shapes : List Shape
  aggregates : List RAggregate
  /-- Per aggregate, per `new` action and per action: the parameter types. -/
  createParams : List (List (List Ty))
  actionParams : List (List (List Ty))
  /-- Per aggregate: its invariants, when the input has them (`--audit`). -/
  invariants : List (List (Core.Name × LExpr))
  /-- Per choice: the names of its cases, as JSON writes them (SPEC.md
  §7.29.6). -/
  choices : List (List Core.Name) := []
  /-- Per choice: its name and the types of its cases (SPEC.md §7.29.6). -/
  choiceTypes : List (Core.Name × List Ty) := []
  /-- Per aggregate and per action: what it works out (SPEC.md §7.12.11). -/
  data : List (List DAction) := []
  /-- Per aggregate and per constructor: what it works out (SPEC.md
  §7.25.1). -/
  cdata : List (List DCreate) := []
  /-- The functions, which actions may call. -/
  functions : List RFunction := []
  /-- Per aggregate: its invariants that read data (SPEC.md §7.44.1). -/
  rules : List (List Verify.DataRule) := []
  /-- The entities with invariants that read data, by name (SPEC.md §7.45). -/
  entityRules : List (Core.Name × List Verify.DataRule) := []

def shape (j : Json) (dims key : Bool) : Except String Shape := do
  return { name := ← str (← field j "name"), fields := ← fields (← field j "fields"),
           dims := ← (if dims then do dimensions (← field j "dims") else pure []),
           key := ← (if key then do nat (← field j "key") else pure 0),
           starts := ← (match j.getObjVal? "starts" with
             | .ok list => do (← arr list).mapM nats
             | .error _ => pure []) }

def paramTypes (j : Json) : Except String (List Ty) := do
  return (← fields (← field j "params")).map (·.ty)

/-- What execution needs of entity `name`, with its own owned lists: its
fields of type `List` of an entity, in field order (§7.14.10). An entity
never owns itself (E0900), so this ends. -/
partial def rentity (entities : List Shape) (name : Core.Name) : Except String REntity := do
  match entities.find? (·.name == name) with
  | some e =>
    let lists ← (e.fields.zipIdx.filterMap fun (fd, i) =>
        match fd.ty with
        | Ty.list (Ty.entityRef child) => some (i, child)
        | _ => none).mapM fun (i, child) => do return (i, ← rentity entities child)
    return { name, key := e.key, dims := e.dims, starts := e.starts, lists }
  | none => throw s!"unknown entity {name}"

def input (j : Json) (both : Bool := false) : Except String Input := do
  let values ← (← arr (← field j "values")).mapM (shape · false false)
  let entities ← (← arr (← field j "entities")).mapM (shape · true true)
  let raw ← arr (← field j "aggregates")
  let shapes ← raw.mapM (shape · true true)
  let aggregates ← (raw.zip shapes).mapM fun (a, sh) => do
    let lists ← (← nats (← field a "lists")).mapM fun f => do
      match (sh.fields[f]?).map (·.ty) with
      | some (Ty.list (Ty.entityRef name)) =>
        return (f, ← rentity entities name)
      | _ => throw "an owned list is a field of type List of an entity"
    let creates ← (← arr (← field a "creates")).mapM fun c => do
      let start ← (← arr (← field c "start")).mapM fun s => do
        return (← nat (← field s "state"), ← nats (← field s "fields"))
      let n := (← arr (← field c "params")).length
      return ({ name := ← str (← field c "name"),
                fields := ← (← arr (← field c "fields")).mapM (val n), start } : RCreate)
    let actions ← (← arr (← field a "actions")).mapM fun x => do
      return ({ name := ← str (← field x "name"), delete := ← (← field x "delete").getBool?,
                guards := ← (← arr (← field x "guards")).mapM fun g => do lexpr (← field g "cond"),
                ruleNames := ← (← arr (← field x "guards")).mapM fun g => do
                  return (← str (← field g "name"),
                    match g.getObjValAs? String "action" with
                    | .ok a => a
                    | .error _ => ""),
                body := ← (← arr (← field x "body")).mapM
                  (rstmt (← arr (← field x "params")).length · both) } : RAction)
    return ({ name := sh.name, dims := sh.dims, lists, creates, actions } : RAggregate)
  let createParams ← raw.mapM fun a => do (← arr (← field a "creates")).mapM paramTypes
  let actionParams ← raw.mapM fun a => do (← arr (← field a "actions")).mapM paramTypes
  let invariants ← raw.mapM fun a => do
    match a.getObjVal? "invariants" with
    | .ok list => (← arr list).mapM fun i => do
        return (← str (← field i "name"), ← lexpr (← field i "expr"))
    | .error _ => pure []
  let caseName : Ty → Core.Name
    | .valueRef name => name
    | .bool => "Bool"
    | .int => "Int"
    | .decimal => "Decimal"
    | .string => "String"
    | .date => "Date"
    | .instant => "Instant"
    | _ => ""
  let choices ← match j.getObjVal? "choices" with
    | .ok list => (← arr list).mapM fun c => do
        return (← (← arr (← field c "cases")).mapM ty).map caseName
    | .error _ => pure []
  let choiceTypes ← match j.getObjVal? "choices" with
    | .ok list => (← arr list).mapM fun c => do
        return (← str (← field c "name"), ← (← arr (← field c "cases")).mapM ty)
    | .error _ => pure []
  return { values, entities, shapes, aggregates, createParams, actionParams, invariants,
           choices, choiceTypes }

/-- A literal as the value of a parameter of type `t` (SPEC.md §7.16.3).
A let given as a reference is already the identity of its aggregate. -/
partial def literal (inp : Input) (t : Ty) (j : Json) :
    Except String Value :=
  match j with
  | .str "none" => pure .none
  | _ =>
    (do return .bool (← (← field j "bool").getBool?)) <|>
    (do return .int (← (← field j "int").getInt?)) <|>
    (do
      let text ← str (← field j "text")
      return if t == .decimal then .dec text else .text text) <|>
    (do
      let inner ← field j "some"
      match t with
      | .option of => return .some (← literal inp of inner)
      | _ => throw "`some` for a parameter that is not an Option") <|>
    (do
      let items ← arr (← field j "list")
      match t with
      | .list of => return .list (← items.mapM (literal inp of))
      | _ => throw "a list for a parameter that is not a List") <|>
    (do
      let given ← arr (← field j "record")
      match t with
      | .valueRef name =>
        match inp.values.find? (·.name == name) with
        | some v => return .record name (← (v.fields.zip given).mapM fun (f, g) =>
            literal inp f.ty g)
        | none => throw s!"unknown value {name}"
      | _ => throw "a record for a parameter that is not a value") <|>
    (do
      -- An entity: in the start state its constructor names in every
      -- dimension, with that state's fields (§7.25.1).
      let o ← field j "entity"
      let given ← arr (← field o "fields")
      let states ← arr (← field o "dims")
      match t with
      | .entityRef name =>
        match inp.entities.find? (·.name == name) with
        | some e =>
          let dims ← (e.dims.zip states).mapM fun (d, sj) => do
            let k ← nat (← field sj "state")
            let declared := match d.states[k]? with
              | some st => st.fields
              | none => []
            let vs ← (declared.zip (← arr (← field sj "fields"))).mapM fun (f, g) =>
              literal inp f.ty g
            return (k, vs)
          return .entity name (← (e.fields.zip given).mapM fun (f, g) => literal inp f.ty g) dims
        | none => throw s!"unknown entity {name}"
      | _ => throw "an entity for a parameter that is not an entity") <|>
    throw s!"not a literal: {j.compress}"

def command (inp : Input) (j : Json) : Except String Run.Command := do
  let lets ← nats (← field j "lets")
  let steps ← (← arr (← field j "steps")).mapM fun s => do
    let args (o : Json) (types : List Ty) : Except String (List Value) := do
      ((← arr (← field o "args")).zip types).mapM fun (g, t) => literal inp t g
    (do
      let c ← field s "create"
      let a ← nat (← field c "aggregate")
      let k ← nat (← field c "create")
      return Step.create (← nat (← field c "bind")) a k
        (← args c ((inp.createParams.getD a []).getD k []))) <|>
    (do
      let c ← field s "call"
      let a ← nat (← field c "aggregate")
      let k ← nat (← field c "action")
      return Step.call (← nat (← field c "target")) a k
        (← args c ((inp.actionParams.getD a []).getD k []))) <|>
    throw s!"not a command member: {s.compress}"
  return { name := ← str (← field j "name"), lets, steps }

/-! ### Functions (SPEC.md §11.3, §12.8) -/

def arithOp (j : Json) : Except String ArithOp := do
  match ← str j with
  | "add" => pure .add
  | "sub" => pure .sub
  | "mul" => pure .mul
  | other => throw s!"not an arithmetic operator: {other}"

def orderOp (j : Json) : Except String OrderOp := do
  match ← str j with
  | "lt" => pure .lt
  | "le" => pure .le
  | "gt" => pure .gt
  | "ge" => pure .ge
  | other => throw s!"not an ordering operator: {other}"

partial def expr (inp : Input) (j : Json) : Except String Expr :=
  let pair (k : String) (make : Expr → Expr → Expr) : Except String Expr := do
    match ← arr (← field j k) with
    | [l, r] => return make (← expr inp l) (← expr inp r)
    | _ => throw s!"`{k}` takes two expressions"
  (do return .bool (← (← field j "bool").getBool?)) <|>
  (do return .int (← (← field j "int").getInt?)) <|>
  (do return .text (← str (← field j "text"))) <|>
  (do return .dec (← str (← field j "dec"))) <|>
  (do let _ ← field j "none"; return .none) <|>
  (do return .some (← expr inp (← field j "some"))) <|>
  (do return .list (← (← arr (← field (← field j "list") "items")).mapM (expr inp))) <|>
  (do
    let r ← field j "record"
    let name := (inp.values.getD (← nat (← field r "value")) ⟨"", [], [], 0, []⟩).name
    return .record name (← (← arr (← field r "fields")).mapM (expr inp))) <|>
  (do
    let w ← field j "with"
    let changes ← (← arr (← field w "fields")).mapM fun entry => do
      match ← arr entry with
      | [i, e] => return (← nat i, ← expr inp e)
      | _ => throw "a `with` entry is [field, expression]"
    return .withFields (← expr inp (← field w "base")) changes) <|>
  (do expr inp (← field (← field j "at") "of")) <|>
  (do
    let s ← field j "shape"
    let name := (inp.values.getD (← nat (← field s "shape")) ⟨"", [], [], 0, []⟩).name
    return .shape (← expr inp (← field s "of")) name (← nats (← field s "fields"))) <|>
  (do
    let f ← field j "field"
    return .field (← expr inp (← field f "of")) (← nat (← field f "field"))) <|>
  (do
    -- The aggregate before the step is a record of its fields
    -- (`Entia.Run.before`).
    let f ← field j "aggregateField"
    return .field (← expr inp (← field f "of")) (← nat (← field f "field"))) <|>
  (do return .param (← nat (← field j "param"))) <|>
  (do return .letVal (← nat (← field j "let"))) <|>
  (do
    let c ← field j "call"
    return .call (← nat (← field c "function")) (← (← arr (← field c "args")).mapM (expr inp))) <|>
  (do
    let n ← field j "neg"
    return .neg (← (← field n "dec").getBool?) (← expr inp (← field n "of"))) <|>
  (do
    let a ← field j "arith"
    return .arith (← arithOp (← field a "op")) (← (← field a "dec").getBool?)
      (← expr inp (← field a "left")) (← expr inp (← field a "right"))) <|>
  (do
    let o ← field j "order"
    return .order (← orderOp (← field o "op")) (← (← field o "dec").getBool?)
      (← expr inp (← field o "left")) (← expr inp (← field o "right"))) <|>
  (do
    let e ← field j "equal"
    return .equal (← expr inp (← field e "left")) (← expr inp (← field e "right"))) <|>
  (do return .not (← expr inp (← field j "not"))) <|>
  (do return .length (← expr inp (← field j "length"))) <|>
  (do return .trim (← expr inp (← field j "trim"))) <|>
  (do return .count (← expr inp (← field j "listCount"))) <|>
  (do
    let a ← field j "listAt"
    return .itemAt (← expr inp (← field a "of")) (← expr inp (← field a "position"))) <|>
  (do
    let a ← field j "listAppend"
    return .append (← expr inp (← field a "of")) (← expr inp (← field a "item"))) <|>
  (do
    let f ← field j "entityField"
    return .field (← expr inp (← field f "of")) (← nat (← field f "field"))) <|>
  (do
    let f ← field j "entityState"
    return .entityState (← expr inp (← field f "of")) (← nat (← field f "dim"))) <|>
  (do
    let w ← field j "entityWith"
    let changes ← (← arr (← field w "fields")).mapM fun entry => do
      match ← arr entry with
      | [i, e] => return (← nat i, ← expr inp e)
      | _ => throw "an `entityWith` entry is [field, expression]"
    return .entityWith (← expr inp (← field w "of")) changes) <|>
  (do
    let m ← field j "entityMove"
    return .entityMove (← expr inp (← field m "of")) (← nat (← field m "dim"))
      (← nat (← field m "target"))) <|>
  (do
    let f ← field j "listFind"
    return .listFind (← expr inp (← field f "of")) (← nat (← field f "field"))
      (← expr inp (← field f "key"))) <|>
  (do
    let u ← field j "listUpdate"
    return .listUpdate (← expr inp (← field u "of")) (← expr inp (← field u "position"))
      (← expr inp (← field u "item"))) <|>
  (do
    let r ← field j "listRemoveAt"
    return .listRemoveAt (← expr inp (← field r "of")) (← expr inp (← field r "position"))) <|>
  (do
    let m ← field j "listMap"
    return .listMap (← expr inp (← field m "of")) (← expr inp (← field m "item"))) <|>
  (do
    let c ← field j "choose"
    return .choose (← expr inp (← field c "cond")) (← expr inp (← field c "then"))
      (← expr inp (← field c "otherwise"))) <|>
  (do return .isInt (← expr inp (← field j "isInt"))) <|>
  (do return .toInt (← expr inp (← field j "toInt"))) <|>
  (do return .isNone (← expr inp (← field j "isNone"))) <|>
  (do return .held (← expr inp (← field j "held"))) <|>
  (do return .join (← (← arr (← field j "join")).mapM (expr inp))) <|>
  (do
    let c ← field j "case"
    let choice ← nat (← field c "choice")
    let index ← nat (← field c "case")
    let name := ((inp.choices.getD choice []).getD index "")
    return .inCase index name (← expr inp (← field c "of"))) <|>
  (do
    let c ← field j "else"
    return .orElse (← (← field c "keep").getBool?) (← expr inp (← field c "of"))
      (← expr inp (← field c "otherwise"))) <|>
  (do
    let c ← field j "caseOf"
    return .caseOf (← nat (← field c "case")) (← expr inp (← field c "of"))) <|>
  pair "remainder" .remainder <|>
  pair "and" .and <|> pair "or" .or <|> pair "implies" .implies <|>
  throw s!"not an expression: {j.compress}"

/-- The statements of a block of a function (SPEC.md §11.3). -/
partial def block (inp : Input) : List Json → Except String Block
  | [] => return .done
  | j :: rest =>
    (do return .ret (← expr inp (← field j "return"))) <|>
    (if j == .str "stop" then return .stop else throw "not `stop`") <|>
    (do return .write (← expr inp (← field j "write")) (← block inp rest)) <|>
    (do
      let d ← field j "defer"
      return .deferWrite (← expr inp (← field d "write")) (← block inp rest)) <|>
    (do
      let a ← field j "ask"
      return .ask (← nat (← field a "slot")) (← expr inp (← field a "question"))
        (← block inp rest)) <|>
    (do
      let l ← field j "let"
      return .letS (← nat (← field l "slot")) (← expr inp (← field l "value"))
        (← block inp rest)) <|>
    (do
      let i ← field j "if"
      return .ifS (← expr inp (← field i "cond")) (← block inp (← arr (← field i "then")))
        (← block inp (← arr (← field i "otherwise"))) (← block inp rest)) <|>
    (do
      let m ← field j "match"
      let arms ← (← arr (← field m "arms")).mapM fun a => do block inp (← arr a)
      return matchS (← expr inp (← field m "of")) arms (← block inp rest)) <|>
    (do
      let f ← field j "for"
      return .loop (← nat (← field f "slot")) (← expr inp (← field f "from"))
        (← expr inp (← field f "to")) (← block inp (← arr (← field f "body")))
        (← block inp rest)) <|>
    throw s!"not a statement: {j.compress}"

def function (inp : Input) (j : Json) : Except String RFunction := do
  return {
    name := ← str (← field j "name")
    body := ← block inp (← arr (← field j "body")) }

/-- The functions of the run form; none in a run form from before X1. -/
def functions (inp : Input) (j : Json) : Except String (List RFunction) :=
  match field j "functions" with
  | .ok fs => do (← arr fs).mapM (function inp)
  | .error _ => pure []

/-- A member of an action's body with what it works out. -/
partial def dstmt (inp : Input) (n : Nat) (j : Json) : Except String DStmt :=
  (do
    let l ← field j "let"
    return .letS (← nat (← field l "slot")) (← expr inp (← field l "value"))) <|>
  (do
    let i ← field j "ifData"
    return .ifData (← nat (← field i "slot")) (← (← arr (← field i "then")).mapM (dstmt inp n))
      (← (← arr (← field i "else")).mapM (dstmt inp n))) <|>
  (do
    let i ← field j "if"
    return .ite (← lexpr (← field i "cond")) (← (← arr (← field i "then")).mapM (dstmt inp n))
      (← (← arr (← field i "else")).mapM (dstmt inp n))) <|>
  (do
    -- SPEC.md §7.12.13: a `for each` with values worked out for its entities.
    let f ← field j "forEach"
    let l ← nat (← field f "list")
    let vals ← (← arr (← field f "values")).mapM fun v => do
      return (← nat (← field v "slot"), ← expr inp (← field v "value"))
    return .forEachD l vals (← (← arr (← field f "body")).mapM (estmt n · (some l)))) <|>
  (do return .plain (← rstmt n j))

/-- Per aggregate and per action, what it works out. -/
def actionData (inp : Input) (j : Json) : Except String (List (List DAction)) := do
  (← arr (← field j "aggregates")).mapM fun a => do
    (← arr (← field a "actions")).mapM fun x => do
      let n := (← arr (← field x "params")).length
      let rules ← (← arr (← field x "guards")).mapM fun g =>
        match g.getObjVal? "data" with
        | .ok .null => pure none
        | .ok e => do return some (← expr inp e)
        | .error _ => pure none
      let checks ← match field x "checks" with
        | .ok cs => (← arr cs).mapM fun c => do
            return (← nat (← field c "dim"), ← nats (← field c "sources"), ← nat (← field c "target"))
        | .error _ => pure []
      let reads ← match field x "reads" with
        | .ok rs => (← arr rs).mapM fun rd => do
            let states ← (← arr (← field rd "states")).mapM fun st =>
              match st with
              | .null => pure none
              | st => do
                match ← arr st with
                | [i, o] => return some (← nat i, ← o.getBool?)
                | _ => throw "a state read's state is [field, option]"
            return ({ dim := ← nat (← field rd "dim"), states,
                      unwrap := ← (← field rd "unwrap").getBool? } : StateRead)
        | .error _ => pure []
      let tests ← match field x "tests" with
        | .ok ts => (← arr ts).mapM lexpr
        | .error _ => pure []
      return { rules, body := ← (← arr (← field x "body")).mapM (dstmt inp n), checks, reads,
               tests }

/-- What a constructor works out (SPEC.md §7.25.1). -/
def dcreate (inp : Input) (c : Json) : Except String DCreate := do
  let rules ← (← optArr c "guards").mapM fun g => do
    return (← str (← field g "name"), ← expr inp (← field g "data"))
  return { rules, lets := ← (← optArr c "lets").mapM (expr inp) }

/-- Per aggregate and per constructor, what it works out. -/
def createData (inp : Input) (j : Json) : Except String (List (List DCreate)) := do
  (← arr (← field j "aggregates")).mapM fun a => do
    (← arr (← field a "creates")).mapM (dcreate inp)

/-- The rules of an aggregate that read data (SPEC.md §7.44.1). -/
def dataRules (inp : Input) (a : Json) : Except String (List Verify.DataRule) := do
  (← optArr a "rules").mapM fun x => do
    return { name := ← str (← field x "name"), tests := ← (← optArr x "tests").mapM lexpr,
             expr := ← expr inp (← field x "expr") }

/-- The run form with what actions work out and the functions. -/
def full (j : Json) : Except String Input := do
  let inp ← input j
  let inp := { inp with data := ← actionData inp j, functions := ← functions inp j }
  let inp := { inp with cdata := ← createData inp j }
  let inp := { inp with rules := ← (← arr (← field j "aggregates")).mapM (dataRules inp) }
  let entityRules ← (← optArr j "entityRules").mapM fun x => do
    let e ← nat (← field x "entity")
    return ((inp.entities.getD e { name := "", fields := [] }).name, ← dataRules inp x)
  return { inp with entityRules }

/-- With `--audit`: the functions of the run form that the Lean type
checker (`Entia.Types.checkFunction`, proved to follow the typing rules,
`checkProgram_sound`) does not find well-typed. Empty means the program is
well-typed, so `Entia.Types.type_soundness` holds of it: no function of
it gets stuck. -/
def typeProblems (inp : Input) (j : Json) : Except String (List String) := do
  let raw ← match field j "functions" with
    | .ok fs => arr fs
    | .error _ => pure []
  let fns ← raw.mapM (function inp)
  let sigs ← raw.mapM fun f => do return (← paramTypes f, ← ty (← field f "result"))
  let letTypes ← raw.mapM fun f => do (← arr (← field f "letTypes")).mapM ty
  let env : Entia.Types.Env :=
    { fields := fun n => (inp.values.find? (·.name == n)).map (·.fields.map (·.ty)),
      cases := fun n => (inp.choiceTypes.find? (·.1 == n)).map (·.2), sigs
      entities := fun n => (inp.entities.find? (·.name == n)).map (·.fields.map (·.ty)) }
  let wrong := ((fns.zip sigs).zip letTypes).filter fun ((f, sig), lts) =>
    !Entia.Types.checkFunction env sig lts f
  -- The model checker reads `all` / `any` of `standard` as quantifiers
  -- (SPEC.md §7.7); `Entia.Run.audited_all` / `audited_any` prove that
  -- right for every instance whose body has the shape checked here.
  let shapes := (raw.zip fns).filterMap fun (j, f) =>
    match (field j "standard" >>= str : Except String String) with
    | .ok "collections/all.function.List.function.entia" =>
      if Entia.Run.isAllBody f.body then none
      else some s!"the function `{f.name}` is not standard's `all` as Entia.Run.allBody (Quantifiers.lean)"
    | .ok "collections/any.function.List.function.entia" =>
      if Entia.Run.isAnyBody f.body then none
      else some s!"the function `{f.name}` is not standard's `any` as Entia.Run.anyBody (Quantifiers.lean)"
    | _ => none
  return wrong.map (fun ((f, _), _) => s!"the function `{f.name}` is not well-typed (Entia.Types)")
    ++ shapes

def ruleAts (inp : Input) (j : Json) : Except String (List Verify.RuleAt) := do
  (← arr j).mapM fun g => do
    return { rule := ← nat (← field g "rule"), args := ← (← arr (← field g "args")).mapM (expr inp) }

/-- With `--audit`: the steps of the invariants that read data (SPEC.md
§7.44.3) which are not the ones `Entia.Verify` makes from the run form.
Empty means that what the prover proved is what `Entia.Verify.createStep`
and `Entia.Verify.actionStep` state. -/
def stepProblems (inp : Input) (j : Json) : Except String (List String) := do
  let same {α : Type} [Repr α] (a b : α) : Bool := toString (repr a) == toString (repr b)
  let mut problems : List String := []
  for ((a, r), i) in ((← arr (← field j "aggregates")).zip inp.aggregates).zipIdx do
    let rules := inp.rules.getD i []
    if rules.isEmpty then continue
    if !Verify.rulesPlain r.dims.length rules then
      problems := s!"an invariant of {r.name} tests states that are not the aggregate's own" :: problems
    let sh := inp.shapes.getD i { name := "", fields := [] }
    let fieldTys := sh.fields.map (·.ty)
    let front ← optArr a "steps"
    let creates ← arr (← field a "creates")
    let drafts ← optArr a "drafts"
    let draftCreates ← drafts.mapM fun c => do
      let start ← (← arr (← field c "start")).mapM fun s => do
        return (← nat (← field s "state"), ← nats (← field s "fields"))
      let n := (← arr (← field c "params")).length
      return ({ name := ← str (← field c "name"),
                fields := ← (← arr (← field c "fields")).mapM (val n), start } : RCreate)
    let actions ← arr (← field a "actions")
    -- What the model checker reached, as one more fact (SPEC.md §7.44.3);
    -- every state the Lean checker reaches must be among the tuples.
    let reached ← (← optArr a "reachable").mapM nats
    let invariants := (inp.invariants.getD i []).map (·.2) ++ (reachedTest reached).toList
    if !reached.isEmpty then
      let low := (r.erase (inp.invariants.getD i [])).lower
      let missing := (reachedTuples low r.dims.length).filter fun t => !reached.contains t
      if !missing.isEmpty then
        problems := s!"{r.name}: the model checker's reachable states miss {missing}" :: problems
    -- What each step is expected to be, given its `ok` slot: its name, how
    -- many parameters come before the step's own, and the step.
    let mut expected : List (String × Nat × (Nat → Verify.PStep) × (Nat → Bool)) := []
    for (c, cj) in r.creates.zip creates do
      let n := (← arr (← field cj "params")).length
      let dc ← dcreate inp cj
      expected := expected ++ [(c.name, n, fun _ => Verify.createStep r.dims.length rules n c dc none, fun _ => true)]
    for (c, cj) in draftCreates.zip drafts do
      let n := (← arr (← field cj "params")).length
      let dc ← dcreate inp cj
      expected := expected ++ [(c.name, n, fun _ => Verify.createStep r.dims.length rules n c dc
        (some (sh.key, fieldTys.getD sh.key .bool)), fun _ => true)]
    for ((act, d), xj) in (r.actions.zip (inp.data.getD i [])).zip actions do
      if act.delete then continue
      let n := (← arr (← field xj "params")).length
      expected := expected ++ [(act.name, 1 + n + d.tests.length + d.reads.length,
        fun ok => Verify.actionStep r fieldTys n ok act d invariants rules,
        fun ok => Verify.actionFits r fieldTys n ok d)]
    if front.length != expected.length then
      problems := s!"{r.name} has {front.length} steps for its invariants, not {expected.length}" :: problems
    for (s, name, base, make, fits) in front.zip expected do
      let ok ← nat (← field s "ok")
      let step := make ok
      let extra ← ((← arr (← field s "params")).drop base).mapM fun p => do ty (← field p "type")
      let requires ← (← optArr s "requires").mapM (expr inp)
      let holds ← ruleAts inp (.arr (← optArr s "holds").toArray)
      let goals ← ruleAts inp (.arr (← optArr s "goals").toArray)
      let body ← block inp (← arr (← field s "body"))
      let differs (what : String) := s!"the step of {r.name}.{name} is not the one Entia.Verify makes: {what}"
      if (← str (← field s "action")) != name then problems := differs "its name" :: problems
      if !fits ok then problems := differs "the action is not one a step says (Entia.Verify.fits)" :: problems
      if extra != step.extra then problems := differs "its parameters" :: problems
      if !same requires step.requires then problems := differs "what it requires" :: problems
      if !same holds step.holds then problems := differs "what holds before it" :: problems
      if !same body (Verify.blockOf step.body .done) then problems := differs "its body" :: problems
      if !same goals step.goals then problems := differs "its goals" :: problems
  -- The invariants of entities that read data (SPEC.md §7.45.3): a step
  -- per constructor of such an entity, and per change action and owned
  -- list of it that the action changes.
  let check (s : Json) (what name : String) (base : Nat) (step : Verify.PStep) (fits : Bool) :
      Except String (List String) := do
    let mut found : List String := []
    let extra ← ((← arr (← field s "params")).drop base).mapM fun p => do ty (← field p "type")
    let requires ← (← optArr s "requires").mapM (expr inp)
    let holds ← ruleAts inp (.arr (← optArr s "holds").toArray)
    let goals ← ruleAts inp (.arr (← optArr s "goals").toArray)
    let body ← block inp (← arr (← field s "body"))
    let differs (part : String) := s!"the step of {what} is not the one Entia.Verify makes: {part}"
    if (← str (← field s "action")) != name then found := differs "its name" :: found
    if !fits then found := differs "the action is not one a step says (Entia.Verify.fits)" :: found
    if extra != step.extra then found := differs "its parameters" :: found
    if !same requires step.requires then found := differs "what it requires" :: found
    if !same holds step.holds then found := differs "what holds before it" :: found
    if !same body (Verify.blockOf step.body .done) then found := differs "its body" :: found
    if !same goals step.goals then found := differs "its goals" :: found
    return found
  for x in ← optArr j "entityRules" do
    let e ← nat (← field x "entity")
    let sh := inp.entities.getD e { name := "", fields := [] }
    let rules := ((inp.entityRules.find? (·.1 == sh.name)).map (·.2)).getD []
    if !Verify.rulesPlain sh.dims.length rules then
      problems := s!"an invariant of {sh.name} tests states that are not the entity's own" :: problems
    let creates ← arr (← field x "creates")
    let front ← optArr x "steps"
    if front.length != creates.length then
      problems := s!"{sh.name} has {front.length} steps for its constructors, not {creates.length}" :: problems
    for (cj, s) in creates.zip front do
      let n := (← arr (← field cj "params")).length
      let start ← (← arr (← field cj "start")).mapM fun st => do
        return (← nat (← field st "state"), ← nats (← field st "fields"))
      let c : RCreate := { name := ← str (← field cj "name"),
                           fields := ← (← arr (← field cj "fields")).mapM (val n), start }
      let step := Verify.createStep sh.dims.length rules n c (← dcreate inp cj) none
      problems := (← check s s!"{sh.name}.{c.name}" c.name n step true).reverse ++ problems
  for ((a, r), i) in ((← arr (← field j "aggregates")).zip inp.aggregates).zipIdx do
    let has (name : Core.Name) := (inp.entityRules.find? (·.1 == name)).isSome
    let paths := Verify.entityPaths has r.lists []
    let front ← optArr a "entitySteps"
    let shape := inp.shapes.getD i { name := "", fields := [] }
    let invariants := (inp.invariants.getD i []).map (·.2)
    let mut expected : List (Json → Except String (List String)) := []
    for ((act, d), xj) in (r.actions.zip (inp.data.getD i [])).zip (← arr (← field a "actions")) do
      if act.delete then continue
      let n := (← arr (← field xj "params")).length
      let base := 1 + n + d.tests.length + d.reads.length
      for (path, e) in paths do
        let eFields := ((inp.entities.find? (·.name == e.name)).map
          fun sh => sh.fields.map (·.ty)).getD []
        let rules := ((inp.entityRules.find? (·.1 == e.name)).map (·.2)).getD []
        if !Verify.pathFits r path e eFields.length n d.body then
          problems := s!"{r.name}.{act.name} changes the lists on the way to {e.name} in a way the proofs of its invariants do not cover" :: problems
        -- Whether the step is made does not depend on `ok`.
        if (Verify.entityStep r n 0 act d invariants path e eFields rules).isNone then continue
        expected := expected ++ [fun s => do
          let ok ← nat (← field (← field s "step") "ok")
          let ent ← nat (← field s "entity")
          let p ← nats (← field s "path")
          let mut found : List String := []
          if (inp.entities.getD ent { name := "", fields := [] }).name != e.name || p != path then
            found := s!"the step of {r.name}.{act.name} is not the one Entia.Verify makes: its entity or list" :: found
          match Verify.entityStep r n ok act d invariants path e eFields rules with
          | some step =>
            return found ++ (← check (← field s "step") s!"{r.name}.{act.name} for {e.name}" act.name base step
              (Verify.actionFits r (shape.fields.map (·.ty)) n ok d))
          | none => return found]
    if front.length != expected.length then
      problems := s!"{r.name} has {front.length} steps for the invariants of its entities, not {expected.length}" :: problems
    for (s, make) in front.zip expected do
      problems := (← make s).reverse ++ problems
  return problems.reverse

/-! ### Commands with effects (SPEC.md §7.26) -/

def base (j : Json) : Except String Effects.Base := do
  match ← str j with
  | "int" => pure .int
  | "string" => pure .string
  | "bool" => pure .bool
  | other => throw s!"not a parameter type of a command: {other}"

def effectCommand (inp : Input) (j : Json) : Except String Effects.ECommand := do
  let params ← (← arr (← field j "params")).mapM fun p => do
    let rules ← (← arr (← field p "rules")).mapM fun r => do
      return (← str (← field r "name"), ← expr inp (← field r "expr"))
    return ({ name := ← str (← field p "name"), typeName := ← str (← field p "typeName"),
              base := ← base (← field p "base"), rules } : Effects.Param)
  return {
    name := ← str (← field j "name")
    params
    uses := ← (← arr (← field j "uses")).mapM str
    body := ← block inp (← arr (← field j "body")) }

/-- The commands with effects of the run form; none before U1. -/
def effectCommands (inp : Input) (j : Json) : Except String (List Effects.ECommand) :=
  match field j "effectCommands" with
  | .ok cs => do (← arr cs).mapM (effectCommand inp)
  | .error _ => pure []

/-! ### The result as JSON, members in the order of SPEC.md §12.4 -/

def object (members : List (String × String)) : String :=
  "{" ++ ",".intercalate (members.map fun (k, v) => (Json.str k).compress ++ ":" ++ v) ++ "}"

def array (items : List String) : String := "[" ++ ",".intercalate items ++ "]"

def text (s : String) : String := (Json.str s).compress

mutual
partial def value (inp : Input) : Value → String
  | .bool b => if b then "true" else "false"
  | .int n => toString n
  | .text s => text s
  | .dec s => text s
  | .none => "null"
  | .some v => value inp v
  | .list items => array (items.map (value inp))
  | .record name fs =>
    match inp.values.find? (·.name == name) with
    | some v => object ((v.fields.zip fs).map fun (f, x) => (f.name, value inp x))
    | none => "null"
  | .entity name fs ds =>
    match inp.entities.find? (·.name == name) with
    | some e => object (members inp e fs ds)
    | none => "null"
  | .case name _ v => object [(name, value inp v)]

partial def members (inp : Input) (sh : Shape) (fs : List Value) (ds : List DimVal) :
    List (String × String) :=
  (sh.fields.zip fs).map (fun (f, x) => (f.name, value inp x)) ++
  (sh.dims.zip ds).map fun (d, (state, held)) =>
    let st := d.states.getD state { name := "" }
    (d.name, object (("state", text st.name) ::
      (st.fields.zip held).map fun (f, x) => (f.name, value inp x)))
end

def aggregateJson (inp : Input) (a : Nat) (v : AggVal) : String :=
  let sh := inp.shapes.getD a ⟨"", [], [], 0, []⟩
  object ([("aggregate", text sh.name)] ++ members inp sh v.fields v.dims)

def dotted (inp : Input) (s : Step) : String :=
  match s with
  | .create _ a k _ =>
    let r := inp.aggregates.getD a {}
    s!"{r.name}.{(r.creates.getD k {}).name}"
  | .call _ a k _ =>
    let r := inp.aggregates.getD a {}
    s!"{r.name}.{(r.actions.getD k {}).name}"

def result (inp : Input) (c : Run.Command) (trace : Bool) : String :=
  let out := runD inp.functions inp.aggregates inp.data inp.cdata c
  let name (n : Nat) : String := text (dotted inp (c.steps.getD (n - 1) default))
  let traced := if trace then
      [("trace", array (out.trace.map fun (n, entry) =>
        object ([("step", toString n), ("action", name n)] ++
          match entry with
          | .aggregate a v => [("aggregate", aggregateJson inp a v)]
          | .deleted a v =>
            let sh := inp.shapes.getD a ⟨"", [], [], 0, []⟩
            [("deleted", value inp (v.fields.getD sh.key .none))])))]
    else []
  let failure := match out.failure with
    | some (n, f) =>
      [("failure", object ([("step", toString n), ("action", name n), ("name", text f.name)] ++
        (if f.fields.isEmpty then []
        else [("fields", object (f.fields.map fun (k, v) => (k, value inp v)))]) ++
        if f.broken.isEmpty then []
        else [("broken", array (f.broken.map fun members =>
          object (members.map fun (k, v) => (k, value inp v))))]))]
    | none => []
  object ([("command", text c.name),
           ("result", text (if out.failure.isSome then "failed" else "ok"))] ++
    failure ++ traced ++
    [("aggregates", array ((c.lets.zip out.aggregates).filterMap fun (a, v) =>
      v.map (aggregateJson inp a)))])

/-- The result of running a function (SPEC.md §12.8). -/
def functionResult (inp : Input) (fns : List RFunction) (i : Nat) : String :=
  let name := text (fns.getD i default).name
  match runFunction fns i with
  | .ok v => object [("function", name), ("result", text "ok"), ("value", value inp v)]
  | .error f =>
    object [("function", name), ("result", text "failed"),
      ("failure", object [("name", text f.name)])]

/-- Compact JSON on one line with a space after `:` and `,` and inside
brackets, as the console host writes a failure (SPEC.md §7.26.6). -/
def oneLine (json : String) : String := Id.run do
  let mut out := ""
  let mut inString := false
  let mut escaped := false
  let mut chars := json.toList
  while true do
    match chars with
    | [] => break
    | c :: rest =>
      chars := rest
      if inString then
        out := out.push c
        if escaped then escaped := false
        else if c == '\\' then escaped := true
        else if c == '"' then inString := false
        continue
      if c == '"' then
        inString := true
        out := out.push c
      else if c == '{' || c == '[' then
        out := out.push c
        let close := if c == '{' then '}' else ']'
        match chars with
        | d :: more =>
          if d == close then
            out := out.push close
            chars := more
          else out := out.push ' '
        | [] => out := out.push ' '
      else if c == '}' || c == ']' then
        out := (out.push ' ').push c
      else if c == ',' then out := out ++ ", "
      else if c == ':' then out := out ++ ": "
      else out := out.push c
  return out

/-- The line a failed command with effects ends with (SPEC.md §7.26.6). -/
def effectFailure (inp : Input) (c : Effects.ECommand) : Effects.Outcome → Option String
  | .ended => none
  | .failed f =>
    some (oneLine (object [("command", text c.name), ("result", text "failed"),
      ("failure", object ([("name", text f.name)] ++
        if f.fields.isEmpty then []
        else [("fields", object (f.fields.map fun (k, v) => (k, value inp v)))]))]))
  | .broken list =>
    some (oneLine (object [("command", text c.name), ("result", text "failed"),
      ("failure", object [("name", text "BrokenInvariant"),
        ("broken", array (list.map fun b => object [("parameter", text b.parameter),
          ("type", text b.typeName), ("invariant", text b.invariant)]))])]))

/-! ### `--audit`: what `RunProofs.lean` proves, checked again on this run -/

/-- Every way in which the run contradicts what `RunProofs.lean` states:
the Lean checker accepts each aggregate (as the run form has it, with the
invariants as written); every `new` action produces an initial state of the
lowered aggregate; every successful change action is a step of it, taken by
one of that action's own flat actions; every invariant holds on every
aggregate produced, and the lowered invariant reads the counts the same. -/
def audit (inp : Input) (c : Run.Command) : List String := Id.run do
  let call := callFn inp.functions (callDepth - 1)
  let erased := (inp.aggregates.zip inp.invariants).map fun (r, invs) => r.erase invs
  let lowered := erased.map (·.lower)
  let mut problems : List String := []
  for (e, low) in erased.zip lowered do
    if !(check low).violations.isEmpty then
      problems := s!"the Lean checker rejects {e.name} as the run form has it" :: problems
  let mut store : Store :=
    { lets := c.lets.map fun _ => none }
  let mut number := 0
  for step in c.steps do
    number := number + 1
    match runStepD call inp.aggregates inp.data inp.cdata store step with
    | .error _ => break
    | .ok (next, entry) =>
      match step, entry with
      | .create _ a k _, .aggregate _ made =>
        let r := inp.aggregates.getD a {}
        let e := erased.getD a { dims := [] }
        let low := lowered.getD a { name := "", dims := [] }
        let σ := (tagState r made).alpha e
        if !low.initials.contains σ then
          problems := s!"member {number}: {r.name}.{(r.creates.getD k {}).name} made {σ}, not an initial state of the lowered aggregate" :: problems
        problems := invariantProblems inp a made number ++ problems
      | .call target a k args, .aggregate _ after =>
        let r := inp.aggregates.getD a {}
        let e := erased.getD a { dims := [] }
        match store.lets.getD target none with
        | some before =>
          let σ := (tagState r before).alpha e
          let σ' := (tagState r after).alpha e
          -- The action as it ran: its conditions on data decided.
          let ran := match prepare call r (r.actions.getD k {})
              ((inp.data.getD a []).getD k {}) before args with
            | .ok (act, _) => act.erase
            | .error _ => e.actions.getD k {}
          let flat := e.steps ran
          if !(flat.any fun f => f.enabled σ && f.fire σ == σ') then
            problems := s!"member {number}: {r.name}.{(r.actions.getD k {}).name} went from {σ} to {σ'}, not a step of the lowered aggregate" :: problems
          problems := invariantProblems inp a after number ++ problems
        | none => problems := s!"member {number}: no aggregate" :: problems
      | _, _ => pure ()
      store := next
  return problems.reverse
where
  invariantProblems (inp : Input) (a : Nat) (v : AggVal) (number : Nat) : List String :=
    let r := inp.aggregates.getD a {}
    let invs := inp.invariants.getD a []
    let e := r.erase invs
    let σ := (tagState r v).alpha e
    (invs.filterMap fun (name, x) =>
      if !evalOn r v none x then
        some s!"member {number}: invariant {name} of {r.name} is broken"
      else if !(lowerExpr e.layout x).eval σ then
        some s!"member {number}: the lowered invariant {name} of {r.name} is false on {σ}"
      else none) ++
    -- The invariants that read data (SPEC.md §7.44): proved for every
    -- aggregate, so false on none that a run makes.
    (inp.rules.getD a []).filterMap (fun rule =>
      let params := v.fields ++ rule.tests.map fun t => Value.bool (evalOn r v none t)
      match eval (callFn inp.functions (callDepth - 1)) params [] rule.expr with
      | .ok (.bool false) => some s!"member {number}: invariant {rule.name} of {r.name} is broken"
      | _ => none) ++
    -- Those of the entities in it, at any depth (SPEC.md §7.45).
    v.fields.flatMap (entityProblems inp number)
  /-- The invariants that read data of every entity inside `v`. -/
  entityProblems (inp : Input) (number : Nat) : Value → List String
    | .list items => items.attach.flatMap fun ⟨x, _⟩ => entityProblems inp number x
    | .entity name fields dims =>
      let own := match inp.entityRules.find? (·.1 == name) with
        | some (_, rules) => rules.filterMap fun rule =>
          let params := fields ++ rule.tests.map fun t => Value.bool (entityTest dims t)
          match eval (callFn inp.functions (callDepth - 1)) params [] rule.expr with
          | .ok (.bool false) => some s!"member {number}: invariant {rule.name} of {name} is broken"
          | _ => none
        | none => []
      own ++ fields.attach.flatMap fun ⟨x, _⟩ => entityProblems inp number x
    | _ => []
  /-- A test of an entity's own states. -/
  entityTest (dims : List DimVal) : LExpr → Bool
    | .is d ss => ss.contains (stateOf dims d)
    | .not e => !entityTest dims e
    | .and x y => entityTest dims x && entityTest dims y
    | .or x y => entityTest dims x || entityTest dims y
    | .lit b => b
    | _ => false

end Run

end Entia.Ref

/-- The console host (SPEC.md §7.26.6) on this process's standard input
and output: `lineStart` says whether the last text written ended a line. -/
def ioConsole (lineStart firstLine : IO.Ref Bool) (kept : IO.Ref (List String)) :
    Entia.Effects.Console IO where
  write s := do
    let out ← IO.getStdout
    out.putStr (s ++ "\n")
    out.flush
    lineStart.set true
  later s := kept.modify (· ++ [s])
  finish := do
    let out ← IO.getStdout
    for s in ← kept.get do
      out.putStr (s ++ "\n")
    out.flush
    if !(← kept.get).isEmpty then lineStart.set true
    kept.set []
  ask q := do
    let out ← IO.getStdout
    out.putStr (q ++ " ")
    out.flush
    lineStart.set false
    let line ← (← IO.getStdin).getLine
    if line.isEmpty then return none
    let line := if line.endsWith "\n" then line.dropRight 1 else line
    let line := if line.endsWith "\r" then line.dropRight 1 else line
    let line := if (← firstLine.get) && line.startsWith "\uFEFF" then line.drop 1 else line
    firstLine.set false
    -- What was typed ended the line on the terminal.
    lineStart.set true
    return some line

/-- Runs a command with effects with the console host. Exit code 0 when it
ended, 1 when it failed. -/
def runEffects (inp : Entia.Ref.Run.Input) (fns : List Entia.Run.RFunction) (c : Entia.Effects.ECommand)
    (args : List String) : IO UInt32 := do
  if args.length != c.params.length then
    IO.eprintln s!"entia-ref: `{c.name}` takes {c.params.length} argument(s), found {args.length}"
    return 2
  let lineStart ← IO.mkRef true
  let firstLine ← IO.mkRef true
  let kept ← IO.mkRef ([] : List String)
  let outcome ← Entia.Effects.runCommand (ioConsole lineStart firstLine kept) fns c args
  match Entia.Ref.Run.effectFailure inp c outcome with
  | none => return 0
  | some line =>
    let out ← IO.getStdout
    if !(← lineStart.get) then out.putStr "\n"
    out.putStrLn line
    out.flush
    return 1

def runMain (args : List String) (audit : Bool) : IO UInt32 := do
  -- The run form is the first line of standard input; for a command with
  -- effects, what follows is what the command reads (SPEC.md §12.7).
  let stdin ← IO.getStdin
  let first ← stdin.getLine
  let (name, trace, arguments) ← match args with
    | [name] => pure (name, false, none)
    | [name, "--trace"] => pure (name, true, none)
    | name :: "--arguments" :: rest => pure (name, false, some rest)
    | _ =>
      IO.eprintln "usage: entia-ref [--audit] run <command> [--trace | --arguments <argument>...]   (the run form on stdin)"
      return 2
  let parsed ← match Json.parse first with
    | .ok j => pure (Except.ok j)
    | .error _ => do
      -- A run form on several lines: no command with effects reads after it.
      pure (Json.parse (first ++ (← stdin.readToEnd)))
  if audit then
    match parsed >>= fun j => do Entia.Ref.Run.typeProblems (← Entia.Ref.Run.input j) j with
    | .ok [] => pure ()
    | .ok problems =>
      for problem in problems do
        IO.eprintln s!"entia-ref: audit: {problem}"
      return 3
    | .error _ => pure ()
    match parsed >>= fun j => do Entia.Ref.Run.stepProblems (← Entia.Ref.Run.full j) j with
    | .ok [] => pure ()
    | .ok problems =>
      for problem in problems do
        IO.eprintln s!"entia-ref: audit: {problem}"
      return 3
    | .error e =>
      IO.eprintln s!"entia-ref: audit: the steps of the invariants cannot be read: {e}"
      return 3
  match parsed >>= fun j => do
      let inp ← Entia.Ref.Run.full j
      let functions ← Entia.Ref.Run.functions inp j
      return (inp, functions, ← Entia.Ref.Run.effectCommands inp j) with
  | .ok (inp, functions, effects) =>
    if let some c := effects.find? (·.name == name) then
      return ← runEffects inp functions c (arguments.getD [])
  | .error _ => pure ()
  if arguments.isSome then
    IO.eprintln s!"entia-ref: `{name}` is not a command with effects; it takes no arguments"
    return 2
  match parsed >>= fun j => do
      let inp ← Entia.Ref.Run.full j
      let commands ← (← Entia.Ref.arr (← Entia.Ref.field j "commands")).mapM
        (Entia.Ref.Run.command inp)
      let functions ← Entia.Ref.Run.functions inp j
      match commands.find? (·.name == name) with
      | some c => pure (inp, Sum.inl c)
      | none =>
        match functions.findIdx? (·.name == name) with
        | some i => pure (inp, Sum.inr (functions, i))
        | none => throw s!"no command or function `{name}`" with
  | .error msg =>
    IO.eprintln s!"entia-ref: {msg}"
    return 2
  | .ok (inp, .inr (functions, i)) =>
    IO.println (Entia.Ref.Run.functionResult inp functions i)
    return 0
  | .ok (inp, .inl c) =>
    if audit then
      let problems := Entia.Ref.Run.audit inp c
      if !problems.isEmpty then
        for problem in problems do
          IO.eprintln s!"entia-ref: audit of {name}: {problem}"
        return 3
    IO.println (Entia.Ref.Run.result inp c trace)
    return 0

def main (args : List String) : IO UInt32 := do
  if let "run" :: rest := args then return ← runMain rest false
  if let "--audit" :: "run" :: rest := args then return ← runMain rest true
  let input ← (← IO.getStdin).readToEnd
  -- The levels of entities that own entities (SPEC.md §7.14.10) are checked
  -- like aggregates, after them, and answered in the same order.
  match Json.parse input >>= fun j => do
      let aggregates ← (← Entia.Ref.arr (← Entia.Ref.field j "aggregates")).mapM
        Entia.Ref.aggregate
      let levels ← match j.getObjVal? "levels" with
        | .ok ls => (← Entia.Ref.arr ls).mapM Entia.Ref.aggregate
        | .error _ => pure []
      pure (aggregates ++ levels) with
  | .error msg =>
    IO.eprintln s!"entia-ref: {msg}"
    return 2
  | .ok aggregates =>
    -- The levels as the front end built them must have every step the run
    -- form says an action can make on one entity (`Entia.Run.covers`,
    -- PLAN.md E7c).
    match Json.parse input >>= fun j => do
        match j.getObjVal? "run", j.getObjVal? "levels" with
        | .ok run, .ok ls =>
          let inp ← Entia.Ref.Run.input run true
          let levels ← (← Entia.Ref.arr ls).mapM Entia.Ref.aggregate
          return levels.filter fun lvl => !Entia.Run.covers lvl.name inp.aggregates lvl
        | _, _ => return [] with
    | .error msg =>
      IO.eprintln s!"entia-ref: {msg}"
      return 2
    | .ok (_ :: _ ) =>
      IO.eprintln "entia-ref: audit: a level misses a step an action can make on one entity"
      return 3
    | .ok [] =>
      IO.println (Json.arr (aggregates.map Entia.Ref.result).toArray).compress
      return 0
