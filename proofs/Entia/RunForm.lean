import Lean.Data.Json
import Entia.Core.Syntax
import Entia.Core.Eval

/-!
# The functions of the run form, read from JSON (SPEC.md §11.3)

Unverified glue, shared by `entia-ref` (`Main.lean`) and the re-check of
constants by `entia check --certify` (`Entia.Certify.Constants`, SPEC.md
§7.42.6.2): it reads expressions, blocks and functions of the run form as
`entia core` prints them into the reference evaluator's
`Entia.Run.Expr`. It imports only `Entia.Core.Eval`, so `--certify` hands it
to `lean` as it is.
-/

namespace Entia.Ref
open Lean

def field (j : Json) (k : String) : Except String Json := j.getObjVal? k

def arr (j : Json) : Except String (List Json) := (·.toList) <$> j.getArr?

def nat (j : Json) : Except String Nat := j.getNat?

def str (j : Json) : Except String String := j.getStr?

/-- An aggregate without an identity (SPEC.md §7.34) as a type of its own,
with an option in the field of its identity. The run form writes one as the
aggregate with `none` there (`draftsApart`). -/
def draftName (n : Core.Name) : Core.Name := s!"Unidentified<{n}>"

partial def ty (j : Json) : Except String Core.Ty :=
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
    -- An aggregate is an entity that nothing owns.
    (do return .entityRef (← str (← field j "aggregate"))) <|>
    (do return .entityRef (draftName (← str (← field j "unidentified")))) <|>
    -- What a deletion gives is the aggregate as it was, for a store to find.
    (do return .entityRef (← str (← field j "deleted"))) <|>
    (do return .choice (← str (← field j "choice"))) <|>
    throw s!"not a Core type: {j.compress}"

namespace Run
open Entia.Run

def nats (j : Json) : Except String (List Nat) := do (← arr j).mapM nat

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

/-- What the readers need besides the JSON: the names of the values, by
index, and of each choice's cases, as JSON writes them (SPEC.md §7.29.6). -/
structure Names where
  values : List Core.Name := []
  choices : List (List Core.Name) := []
  /-- The names of the choices, in the same order. -/
  choiceNames : List Core.Name := []
  /-- The names of the commands, in the run form's order: a
  call of a command names it, and `Block.command` keeps its place. -/
  commands : List String := []
  /-- What each aggregate and entity declares, in the order of `bodies`:
  its name and the names of its actions, the deletions after them
  (`Owner`). -/
  owners : List (String × List String) := []
  /-- Each aggregate and entity with the lists it owns. -/
  entities : List REntity := []

/-- The array under `k`, none when the key is missing. -/
def optArr (j : Json) (k : String) : Except String (List Json) :=
  match j.getObjVal? k with
  | .ok v => arr v
  | .error _ => pure []

/-- What execution needs of `name`, with its own owned lists. An entity
never owns itself (E0900), so this ends. -/
partial def owned (shapes : List (Core.Name × Json)) (lists : List (Core.Name × List Nat))
    (name : Core.Name) : Except String REntity := do
  let some sh := shapes.lookup name | throw s!"unknown entity {name}"
  let fields ← arr (← field sh "fields")
  let lists' ← ((lists.lookup name).getD []).mapM fun f => do
    let some of := fields[f]? | throw s!"no field {f} in {name}"
    let child ← str (← field (← field (← field of "type") "list") "entityRef")
    return (f, ← owned shapes lists child)
  let key ← match field sh "key" with
    | .ok k => nat k
    | .error _ => pure 0
  return { name, key, lists := lists' }

/-- Every aggregate and entity of a run form, in the order of `bodies`. -/
def entitiesOf (j : Json) : Except String (List REntity) := do
  let shapes ← ((← optArr j "entities") ++ (← optArr j "aggregates")).mapM fun s => do
    return (← str (← field s "name"), s)
  let lists ← (← optArr j "bodies").mapM fun b => do
    return (← str (← field b "owner"), ← nats (← field b "lists"))
  lists.mapM fun (name, _) => owned shapes lists name

/-- What to make of a place where something is proved (`at`, SPEC.md
§7.19.3), given the reader of an expression, the place and its expression;
`none` reads the expression as it is. -/
abbrev AtHook := (Json → Except String Expr) → Nat → Json → Option (Except String Expr)

/-- Every place read as its expression: how `entia-ref` reads a run form. -/
def noHook : AtHook := fun _ _ _ => none

partial def exprIn (names : Names) (hook : AtHook) (j : Json) : Except String Expr :=
  let pair (k : String) (make : Expr → Expr → Expr) : Except String Expr := do
    match ← arr (← field j k) with
    | [l, r] => return make (← exprIn names hook l) (← exprIn names hook r)
    | _ => throw s!"`{k}` takes two expressions"
  (do return .bool (← (← field j "bool").getBool?)) <|>
  (do return .int (← (← field j "int").getInt?)) <|>
  (do return .text (← str (← field j "text"))) <|>
  (do return .dec (← str (← field j "dec"))) <|>
  (do let _ ← field j "none"; return .none) <|>
  (do return .some (← exprIn names hook (← field j "some"))) <|>
  (do return .list (← (← arr (← field (← field j "list") "items")).mapM (exprIn names hook))) <|>
  (do
    let r ← field j "record"
    let name := names.values.getD (← nat (← field r "value")) ""
    return .record name (← (← arr (← field r "fields")).mapM (exprIn names hook))) <|>
  (do
    let w ← field j "with"
    let changes ← (← arr (← field w "fields")).mapM fun entry => do
      match ← arr entry with
      | [i, e] => return (← nat i, ← exprIn names hook e)
      | _ => throw "a `with` entry is [field, expression]"
    return .withFields (← exprIn names hook (← field w "base")) changes) <|>
  (do
    -- A place where something is proved (SPEC.md §7.19.3): its expression,
    -- or what `hook` makes of the place.
    let a ← field j "at"
    let site ← nat (← field a "site")
    let of ← field a "of"
    match hook (exprIn names hook) site of with
    | some made => made
    | none => exprIn names hook of) <|>
  (do
    let s ← field j "shape"
    let name := names.values.getD (← nat (← field s "shape")) ""
    return .shape (← exprIn names hook (← field s "of")) name (← nats (← field s "fields"))) <|>
  (do
    let f ← field j "field"
    return .field (← exprIn names hook (← field f "of")) (← nat (← field f "field"))) <|>
  (do
    -- The aggregate before the step is a record of its fields
    -- (`Entia.Run.before`).
    let f ← field j "aggregateField"
    return .field (← exprIn names hook (← field f "of")) (← nat (← field f "field"))) <|>
  (do return .param (← nat (← field j "param"))) <|>
  (do return .letVal (← nat (← field j "let"))) <|>
  (do
    let c ← field j "call"
    return .call (← nat (← field c "function")) (← (← arr (← field c "args")).mapM (exprIn names hook))) <|>
  (do
    let n ← field j "neg"
    return .neg (← (← field n "dec").getBool?) (← exprIn names hook (← field n "of"))) <|>
  (do
    let a ← field j "arith"
    return .arith (← arithOp (← field a "op")) (← (← field a "dec").getBool?)
      (← exprIn names hook (← field a "left")) (← exprIn names hook (← field a "right"))) <|>
  (do
    let o ← field j "order"
    return .order (← orderOp (← field o "op")) (← (← field o "dec").getBool?)
      (← exprIn names hook (← field o "left")) (← exprIn names hook (← field o "right"))) <|>
  (do
    let o ← field j "textBefore"
    return .textBefore ((← (← field o "of").getStr?) == "instant")
      (← exprIn names hook (← field o "left")) (← exprIn names hook (← field o "right"))) <|>
  (do
    let e ← field j "equal"
    return .equal (← exprIn names hook (← field e "left")) (← exprIn names hook (← field e "right"))) <|>
  (do return .not (← exprIn names hook (← field j "not"))) <|>
  (do return .length (← exprIn names hook (← field j "length"))) <|>
  (do
    let d ← field j "distinct"
    let name ← str (← field d "entity")
    let some r := names.entities.find? (·.name == name)
      | throw s!"nothing called `{name}` in the run form"
    return .distinct r (← exprIn names hook (← field d "of"))) <|>
  (do return .trim (← exprIn names hook (← field j "trim"))) <|>
  (do return .count (← exprIn names hook (← field j "listCount"))) <|>
  (do
    let a ← field j "listAt"
    return .itemAt (← exprIn names hook (← field a "of")) (← exprIn names hook (← field a "position"))) <|>
  (do
    let a ← field j "listAppend"
    return .append (← exprIn names hook (← field a "of")) (← exprIn names hook (← field a "item"))) <|>
  (do
    let f ← field j "entityField"
    return .field (← exprIn names hook (← field f "of")) (← nat (← field f "field"))) <|>
  (do
    let f ← field j "entityState"
    return .entityState (← exprIn names hook (← field f "of")) (← nat (← field f "dim"))) <|>
  (do
    let w ← field j "entityWith"
    let changes ← (← arr (← field w "fields")).mapM fun entry => do
      match ← arr entry with
      | [i, e] => return (← nat i, ← exprIn names hook e)
      | _ => throw "an `entityWith` entry is [field, expression]"
    return .entityWith (← exprIn names hook (← field w "of")) changes) <|>
  (do
    let e ← field j "entity"
    let dims ← (← arr (← field e "start")).mapM fun entry => do
      match ← arr entry with
      | [s, held] => return (← nat s, ← (← arr held).mapM (exprIn names hook))
      | _ => throw "a start is [state, fields]"
    return .entity (← str (← field e "entity"))
      (← (← arr (← field e "fields")).mapM (exprIn names hook)) dims) <|>
  (do
    let m ← field j "entityMove"
    return .entityMove (← exprIn names hook (← field m "of")) (← nat (← field m "dim"))
      (← nat (← field m "target"))
      (← (← arr (← field m "fields")).mapM (exprIn names hook))) <|>
  (do
    let f ← field j "stateField"
    return .stateField (← exprIn names hook (← field f "of")) (← nat (← field f "dim"))
      (← nat (← field f "state")) (← nat (← field f "index"))) <|>
  (do
    let f ← field j "listFind"
    return .listFind (← exprIn names hook (← field f "of")) (← match (← field f "field") with
        | .null => pure none
        | n => return some (← nat n))
      (← exprIn names hook (← field f "key"))) <|>
  (do
    let u ← field j "listUpdate"
    return .listUpdate (← exprIn names hook (← field u "of")) (← exprIn names hook (← field u "position"))
      (← exprIn names hook (← field u "item"))) <|>
  (do
    let r ← field j "listRemoveAt"
    return .listRemoveAt (← exprIn names hook (← field r "of")) (← exprIn names hook (← field r "position"))) <|>
  (do
    let m ← field j "listMap"
    return .listMap (← ty (← field m "from")) (← ty (← field m "to")) (← exprIn names hook (← field m "of")) (← exprIn names hook (← field m "item"))) <|>
  (do
    let m ← field j "listAll"
    return .listAll (← exprIn names hook (← field m "of")) (← exprIn names hook (← field m "item"))) <|>
  -- What holds for whatever a function is given is proved, and no run asks it
  -- (SPEC.md §7.63.7).
  (do
    let _ ← field j "forEvery"
    return .bool true) <|>
  (do
    let o ← field j "once"
    return .once (← ty (← field o "ty")) (← exprIn names hook (← field o "of")) (← exprIn names hook (← field o "item"))) <|>
  (do
    let c ← field j "choose"
    return .choose (← exprIn names hook (← field c "cond")) (← exprIn names hook (← field c "then"))
      (← exprIn names hook (← field c "otherwise"))) <|>
  (do return .isInt (← exprIn names hook (← field j "isInt"))) <|>
  (do return .toInt (← exprIn names hook (← field j "toInt"))) <|>
  (do return .isNone (← exprIn names hook (← field j "isNone"))) <|>
  (do return .held (← exprIn names hook (← field j "held"))) <|>
  (do return .join (← (← arr (← field j "join")).mapM (exprIn names hook))) <|>
  (do
    let c ← field j "case"
    let choice ← nat (← field c "choice")
    let index ← nat (← field c "case")
    let name := ((names.choices.getD choice []).getD index "")
    return .inCase (names.choiceNames.getD choice "") index name (← exprIn names hook (← field c "of"))) <|>
  (do
    let c ← field j "else"
    return .orElse (← (← field c "keep").getBool?) (← exprIn names hook (← field c "of"))
      (← exprIn names hook (← field c "otherwise"))) <|>
  (do
    let c ← field j "caseOf"
    return .caseOf (← nat (← field c "case")) (← exprIn names hook (← field c "of"))) <|>
  (do
    let c ← field j "isCase"
    return .isCase (← nat (← field c "case")) (← exprIn names hook (← field c "of"))) <|>
  pair "remainder" .remainder <|>
  pair "and" .and <|> pair "or" .or <|> pair "implies" .implies <|>
  throw s!"not an expression: {j.compress}"

/-- The place of the aggregate or entity `name`, with what it declares. -/
def owner (names : Names) (name : String) : Except String (Nat × List String) := do
  let some i := names.owners.findIdx? (·.1 == name)
    | throw s!"nothing called `{name}` in the run form"
  return (i, (names.owners.getD i ("", [])).2)

/-- The statements of a block of a function (SPEC.md §11.3). -/
partial def blockIn (names : Names) (hook : AtHook) : List Json → Except String Block
  | [] => return .done
  | j :: rest =>
    (do return .ret (← exprIn names hook (← field j "return"))) <|>
    (if j == .str "stop" then return .stop else throw "not `stop`") <|>
    (do return .write (← exprIn names hook (← field j "write")) (← blockIn names hook rest)) <|>
    (do
      let d ← field j "defer"
      return .deferWrite (← exprIn names hook (← field d "write")) (← blockIn names hook rest)) <|>
    (do
      let a ← field j "ask"
      return .ask (← nat (← field a "slot")) (← exprIn names hook (← field a "question"))
        (← blockIn names hook rest)) <|>
    (do
      let l ← field j "let"
      return .letS (← nat (← field l "slot")) (← exprIn names hook (← field l "value"))
        (← blockIn names hook rest)) <|>
    (do
      let c ← field j "check"
      return .check (← exprIn names hook (← field c "cond")) (← blockIn names hook rest)) <|>
    (do
      let i ← field j "if"
      return .ifS (← exprIn names hook (← field i "cond")) (← blockIn names hook (← arr (← field i "then")))
        (← blockIn names hook (← arr (← field i "otherwise"))) (← blockIn names hook rest)) <|>
    (do
      let m ← field j "match"
      let arms ← (← arr (← field m "arms")).mapM fun a => do blockIn names hook (← arr a)
      return matchS (← exprIn names hook (← field m "of")) arms (← blockIn names hook rest)) <|>
    (do
      let r ← field j "repeat"
      return .repeatS (← blockIn names hook (← arr (← field r "body"))) (← blockIn names hook rest)) <|>
    (do
      let f ← field j "fail"
      return .fail (← str (← field f "failure")) (← exprIn names hook (← field f "value"))) <|>
    (do
      let t ← field j "try"
      let failures ← (← arr (← field t "failures")).mapM fun f => do
        return (← str (← field f "failure"), ← nat (← field f "slot"))
      return .tryS (← blockIn names hook (← arr (← field t "body"))) (← nat (← field t "tag"))
        failures (← blockIn names hook rest)) <|>
    (do
      let c ← field j "command"
      let name ← str (← field c "command")
      let some i := names.commands.idxOf? name
        | throw s!"no command `{name}` in the run form"
      let k ← match field c "slot" with
        | .ok v => some <$> nat v
        | .error _ => pure none
      return .command k i (← (← arr (← field c "args")).mapM (exprIn names hook))
        (← blockIn names hook rest)) <|>
    (do
      let c ← field j "make"
      return .agg (.make (← nat (← field c "slot")) (← exprIn names hook (← field c "value")))
        (← blockIn names hook rest)) <|>
    (do
      let c ← field j "act"
      let (o, actions) ← owner names (← str (← field c "aggregate"))
      let some k := actions.idxOf? (← str (← field c "action"))
        | throw "an action the run form does not have"
      return .agg (.act (← nat (← field c "slot")) o k
          (← (← arr (← field c "args")).mapM (exprIn names hook)))
        (← blockIn names hook rest)) <|>
    (do
      let c ← field j "identify"
      let (o, _) ← owner names (← str (← field c "aggregate"))
      return .agg (.identify (← nat (← field c "slot")) (← nat (← field c "source")) o
          (← exprIn names hook (← field c "identity"))) (← blockIn names hook rest)) <|>
    (do
      let c ← field j "store"
      let store ← str (← field c "store")
      let k ← nat (← field c "slot")
      let (o, _) ← owner names (← str (← field c "aggregate"))
      let id := do exprIn names hook (← field c "id")
      let s ← match ← str (← field c "op") with
        | "insert" => pure (AggStmt.insert store k o)
        | "save" => pure (.save store k o)
        | "assign" => match ← id with
          | .letVal source => pure (.assign store k source o)
          | _ => throw "`assign` takes a `let`"
        | "get" => pure (.get store k o (← id))
        | "exists" => pure (.exist store k o (← id))
        | "all" => pure (.all store k o)
        | "delete" => pure (.delete store k o)
        | other => throw s!"not an operation of a store: {other}"
      return .agg s (← blockIn names hook rest)) <|>
    (do
      let f ← field j "for"
      return .loop (← nat (← field f "slot")) (← exprIn names hook (← field f "from"))
        (← exprIn names hook (← field f "to")) (← blockIn names hook (← arr (← field f "body")))
        (← blockIn names hook rest)) <|>
    throw s!"not a statement: {j.compress}"

def functionIn (names : Names) (hook : AtHook) (j : Json) : Except String RFunction := do
  return {
    name := ← str (← field j "name")
    body := ← blockIn names hook (← arr (← field j "body")) }

end Run

end Entia.Ref
