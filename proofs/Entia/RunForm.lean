import Lean.Data.Json
import Entia.Core.Eval

/-!
# The functions of the run form, read from JSON (SPEC.md §11.3)

Unverified glue, shared by `entia-ref` (`Main.lean`) and the re-check of
constants by `entia check --certify` (`Entia.Certify.Constants`, SPEC.md
§7.42.6.2): it reads expressions, blocks and functions of the run form as
`entia core --run` prints them into the reference evaluator's
`Entia.Run.Expr`. It imports only `Entia.Core.Eval`, so `--certify` hands it
to `lean` as it is.
-/

namespace Entia.Ref
open Lean

def field (j : Json) (k : String) : Except String Json := j.getObjVal? k

def arr (j : Json) : Except String (List Json) := (·.toList) <$> j.getArr?

def nat (j : Json) : Except String Nat := j.getNat?

def str (j : Json) : Except String String := j.getStr?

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
  /-- The names of the commands, in the run form's order: a
  call of a command names it, and `Block.command` keeps its place. -/
  commands : List String := []
  /-- The aggregates of the run form, in order: each with the names of its
  constructors and of its actions (deletions among them), in order. -/
  aggregates : List (String × List String × List String) := []
  /-- The entities, in order: each with the names of its constructors. -/
  entities : List (String × List String) := []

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
    let e ← field j "equal"
    return .equal (← exprIn names hook (← field e "left")) (← exprIn names hook (← field e "right"))) <|>
  (do return .not (← exprIn names hook (← field j "not"))) <|>
  (do return .length (← exprIn names hook (← field j "length"))) <|>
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
    return .listMap (← exprIn names hook (← field m "of")) (← exprIn names hook (← field m "item"))) <|>
  (do
    let m ← field j "listAll"
    return .listAll (← exprIn names hook (← field m "of")) (← exprIn names hook (← field m "item"))) <|>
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
    return .inCase index name (← exprIn names hook (← field c "of"))) <|>
  (do
    let c ← field j "else"
    return .orElse (← (← field c "keep").getBool?) (← exprIn names hook (← field c "of"))
      (← exprIn names hook (← field c "otherwise"))) <|>
  (do
    let c ← field j "caseOf"
    return .caseOf (← nat (← field c "case")) (← exprIn names hook (← field c "of"))) <|>
  pair "remainder" .remainder <|>
  pair "and" .and <|> pair "or" .or <|> pair "implies" .implies <|>
  throw s!"not an expression: {j.compress}"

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
      let named := fun (j : Json) => do (← arr j).mapM fun entry => do
        match ← arr entry with
        | [n, e] => return (← str n, ← exprIn names hook e)
        | _ => throw "a named value is [name, expression]"
      let rules ← (← arr (← field c "rules")).mapM fun r => do
        return (← exprIn names hook (← field r "cond"), ← named (← field r "names"))
      return .check (← str (← field c "failure")) (← named (← field c "fields")) rules
        (← blockIn names hook rest)) <|>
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
      let c ← field j "create"
      let aggregate ← str (← field c "aggregate")
      let some a := names.aggregates.findIdx? (·.1 == aggregate)
        | throw s!"no aggregate `{aggregate}` in the run form"
      let (_, creates, _) := names.aggregates.getD a ("", [], [])
      let some k := creates.idxOf? (← str (← field c "create"))
        | throw "a constructor the run form does not have"
      return .agg (.create (← nat (← field c "slot")) a k
          (← (← arr (← field c "args")).mapM (exprIn names hook)))
        (← blockIn names hook rest)) <|>
    (do
      let c ← field j "make"
      let entity ← str (← field c "entity")
      let some e := names.entities.findIdx? (·.1 == entity)
        | throw s!"no entity `{entity}` in the run form"
      let some k := (names.entities.getD e ("", [])).2.idxOf? (← str (← field c "create"))
        | throw "a constructor the run form does not have"
      return .agg (.make (← nat (← field c "slot")) e k
          (← (← arr (← field c "args")).mapM (exprIn names hook)))
        (← blockIn names hook rest)) <|>
    (do
      let c ← field j "act"
      let aggregate ← str (← field c "aggregate")
      let some a := names.aggregates.findIdx? (·.1 == aggregate)
        | throw s!"no aggregate `{aggregate}` in the run form"
      let (_, _, actions) := names.aggregates.getD a ("", [], [])
      let some k := actions.idxOf? (← str (← field c "action"))
        | throw "an action the run form does not have"
      return .agg (.act (← nat (← field c "slot")) a k
          (← (← arr (← field c "args")).mapM (exprIn names hook)))
        (← blockIn names hook rest)) <|>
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
