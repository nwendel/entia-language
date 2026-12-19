import Lean.Data.Json
import Entia.RunForm
import Entia.Core.ConstantRules

/-!
# `--certify`: the constants run again by the Lean reference (SPEC.md §7.42.6.2)

Unverified glue. `entia check --certify` hands `lean` the files of the
reference evaluator (`Entia.Text`, `Entia.Core.Value`, `Entia.Core.Eval`,
`Entia.Core.ConstantRules`, `Entia.RunForm` and this one) and a program's
constants as JSON, and evaluates `report` on it. The JSON has the program's
values, choices, refinements, invariants and functions as the run form has
them before the constants are worked out (SPEC.md §11.3), and per constant
its function, the places of its expression that view a value as a
refinement, and the value the compiled run gave (`null` when it is not a
literal, an entity).

Here the places of each constant's own expression become calls of the
guards of `Entia.Core.ConstantRules`, as the code generator tests them
(`checked_at` in `crates/entia_codegen`): a place that views a value as a
refinement checks the refinement's invariants; otherwise a call of a
function with `requires` checks them, `at`, `remainder` and `toInt` check
their rules, and a value made (`Name { }`, `with { }`) checks its
invariants. Every other function is read as `entia-ref` reads it.

`report` prints one JSON line per constant, `{"constant": <its place in the
list>, "result": "ok"}` when the run ends with the value the compiled run gave,
and otherwise `"broken"` with the rule, `"differs"` with both values, or
`"fails"` with the failure; then `{"constants": <how many>}`.
-/

namespace Entia.Certify
open Lean Entia.Run Entia.Ref Entia.Ref.Run

/-- The name a choice's case has in JSON, of its type as JSON writes it
(SPEC.md §7.29.6). -/
def caseName (j : Json) : Core.Name :=
  match j with
  | .str "bool" => "Bool"
  | .str "int" => "Int"
  | .str "decimal" => "Decimal"
  | .str "string" => "String"
  | .str "date" => "Date"
  | .str "instant" => "Instant"
  | _ => (j.getObjValAs? String "valueRef").toOption.getD ""

def names (j : Json) : Except String Names := do
  let values ← (← arr (← field j "values")).mapM fun v => do str (← field v "name")
  let choices ← match j.getObjVal? "choices" with
    | .ok list => (← arr list).mapM fun c => do return (← arr (← field c "cases")).map caseName
    | .error _ => pure []
  return { values, choices }

/-- The array under `k`, none when the key is missing. -/
def optArr (j : Json) (k : String) : Except String (List Json) :=
  match j.getObjVal? k with
  | .ok v => arr v
  | .error _ => pure []

def rules (ns : Names) (j : Json) : Except String Rules := do
  let values ← (← arr (← field j "values")).mapM fun v => do
    return (← str (← field v "name"), (← arr (← field v "fields")).length)
  let refinements ← (← optArr j "refinements").mapM str
  let invariants ← (← optArr j "invariants").mapM fun i => do
    return { of := ← nat (← field i "value"),
             refinement := ← (← field i "refinement").getBool?,
             name := ← str (← field i "name"),
             expr := ← exprIn ns noHook (← field i "expr") : Invariant }
  let requires ← (← arr (← field j "functions")).mapM fun f => do
    return (← str (← field f "name"), ← (← optArr f "requires").mapM fun r => do
      return (← str (← field r "name"), ← exprIn ns noHook (← field r "expr")))
  return { values, refinements, invariants, requires }

/-- What the places of a constant's own expression call (see above): `n`
is the number of the program's functions, `views` the places that view a
value as a refinement, with the refinement. -/
def hook (r : Rules) (n : Nat) (views : List (Nat × Nat)) : AtHook := fun read site of =>
  match views.lookup site with
  | some k => some do return .call (r.refinementGuard n k) [← read of]
  | none =>
    match of.getObjVal? "call" with
    | .ok c => (do
        let f ← nat (← field c "function")
        let args ← (← arr (← field c "args")).mapM read
        if ((r.requires.getD f ("", [])).2).isEmpty then
          return .call f args
        return .call (r.functionGuard n f) args) |> some
    | .error _ =>
    match of.getObjVal? "listAt" with
    | .ok a => some do
        return .call (r.atGuard n) [← read (← field a "of"), ← read (← field a "position")]
    | .error _ =>
    match of.getObjVal? "remainder" with
    | .ok pair => some do
        match ← arr pair with
        | [a, b] => return .call (r.remainderGuard n) [← read a, ← read b]
        | _ => throw "`remainder` takes two expressions"
    | .error _ =>
    match of.getObjVal? "toInt" with
    | .ok e => some do return .call (r.toIntGuard n) [← read e]
    | .error _ =>
    match of.getObjVal? "record", of.getObjVal? "with" with
    | .ok made, _ | .error _, .ok made => some do
        return .call (r.valueGuard n (← nat (← field made "value"))) [← read of]
    | .error _, .error _ => none

structure Constant where
  function : Nat
  views : List (Nat × Nat)
  value : Option Expr

/-- The functions, with the constants' places calling guards, the rules
and the constants. -/
def input (j : Json) : Except String (List RFunction × Rules × List Constant) := do
  let ns ← names j
  let r ← rules ns j
  let raw ← arr (← field j "functions")
  let n := raw.length
  let constants ← (← arr (← field j "constants")).mapM fun c => do
    let views ← (← optArr c "views").mapM fun v => do
      match ← nats v with
      | [site, k] => return (site, k)
      | _ => throw "a view is [place, refinement]"
    let value ← match c.getObjVal? "value" with
      | .ok .null | .error _ => pure none
      | .ok e => some <$> exprIn ns noHook e
    return { function := ← nat (← field c "function"), views, value : Constant }
  let fns ← raw.zipIdx.mapM fun (f, i) =>
    match constants.find? (·.function == i) with
    | some c => functionIn ns (hook r n c.views) f
    | none => functionIn ns noHook f
  return (fns, r, constants)

def line (members : List (String × Json)) : String := (Json.mkObj members).compress

partial def valueJson : Value → Json
  | .bool b => .bool b
  | .int n => .num n
  | .text s => .str s
  | .dec d => .str d
  | .none => .null
  | .some v => valueJson v
  | .list vs => .arr (vs.map valueJson).toArray
  | .record _ fs => .arr (fs.map valueJson).toArray
  | .entity name _ _ => .str s!"an entity {name}"
  | .case name _ v => Json.mkObj [(name, valueJson v)]

/-- What the reference makes of one constant. -/
def outcome (fns : List RFunction) (r : Rules) (c : Constant) (place : Nat) : String :=
  let said (result : String) (more : List (String × Json) := []) : String :=
    line ([("constant", (place : Json)), ("result", Json.str result)] ++ more)
  match r.runConstant fns c.function with
  | .ok v =>
    match c.value with
    | none => said "ok"
    | some e =>
      match eval (fun _ _ => .error stuck) [] [] e with
      | .ok given =>
        if Value.eq v given then said "ok"
        else said "differs" [("value", valueJson v), ("given", valueJson given)]
      | .error f => said "fails" [("failure", Json.str s!"the value given: {f.name}")]
  | .error f =>
    if f.name == "BrokenRule" then said "broken" (f.fields.map fun (k, v) => (k, valueJson v))
    else said "fails" [("failure", Json.str f.name)]

def report (text : String) : IO Unit := do
  match Json.parse text >>= input with
  | .error e => IO.println (line [("unreadable", Json.str e)])
  | .ok (fns, r, constants) =>
    for (c, place) in constants.zipIdx do
      IO.println (outcome fns r c place)
    IO.println (line [("constants", (constants.length : Json))])

end Entia.Certify
