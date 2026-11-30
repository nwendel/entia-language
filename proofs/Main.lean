import Lean.Data.Json
import Entia

/-!
# `entia-ref`: the Lean reference model checker as a program

Reads a Core IR program as JSON on stdin (SPEC.md §11.1, as printed by
`entia core`) and prints, as a JSON array with one entry per entity, the
result of `Entia.Core.check`: violated invariants with counterexample paths
(the initial state as an index into the initial states, then action
indices), unreachable states, and dead actions.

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
    throw s!"not a Core type: {j.compress}"

def fields (j : Json) : Except String (List Core.Field) := do
  (← arr j).mapM fun f => do return ⟨← str (← field f "name"), ← ty (← field f "type")⟩

partial def tagExpr (j : Json) : Except String TagExpr :=
  (do
    let a ← arr (← field j "is")
    match a with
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
  throw s!"not a tag expression: {j.compress}"

def entity (j : Json) : Except String EntityDecl := do
  let dims ← (← arr (← field j "dims")).mapM fun d => do
    let states ← (← arr (← field d "states")).mapM fun s => do
      return ({ name := ← str (← field s "name"), fields := ← fields (← field s "fields") } : State)
    return ({ name := ← str (← field d "name"), states } : Dimension)
  let creates ← (← arr (← field j "creates")).mapM fun c => do
    return ({ name := ← str (← field c "name"),
              start := ← (← arr (← field c "start")).mapM nat } : Create)
  let actions ← (← arr (← field j "actions")).mapM fun a => do
    let moves ← (← arr (← field a "moves")).mapM fun m => do
      return ({ dim := ← nat (← field m "dim"),
                sources := ← (← arr (← field m "sources")).mapM nat,
                target := ← nat (← field m "target") } : Move)
    return ({ name := ← str (← field a "name"),
              delete := ← (← field a "delete").getBool?,
              moves,
              guard := ← tagExpr (← field a "guard") } : Action)
  let invariants ← (← arr (← field j "invariants")).mapM fun i => do
    return ({ name := ← str (← field i "name"), expr := ← tagExpr (← field i "expr") } : Invariant)
  return { name := ← str (← field j "name"), fields := ← fields (← field j "fields"),
           dims, creates, actions, invariants }

def result (e : EntityDecl) : Json :=
  let r := check e
  Json.mkObj [
    ("violations", Json.arr (r.violations.map fun v =>
      Json.mkObj [
        ("invariant", toJson v.index),
        ("start", toJson (e.initials.idxOf v.start)),
        ("path", toJson (v.path.map fun a => e.actions.idxOf a))]).toArray),
    ("unreachable", Json.arr (r.unreachable.map fun (i, j) => toJson [i, j]).toArray),
    ("dead", toJson r.dead)]

end Entia.Ref

def main : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  match Json.parse input >>= fun j => do
      (← Entia.Ref.arr (← Entia.Ref.field j "entities")).mapM Entia.Ref.entity with
  | .error msg =>
    IO.eprintln s!"entia-ref: {msg}"
    return 2
  | .ok entities =>
    IO.println (Json.arr (entities.map Entia.Ref.result).toArray).compress
    return 0
