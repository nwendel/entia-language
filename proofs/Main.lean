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
    (do return .aggregateRef (← str (← field j "aggregateRef"))) <|>
    throw s!"not a Core type: {j.compress}"

def fields (j : Json) : Except String (List Core.Field) := do
  (← arr j).mapM fun f => do return ⟨← str (← field f "name"), ← ty (← field f "type")⟩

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
           lists, creates, actions, invariants }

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
    ("dead", toJson dead)]

end Entia.Ref

def main : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  match Json.parse input >>= fun j => do
      (← Entia.Ref.arr (← Entia.Ref.field j "aggregates")).mapM Entia.Ref.aggregate with
  | .error msg =>
    IO.eprintln s!"entia-ref: {msg}"
    return 2
  | .ok aggregates =>
    IO.println (Json.arr (aggregates.map Entia.Ref.result).toArray).compress
    return 0
