import Entia.Core.Name

/-!
# Values at run time (SPEC.md §12.2, §12.8)

What running a command (`Entia.Core.Run`) and evaluating an expression
(`Entia.Core.Eval`) work on, and how a run fails. These files import
nothing but each other and `Entia.Text`, so `entia check --certify` can
hand them to `lean` as they are and run the reference evaluator on the
constants of a program (SPEC.md §7.42.6.2).

TRUSTED DEFINITIONS: `Value`, `Value.eq`, `Failure`. Review them like spec
text.
-/

namespace Entia.Run
open Entia.Core

/-! ## Values -/

/-- A value at run time. `text` is a `String`, `Date` or `Instant`; `dec` a
`Decimal` with its digits as written; an `entity` has its fields and, per
dimension, the state it is in with that state's fields. -/
inductive Value where
  | bool (b : Bool)
  | int (n : Int)
  | text (s : String)
  | dec (digits : String)
  | none
  | some (v : Value)
  | list (items : List Value)
  | record (name : Name) (fields : List Value)
  | entity (name : Name) (fields : List Value) (dims : List (Nat × List Value))
  /-- A choice holding its case `index` (SPEC §7.29.6); `name` is the
  case's name, as JSON writes it. -/
  | case (name : Name) (index : Nat) (v : Value)
  deriving Repr, Inhabited

/-- A dimension at run time: the index of its state and that state's fields. -/
abbrev DimVal := Nat × List Value

/-- The integer digits without leading zeros and the fraction digits without
trailing zeros: two decimals are the same number when these agree. -/
def decNorm (digits : String) : List Char × List Char :=
  let parts := digits.splitOn "."
  ((parts.getD 0 "").toList.dropWhile (· == '0'),
   ((parts.getD 1 "").toList.reverse.dropWhile (· == '0')).reverse)

mutual
/-- Equality (SPEC §12.3.1). Entities are never compared as wholes: an entity
is found by its key. -/
def Value.eq : Value → Value → Bool
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .text a, .text b => a == b
  | .dec a, .dec b => decNorm a == decNorm b
  | .none, .none => true
  | .some a, .some b => Value.eq a b
  | .list as, .list bs => Value.eqAll as bs
  | .record _ as, .record _ bs => Value.eqAll as bs
  | .case _ i a, .case _ j b => i == j && Value.eq a b
  | _, _ => false

def Value.eqAll : List Value → List Value → Bool
  | [], [] => true
  | a :: as, b :: bs => Value.eq a b && Value.eqAll as bs
  | _, _ => false
end

def Value.items : Value → List Value
  | .list vs => vs
  | _ => []

mutual
/-- Two values are the same value, part by part (§7.12.13: the entity a
value was worked out for). Unlike `Value.eq`, entities are compared too. -/
def Value.same : Value → Value → Bool
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .text a, .text b => a == b
  | .dec a, .dec b => a == b
  | .none, .none => true
  | .some a, .some b => Value.same a b
  | .list as, .list bs => Value.sameAll as bs
  | .record n as, .record m bs => n == m && Value.sameAll as bs
  | .entity n fs ds, .entity m gs es => n == m && Value.sameAll fs gs && Value.sameDims ds es
  | .case n i a, .case m j b => n == m && i == j && Value.same a b
  | _, _ => false

def Value.sameAll : List Value → List Value → Bool
  | [], [] => true
  | a :: as, b :: bs => Value.same a b && Value.sameAll as bs
  | _, _ => false

def Value.sameDims : List (Nat × List Value) → List (Nat × List Value) → Bool
  | [], [] => true
  | (i, a) :: as, (j, b) :: bs => i == j && Value.sameAll a b && Value.sameDims as bs
  | _, _ => false
end

/-- §7.12.13: with `values` worked out for the entities `entities` in
order, the value of the first entity that is `v`; none when none is. -/
def pickEach : List Value → List Value → Value → Value
  | e :: es, x :: xs, v => if e.same v then x else pickEach es xs v
  | _, _, _ => .none

/-- An entity taken apart. -/
structure Ent where
  name : Name := ""
  fields : List Value := []
  dims : List DimVal := []
  deriving Repr, Inhabited

def Value.toEnt : Value → Ent
  | .entity name fields dims => ⟨name, fields, dims⟩
  | _ => {}

def Ent.toValue (e : Ent) : Value := .entity e.name e.fields e.dims

/-- The state a dimension is in. -/
def stateOf (dims : List DimVal) (d : Nat) : Nat := (dims.getD d (0, [])).1

/-- The states of a list of dimensions. -/
def tagsOf (dims : List DimVal) : List Nat := dims.map (·.1)

theorem stateOf_eq (dims : List DimVal) (d : Nat) : stateOf dims d = (tagsOf dims).getD d 0 := by
  simp only [stateOf, tagsOf, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases dims[d]? <;> rfl

structure Failure where
  name : Name
  fields : List (Name × Value) := []
  /-- For `NotEnabled`: what did not hold, each as the members of a JSON
  object (§7.15.1). -/
  broken : List (List (Name × Value)) := []
  /-- For a failure of a declared type (SPEC §7.60.1): the value the command
  failed with, which `try` gives. -/
  value : Option Value := none
  deriving Repr, Inhabited

/-- The position of the first element that satisfies `p`. -/
def findIdx {α : Type} (p : α → Bool) : List α → Option Nat
  | [] => none
  | x :: xs => if p x then some 0 else (findIdx p xs).map (· + 1)

end Entia.Run
