import Entia.Core.Name

/-!
# Values at run time (SPEC.md §12.2, §12.8)

What running a command (`Entia.Core.Commands`) and evaluating an expression
(`Entia.Core.Eval`) work on, and how a run fails. These files import
nothing but each other and `Entia.Text`, so `entia check --certify` can
hand them to `lean` as they are and run the reference evaluator on the
constants of a program (SPEC.md §7.42.6.2).

TRUSTED DEFINITIONS: `Holder`, `Holder.given`, `Value`, `isLambda`, `Value.eqBy`, `Value.eq`, `Failure`, `REntity`, `entitiesIn`,
`firstRepeat`, `clash`. Review them like spec text.
-/

namespace Entia.Run
open Entia.Core

/-! ## Values -/

/-- Who holds an aggregate (SPEC §12.4.1, §7.28.2): nobody yet; the run, which
made it, by its number among those the run made, from 1; or the store that gave
it or was the first it was given to. -/
inductive Holder where
  | nobody
  | run (n : Nat)
  | store (name : Name)
  deriving Repr, DecidableEq, Inhabited

/-- Once a store is given it: that store's, unless it is another one's. -/
def Holder.given (store : Name) : Holder → Holder
  | .store name => .store name
  | _ => .store store

/-- A value at run time. `text` is a `String`, `Date` or `Instant`; `dec` a
`Decimal` with its digits as written; an `entity` has its fields and, per
dimension, the state it is in with that state's fields. `holder` is, for an
aggregate, who holds it; no program reads it. -/
inductive Value where
  | bool (b : Bool)
  | int (n : Int)
  | text (s : String)
  | dec (digits : String)
  | none
  | some (v : Value)
  | list (items : List Value)
  | record (name : Name) (fields : List Value)
  | entity (name : Name) (fields : List Value) (dims : List (Nat × List Value)) (holder : Holder := .nobody)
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

/-- Whether `name`, the case of a choice, is a lambda: the choice is a function
type and its value what the lambda read where it was written (SPEC §7.50.5).
`lambda` is a keyword, so no type or state has it in its name. -/
def isLambda (name : Name) : Bool := (name.splitOn ".lambda").length > 1

mutual
/-- Equality (SPEC §12.3.1); `digits`: a `Decimal` is equal to one with the same
digits only, `12.50` not to `12.5`. That is how what a lambda read is compared
(§7.50.8), since it may write them (§7.30.3): so equal functions give the same
results. Entities are never compared as wholes: an entity is found by its key. -/
def Value.eqBy : Bool → Value → Value → Bool
  | _, .bool a, .bool b => a == b
  | _, .int a, .int b => a == b
  | _, .text a, .text b => a == b
  | digits, .dec a, .dec b => if digits then a == b else decNorm a == decNorm b
  | _, .none, .none => true
  | digits, .some a, .some b => Value.eqBy digits a b
  | digits, .list as, .list bs => Value.eqAll digits as bs
  | digits, .record _ as, .record _ bs => Value.eqAll digits as bs
  | digits, .case n i a, .case _ j b => i == j && Value.eqBy (digits || isLambda n) a b
  | _, _, _ => false

def Value.eqAll : Bool → List Value → List Value → Bool
  | _, [], [] => true
  | digits, a :: as, b :: bs => Value.eqBy digits a b && Value.eqAll digits as bs
  | _, _, _ => false
end

/-- `=` (SPEC §12.3.1). -/
def Value.eq (a b : Value) : Bool := Value.eqBy false a b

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
  | .entity n fs ds i, .entity m gs es j =>
    n == m && i == j && Value.sameAll fs gs && Value.sameDims ds es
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
  holder : Holder := .nobody
  deriving Repr, Inhabited

def Value.toEnt : Value → Ent
  | .entity name fields dims holder => ⟨name, fields, dims, holder⟩
  | _ => {}

def Ent.toValue (e : Ent) : Value := .entity e.name e.fields e.dims e.holder

/-- What a start state says of its dimension (`Expr.state`). -/
def Value.state : Value → DimVal
  | .case _ i (.record _ held) => (i, held)
  | _ => (0, [])

/-- The state a dimension is in. -/
def stateOf (dims : List DimVal) (d : Nat) : Nat := (dims.getD d (0, [])).1

/-- The states of a list of dimensions. -/
def tagsOf (dims : List DimVal) : List Nat := dims.map (·.1)

theorem stateOf_eq (dims : List DimVal) (d : Nat) : stateOf dims d = (tagsOf dims).getD d 0 := by
  simp only [stateOf, tagsOf, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases dims[d]? <;> rfl

/-! ## Aggregates and entities (SPEC.md §12.2)

An aggregate is a value like an entity: its fields and its dimensions. -/

/-- An aggregate or an entity at run time (§12.2): its fields, the identity
among them (§7.36), and its dimensions. -/
structure AggVal where
  fields : List Value
  dims : List DimVal
  /-- Who holds it (`Value.entity`). -/
  holder : Holder := .nobody
  deriving Repr, Inhabited

/-- What running needs of an aggregate or an entity: its identity among its
fields, and its owned lists (§7.14.1): the field that holds each, and its
entity. -/
structure REntity where
  name : Name := ""
  key : Nat := 0
  lists : List (Nat × REntity) := []
  deriving Repr, Inhabited

theorem REntity.sizeOf_lists (e : REntity) : sizeOf e.lists < sizeOf e := by
  cases e; simp; omega

mutual
/-- Every entity held in the owned lists `lists` of an aggregate or entity
with fields `fields`, at every depth (§7.14.10): its entity type and its
identity, depth first, the lists in field order and each list in order. -/
def entitiesIn : List (Nat × REntity) → List Value → List (Name × Value)
  | [], _ => []
  | (f, e) :: rest, fields => itemsOf e (fields.getD f .none).items ++ entitiesIn rest fields
  termination_by ls => (sizeOf ls, 0)

def itemsOf (e : REntity) : List Value → List (Name × Value)
  | [] => []
  | v :: vs =>
    (e.name, v.toEnt.fields.getD e.key .none) :: (entitiesIn e.lists v.toEnt.fields ++ itemsOf e vs)
  termination_by vs => (sizeOf e, vs.length + 1)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ (REntity.sizeOf_lists e)
      | (apply Prod.Lex.right; simp)
end

/-- The identity of the first entry that has the entity type and the
identity of an entry before it (`seen` holds those). -/
def firstRepeat : List (Name × Value) → List (Name × Value) → Option Value
  | _, [] => none
  | seen, (n, k) :: rest =>
    if seen.any (fun (m, j) => m == n && j.eq k) then some k
    else firstRepeat ((n, k) :: seen) rest

/-- §7.14.1: an identity that two entities of one type share anywhere in an
aggregate or an entity with these fields. -/
def clash (r : REntity) (fields : List Value) : Option Value :=
  firstRepeat [] (entitiesIn r.lists fields)

structure Failure where
  name : Name
  fields : List (Name × Value) := []
  /-- For a failure of a declared type (SPEC §7.60.1): the value the command
  failed with, which `try` gives. -/
  value : Option Value := none
  deriving Repr, Inhabited

/-- The position of the first element that satisfies `p`. -/
def findIdx {α : Type} (p : α → Bool) : List α → Option Nat
  | [] => none
  | x :: xs => if p x then some 0 else (findIdx p xs).map (· + 1)

end Entia.Run
