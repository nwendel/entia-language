import Entia.Core.Syntax
import Entia.Core.Eval

/-!
# Aggregates and entities at run time (SPEC.md §12.2, §12.3)

An aggregate is a value like an entity: its fields and its dimensions.
What a constructor, an action or a deletion does with one is a body of
the language of every function (`Entia.Core.Body`); here is what holds of
its result beside that: no two entities of one type in it share an
identity.

TRUSTED DEFINITIONS: `REntity`, `entitiesIn`, `firstRepeat`, `clash` and
`finish`; review them like spec text.
-/

namespace Entia.Run
open Entia.Core

/-- An aggregate or an entity at run time (§12.2): its fields, the identity
among them (§7.36), and its dimensions. -/
structure AggVal where
  fields : List Value
  dims : List DimVal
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

/-- §12.3: an identity that two entities of one type share anywhere in an
aggregate or an entity. -/
def clash (r : REntity) (a : AggVal) : Option Value :=
  firstRepeat [] (entitiesIn r.lists a.fields)

/-- §12.3: what a constructor or a change gives, unless two entities of one
type in it share an identity, at any depth: that they never do is proved
where the call is written (§7.14.1), so then the proof was wrong. -/
def finish (r : REntity) (result : AggVal) : Except Failure AggVal :=
  match clash r result with
  | some _ => .error unproved
  | none => .ok result

theorem finish_ok {r : REntity} {a b : AggVal} (h : finish r a = .ok b) :
    b = a ∧ clash r a = none := by
  unfold finish at h
  split at h
  · cases h
  · rename_i hc
    cases h
    exact ⟨rfl, hc⟩

end Entia.Run
