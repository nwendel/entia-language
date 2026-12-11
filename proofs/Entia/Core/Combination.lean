import Entia.Core.Expr

/-!
# Combinations (SPEC.md §7.31, X18)

`value Employee is Person and Contact` is a value whose fields are those
of its sides, in the order of the sides (§7.31.2). Nothing new runs: taking
a side is the run form's `shape` (a side with fields) or `field` (the side
without fields), §7.31.6, which `Entia.Run.eval` already gives a meaning
and `Entia.Types` already types. This file states what that layout gives:

* taking a side gives back exactly that side's fields (`take_first`,
  `take_second`, and `take_side` for the evaluator);
* two combinations are equal exactly when every side is equal
  (`combination_eq_iff`), which is "normal value rules" (§7.31.5).
-/

namespace Entia.Run
open Entia.Core

/-- The fields `s, s+1, ..., s+n-1` of a value are the `n` fields after the
first `s`. -/
theorem pick_range (fs : List Value) (s n : Nat) (h : s + n ≤ fs.length) :
    pickFields fs (List.range' s n) = some ((fs.drop s).take n) := by
  induction n generalizing s with
  | zero => simp [pickFields]
  | succ n ih =>
    have hs : s < fs.length := by omega
    have rest := ih (s + 1) (by omega)
    simp only [List.range'_succ, pickFields]
    rw [List.getElem?_eq_getElem hs, rest, List.drop_eq_getElem_cons hs]
    rfl

/-- The first side of a combination is its first fields. -/
theorem take_first (a b : List Value) :
    pickFields (a ++ b) (List.range' 0 a.length) = some a := by
  rw [pick_range _ _ _ (by simp)]
  simp

/-- The second side of a combination is the fields after the first side's. -/
theorem take_second (a b : List Value) :
    pickFields (a ++ b) (List.range' a.length b.length) = some b := by
  rw [pick_range _ _ _ (by simp)]
  simp

/-- Taking a side of a combination (the run form's `shape`, SPEC §7.31.4)
gives the side with exactly its own fields. -/
theorem take_side (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (of : Expr) (combination side : Name) (a b : List Value)
    (h : eval call params lets of = .ok (.record combination (a ++ b))) :
    eval call params lets (.shape of side (List.range' a.length b.length))
      = .ok (.record side b) := by
  have hp := take_second a b
  simp only [eval, h, bind, Except.bind, hp]
  rfl

/-- Two combinations with sides of the same lengths are equal exactly when
each side is (SPEC §7.31.5): equality is that of a value, nothing more and
nothing less. -/
theorem combination_eq_iff (name : Name) (a b a' b' : List Value)
    (h : a.length = a'.length) :
    Value.record name (a ++ b) = Value.record name (a' ++ b') ↔ a = a' ∧ b = b' := by
  constructor
  · intro heq
    injection heq with _ hfields
    exact List.append_inj hfields h
  · rintro ⟨rfl, rfl⟩
    rfl

end Entia.Run
