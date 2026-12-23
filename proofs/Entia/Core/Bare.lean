import Entia.Core.VerifySound
import Entia.Core.ExprMono

/-!
# Values without what their states hold (SPEC.md §7.44.5)

An invariant reads the state an entity is in, never the fields of that
state (`E0900`), and no expression can: `Entia.Run.eval` reads the index of
a state only, and entities are never compared as wholes (`Value.eq`). The
steps of an action leave what a move fills in out (§7.45.9). `Value.bare`
is a value with the fields of every state in it left out; a step and the
run agree on it.
-/

namespace Entia.Verify
open Entia.Core Entia.Run

mutual
/-- The value with the fields of the states of every entity in it left
out. -/
def bare : Value → Value
  | .some v => .some (bare v)
  | .list vs => .list (bareAll vs)
  | .record n vs => .record n (bareAll vs)
  | .entity n fs ds => .entity n (bareAll fs) (ds.map fun d => (d.1, []))
  | .case n i v => .case n i (bare v)
  | v => v

def bareAll : List Value → List Value
  | [] => []
  | v :: rest => bare v :: bareAll rest
end

theorem bareAll_eq : ∀ vs : List Value, bareAll vs = vs.map bare
  | [] => rfl
  | v :: rest => by simp [bareAll, bareAll_eq rest]

/-- The entity with the fields of its states, and of the entities in it,
left out. -/
def bareEnt (e : Ent) : Ent :=
  { e with fields := e.fields.map bare, dims := e.dims.map fun d => (d.1, []) }

theorem bare_toValue (e : Ent) : bare e.toValue = (bareEnt e).toValue := by
  simp [Ent.toValue, bare, bareEnt, bareAll_eq]

theorem bare_toEnt : ∀ v : Value, bareEnt v.toEnt = (bare v).toEnt
  | .entity n fs ds => by simp [Value.toEnt, bareEnt, bare, bareAll_eq]
  | .bool _ | .int _ | .text _ | .dec _ | .none | .some _ | .list _ | .record _ _
  | .case _ _ _ => by simp [Value.toEnt, bareEnt, bare]

theorem bare_items : ∀ v : Value, v.items.map bare = (bare v).items
  | .list vs => by simp [Value.items, bare, bareAll_eq]
  | .bool _ | .int _ | .text _ | .dec _ | .none | .some _ | .entity _ _ _ | .record _ _
  | .case _ _ _ => by simp [Value.items, bare]

theorem bare_getD (vs : List Value) (i : Nat) :
    bare (vs.getD i .none) = (vs.map bare).getD i .none := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases vs[i]? <;> simp [bare]

theorem stateOf_bare (e : Ent) (d : Nat) : stateOf (bareEnt e).dims d = stateOf e.dims d := by
  simp only [stateOf, bareEnt, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases e.dims[d]? <;> simp

/-- Two values that differ at most in what their states hold. -/
def Same (v w : Value) : Prop := bare v = bare w

/-- Two entities that differ at most in what their states, and those of the
entities in them, hold. -/
def SameE (x y : Ent) : Prop := bareEnt x = bareEnt y

theorem Same.rfl' (v : Value) : Same v v := rfl
theorem SameE.rfl' (x : Ent) : SameE x x := rfl

theorem SameE.value {x y : Ent} (h : SameE x y) : Same x.toValue y.toValue := by
  unfold Same; rw [bare_toValue, bare_toValue, h]

theorem Same.ent {v w : Value} (h : Same v w) : SameE v.toEnt w.toEnt := by
  unfold SameE; rw [bare_toEnt, bare_toEnt, h]

theorem same_list {xs ys : List Value} : Same (.list xs) (.list ys) ↔ xs.map bare = ys.map bare := by
  simp [Same, bare, bareAll_eq]

theorem Same.items {v w : Value} (h : Same v w) : v.items.map bare = w.items.map bare := by
  rw [bare_items, bare_items, h]

theorem same_getD {xs ys : List Value} (h : xs.map bare = ys.map bare) (i : Nat) :
    Same (xs.getD i .none) (ys.getD i .none) := by
  unfold Same; rw [bare_getD, bare_getD, h]

theorem SameE.fields {x y : Ent} (h : SameE x y) : x.fields.map bare = y.fields.map bare :=
  by
  have h' := congrArg Ent.fields (show bareEnt x = bareEnt y from h)
  exact h'

theorem SameE.dims {x y : Ent} (h : SameE x y) :
    (x.dims.map fun d => (d.1, ([] : List Value))) = y.dims.map fun d => (d.1, []) :=
  by
  have h' := congrArg Ent.dims (show bareEnt x = bareEnt y from h)
  exact h'

theorem SameE.name {x y : Ent} (h : SameE x y) : x.name = y.name := by
  have h' := congrArg Ent.name (show bareEnt x = bareEnt y from h)
  exact h'

/-- The same field given values that agree. -/
theorem SameE.set {x y : Ent} (h : SameE x y) (f : Nat) {v w : Value} (hv : Same v w) :
    SameE { x with fields := x.fields.set f v } { y with fields := y.fields.set f w } := by
  have h1 := h.fields; have h2 := h.dims; have h3 := h.name
  unfold Same at hv
  simp only [SameE, bareEnt, List.map_set, h1, h2, h3, hv]

/-- The same move, whatever each fills in. -/
theorem SameE.move {x y : Ent} (h : SameE x y) (d t : Nat) (hx hy : List Value) :
    SameE { x with dims := x.dims.set d (t, hx) } { y with dims := y.dims.set d (t, hy) } := by
  have h1 := h.fields; have h2 := h.dims; have h3 := h.name
  simp only [SameE, bareEnt, List.map_set, h1, h2, h3]

theorem same_set {xs ys : List Value} (h : xs.map bare = ys.map bare) (i : Nat) {v w : Value}
    (hv : Same v w) : (xs.set i v).map bare = (ys.set i w).map bare := by
  unfold Same at hv
  rw [List.map_set, List.map_set, h, hv]

theorem SameE.items {x y : Ent} (h : SameE x y) (f : Nat) :
    (x.items f).map bare = (y.items f).map bare :=
  (same_getD h.fields f).items

/-- The evaluator the prover's formulas describe does not see what states
hold: an entity is its fields and its states there, nothing more. Assumed
of `evalI`; that `eval` itself is so (no expression reads it) is not proved
yet, an open obligation in PLAN.md (step 4). -/
def Blind (evalI : List Value → List Value → Expr → Option Value) : Prop :=
  ∀ ps ps' e b, ps.map bare = ps'.map bare →
    evalI ps [] e = some (.bool b) → evalI ps' [] e = some (.bool b)

end Entia.Verify
