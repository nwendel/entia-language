import Entia.Core.StateCheck
import Entia.Core.StateQuant

/-!
# What is made outside an aggregate (SPEC.md §7.14.7)

An entity that a body puts in an aggregate was made outside it: by its own
constructor, in the caller or in the body, and handed on by functions. No
function changes an entity, so it is still in a state it may start in, and
so is every entity in it. `outside_eval` proves this of every value an
expression makes of such values (`Outside`), `call_outside` of the functions
of a program, and `reads` puts it together for the state checker.
-/

namespace Entia.States
open Entia.Core Entia.Run

/-- The entity is as one of the literals of its name says. -/
def Making.Fresh (M : Making) (n : Name) (fs : List Value) (ds : List DimVal) : Prop :=
  ∃ x ∈ M.starts n, tagsOf ds = x.1 ∧ x.2.length = (M.owned n).length ∧
    ∀ (l k : Nat) (o : Nat × Name), (M.owned n)[l]? = some o → x.2[l]? = some (some k) →
      (fs.getD o.1 .none).items.length = k

/-- Every entity in the value is in states it may start in. -/
inductive Outside (M : Making) : Value → Prop
  | bool (b : Bool) : Outside M (.bool b)
  | int (n : Int) : Outside M (.int n)
  | text (s : String) : Outside M (.text s)
  | dec (s : String) : Outside M (.dec s)
  | none : Outside M .none
  | some {v : Value} : Outside M v → Outside M (.some v)
  | list {vs : List Value} : (∀ w ∈ vs, Outside M w) → Outside M (.list vs)
  | record (n : Name) {vs : List Value} : (∀ w ∈ vs, Outside M w) → Outside M (.record n vs)
  | case (n : Name) (i : Nat) {v : Value} : Outside M v → Outside M (.case n i v)
  | entity {n : Name} {fs : List Value} {ds : List DimVal} : M.Fresh n fs ds →
      (∀ w ∈ fs, Outside M w) → (∀ d ∈ ds, ∀ w ∈ d.2, Outside M w) → Outside M (.entity n fs ds)

theorem Outside.items {M : Making} {v : Value} (h : Outside M v) :
    ∀ w ∈ v.items, Outside M w := by
  cases h <;> simp_all [Value.items]

theorem Outside.fields {M : Making} {v : Value} (h : Outside M v) :
    ∀ w ∈ v.toEnt.fields, Outside M w := by
  cases h <;> simp_all [Value.toEnt]

theorem Outside.dims {M : Making} {v : Value} (h : Outside M v) :
    ∀ d ∈ v.toEnt.dims, ∀ w ∈ d.2, Outside M w := by
  cases h
  case entity h => exact h
  all_goals intro d hd; simp [Value.toEnt] at hd

theorem pickFields_mem {fields : List Value} : ∀ {is : List Nat} {vs : List Value},
    pickFields fields is = some vs → ∀ w ∈ vs, w ∈ fields
  | [], vs, h, w, hw => by simp [pickFields] at h; subst h; cases hw
  | i :: is, vs, h, w, hw => by
    simp only [pickFields] at h
    split at h
    · rename_i v vs' hv hvs
      cases h
      rcases List.mem_cons.mp hw with rfl | hw
      · exact List.mem_of_getElem? hv
      · exact pickFields_mem hvs w hw
    · cases h

theorem replaceFields_mem : ∀ {cs : List (Nat × Value)} {fields : List Value},
    ∀ w ∈ replaceFields fields cs, w ∈ fields ∨ ∃ c ∈ cs, c.2 = w
  | [], _, w, hw => Or.inl hw
  | (i, v) :: cs, fields, w, hw => by
    rcases replaceFields_mem (cs := cs) w hw with h | ⟨c, hc, h⟩
    · rcases List.mem_or_eq_of_mem_set h with h | rfl
      · exact Or.inl h
      · exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc, h⟩

section
variable {call : Nat → List Value → Except Failure Value} {M : Making}

/-- The values with these places are made outside. -/
def Given (M : Making) (ok : Nat → Bool) (vs : List Value) : Prop :=
  ∀ k v, vs[k]? = some v → ok k = true → Outside M v

theorem Given.cons {M : Making} {ok : Nat → Bool} {vs : List Value} {v : Value}
    (hv : Outside M v) (h : Given M ok vs) : Given M (fun p => p == 0 || ok (p - 1)) (v :: vs) := by
  intro k w hw hk
  cases k with
  | zero => simp at hw; subst hw; exact hv
  | succ k => exact h k w (by simpa using hw) (by simpa using hk)

mutual
/-- **What an expression makes of values made outside is made outside.** -/
theorem outside_eval (hcall : ∀ f args v, M.plain f = true → (∀ a ∈ args, Outside M a) →
      call f args = .ok v → Outside M v) :
    ∀ (e : Expr) {okP okL : Nat → Bool} {params lets : List Value} {v : Value},
      Given M okP params → Given M okL lets → outside M okP okL e = true →
      eval call params lets e = .ok v → Outside M v
  | .param p, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h
    split at h
    · rename_i w hw; cases h; exact hP p _ hw (by simpa [outside] using ho)
    · cases h
  | .letVal k, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h
    split at h
    · rename_i w hw; cases h; exact hL k _ hw (by simpa [outside] using ho)
    · cases h
  | .bool b, okP, okL, params, lets, v, hP, hL, ho, h => by simp [eval] at h; subst h; exact .bool _
  | .int b, okP, okL, params, lets, v, hP, hL, ho, h => by simp [eval] at h; subst h; exact .int _
  | .text b, okP, okL, params, lets, v, hP, hL, ho, h => by simp [eval] at h; subst h; exact .text _
  | .dec b, okP, okL, params, lets, v, hP, hL, ho, h => by simp [eval] at h; subst h; exact .dec _
  | .none, okP, okL, params, lets, v, hP, hL, ho, h => by simp [eval] at h; subst h; exact .none
  | .some e, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    cases h; exact .some (outside_eval hcall e hP hL ho hx)
  | .shape e n is, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    have hox := outside_eval hcall e hP hL ho hx
    split at h
    · rename_i own
      split at h
      · rename_i picked hp
        cases h
        cases hox with | record _ hw => exact .record _ fun w hm => hw w (pickFields_mem hp w hm)
      · cases h
    · cases h
  | .field e f, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    have hox := outside_eval hcall e hP hL ho hx
    split at h
    · split at h
      · rename_i w hw
        cases h
        cases hox with | record _ hm => exact hm _ (List.mem_of_getElem? hw)
      · cases h
    · rename_i n fs ds
      cases h
      cases hox with | entity _ hm _ =>
      rw [List.getD_eq_getElem?_getD]
      cases hf : fs[f]? with
      | none => exact .none
      | some w => exact hm _ (List.mem_of_getElem? hf)
    · cases h
  | .neg d e, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h
    · obtain ⟨y, hy, h⟩ := bind_ok h; cases h; exact .int _
    · obtain ⟨y, hy, h⟩ := bind_ok h; cases h; exact .dec _
    · cases h
  | .not e, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h <;> cases h; exact .bool _
  | .length e, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h <;> cases h; exact .int _
  | .trim e, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h <;> cases h; exact .text _
  | .count e, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h <;> cases h; exact .int _
  | .isInt e, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h <;> cases h; exact .bool _
  | .toInt e, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h
    · split at h <;> cases h; exact .int _
    · cases h
  | .isNone e, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h <;> cases h <;> exact .bool _
  | .isCase i e, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h <;> cases h; exact .bool _
  | .entityState e d, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    cases h; exact .int _
  | .held e, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    have hox := outside_eval hcall e hP hL ho hx
    split at h <;> cases h
    cases hox; assumption
  | .inCase i n e, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    cases h; exact .case _ _ (outside_eval hcall e hP hL ho hx)
  | .caseOf i e, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    have hox := outside_eval hcall e hP hL ho hx
    split at h
    · split at h <;> cases h
      cases hox; assumption
    · cases h
  | .stateField e d t i, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    have hox := outside_eval hcall e hP hL ho hx
    split at h
    case isFalse => cases h
    split at h
    case h_2 => cases h
    rename_i w hw
    cases h
    rw [List.getD_eq_getElem?_getD] at hw
    cases hdd : x.toEnt.dims[d]? with
    | none => rw [hdd] at hw; simp at hw
    | some y =>
      rw [hdd] at hw
      exact hox.dims y (List.mem_of_getElem? hdd) _ (List.mem_of_getElem? hw)
  | .entity n fs ds, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h; simp only [outside, Bool.and_eq_true] at ho
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    obtain ⟨ws, hws, h⟩ := bind_ok h
    cases h
    obtain ⟨htags, hd⟩ := outside_dims hcall ds hP hL ho.2 hws
    refine .entity ⟨_, by simpa using ho.1.1, htags, by simp [Making.literal], fun l k o hl hk => ?_⟩
      (outside_all hcall fs hP hL ho.1.2 hvs) hd
    simp only [Making.literal, List.getElem?_map, hl, Option.map_some, Option.some.injEq] at hk
    unfold shownSize at hk
    split at hk
    case h_2 => cases hk
    rename_i es hes
    cases hk
    cases hf : fs[o.1]? with
    | none => rw [List.getD_eq_getElem?_getD, hf] at hes; cases hes
    | some e =>
      rw [List.getD_eq_getElem?_getD, hf, Option.getD_some] at hes
      subst hes
      obtain ⟨w, hw, hwe⟩ := (evalAll_get hvs).2 o.1 _ hf
      simp only [eval] at hwe
      obtain ⟨ws, hws, hwe⟩ := bind_ok hwe
      cases hwe
      rw [List.getD_eq_getElem?_getD, hw]
      exact (evalAll_get hws).1
  | .list es, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    cases h; exact .list (outside_all hcall es hP hL ho hvs)
  | .record n es, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    cases h; exact .record _ (outside_all hcall es hP hL ho hvs)
  | .join es, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    split at h <;> cases h; exact .text _
  | .call f es, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h; simp only [outside, Bool.and_eq_true] at ho
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    exact hcall f vs v ho.1 (outside_all hcall es hP hL ho.2 hvs) h
  | .withFields e fs, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h; simp only [outside, Bool.and_eq_true] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    have hox := outside_eval hcall e hP hL ho.1 hx
    split at h
    · obtain ⟨cs, hcs, h⟩ := bind_ok h
      cases h
      cases hox with | record _ hw =>
      refine .record _ fun w hm => ?_
      rcases replaceFields_mem w hm with hm | ⟨c, hc, rfl⟩
      · exact hw w hm
      · exact outside_fields hcall fs hP hL ho.2 hcs c hc
    · cases h
  | .entityWith .., okP, okL, params, lets, v, hP, hL, ho, h => by simp [outside] at ho
  | .entityMove .., okP, okL, params, lets, v, hP, hL, ho, h => by simp [outside] at ho
  | .listUpdate .., okP, okL, params, lets, v, hP, hL, ho, h => by simp [outside] at ho
  | .arith op d a b, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    split at h
    · obtain ⟨z, hz, h⟩ := bind_ok h; cases h; exact .int _
    · obtain ⟨z, hz, h⟩ := bind_ok h; cases h; exact .dec _
    · cases h
  | .order op d a b, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    split at h
    · cases h; exact .bool _
    · obtain ⟨z, hz, h⟩ := bind_ok h; cases h; exact .bool _
    · cases h
  | .equal a b, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    cases h; exact .bool _
  | .itemAt a b, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h; simp only [outside, Bool.and_eq_true] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    have hox := outside_eval hcall a hP hL ho.1 hx
    split at h
    · split at h
      · split at h
        · rename_i w hw; cases h; exact hox.items _ (List.mem_of_getElem? hw)
        · cases h
      · cases h
    · cases h
  | .append a b, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h; simp only [outside, Bool.and_eq_true] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    cases h
    refine .list fun w hw => ?_
    rcases List.mem_append.mp hw with hw | hw
    · exact (outside_eval hcall a hP hL ho.1 hx).items w hw
    · rw [List.mem_singleton.mp hw]; exact outside_eval hcall b hP hL ho.2 hy
  | .and a b, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h
    · cases h; exact .bool _
    · obtain ⟨y, hy, h⟩ := bind_ok h
      split at h <;> cases h; exact .bool _
    · cases h
  | .or a b, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h
    · cases h; exact .bool _
    · obtain ⟨y, hy, h⟩ := bind_ok h
      split at h <;> cases h; exact .bool _
    · cases h
  | .implies a b, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h
    · cases h; exact .bool _
    · obtain ⟨y, hy, h⟩ := bind_ok h
      split at h <;> cases h; exact .bool _
    · cases h
  | .remainder a b, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    split at h
    · split at h <;> cases h; exact .int _
    · cases h
  | .orElse k a b, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h; simp only [outside, Bool.and_eq_true] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    have hox := outside_eval hcall a hP hL ho.1 hx
    split at h
    · cases h
      split
      · exact hox
      · cases hox; assumption
    · exact outside_eval hcall b hP hL ho.2 h
    · cases h
  | .listFind a f b, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    cases h; exact .int _
  | .listRemoveAt a b, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h; simp only [outside, Bool.and_eq_true] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    split at h <;> cases h
    exact .list fun w hw =>
      (outside_eval hcall a hP hL ho.1 hx).items w (List.mem_of_mem_eraseIdx hw)
  | .listMap a item, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h; simp only [outside, Bool.and_eq_true] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    cases h
    have hox := outside_eval hcall a hP hL ho.1 hx
    refine .list fun w hw => ?_
    obtain ⟨u, hu, hw⟩ := (mapM_ok hvs).2 w hw
    exact outside_eval hcall item (Given.cons (hox.items u hu) hP) hL ho.2 hw
  | .listAll a item, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    obtain ⟨b, rfl, _⟩ := allTrue_ok h
    exact .bool _
  | .choose c a b, okP, okL, params, lets, v, hP, hL, ho, h => by
    simp only [eval] at h; simp only [outside, Bool.and_eq_true] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h
    · exact outside_eval hcall a hP hL ho.1.2 h
    · exact outside_eval hcall b hP hL ho.2 h
    · cases h

theorem outside_all (hcall : ∀ f args v, M.plain f = true → (∀ a ∈ args, Outside M a) →
      call f args = .ok v → Outside M v) :
    ∀ (es : List Expr) {okP okL : Nat → Bool} {params lets : List Value} {vs : List Value},
      Given M okP params → Given M okL lets → outsideAll M okP okL es = true →
      evalAll call params lets es = .ok vs → ∀ w ∈ vs, Outside M w
  | [], okP, okL, params, lets, vs, hP, hL, ho, h => by simp [evalAll] at h; subst h; simp
  | e :: es, okP, okL, params, lets, vs, hP, hL, ho, h => by
    simp only [evalAll] at h; simp only [outsideAll, Bool.and_eq_true] at ho
    obtain ⟨v, hv, h⟩ := bind_ok h
    obtain ⟨ws, hws, h⟩ := bind_ok h
    cases h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact outside_eval hcall e hP hL ho.1 hv
    · exact outside_all hcall es hP hL ho.2 hws w hw

theorem outside_fields (hcall : ∀ f args v, M.plain f = true → (∀ a ∈ args, Outside M a) →
      call f args = .ok v → Outside M v) :
    ∀ (es : List (Nat × Expr)) {okP okL : Nat → Bool} {params lets : List Value}
      {cs : List (Nat × Value)},
      Given M okP params → Given M okL lets → outsideFields M okP okL es = true →
      evalFields call params lets es = .ok cs → ∀ c ∈ cs, Outside M c.2
  | [], okP, okL, params, lets, vs, hP, hL, ho, h => by simp [evalFields] at h; subst h; simp
  | (i, e) :: es, okP, okL, params, lets, vs, hP, hL, ho, h => by
    simp only [evalFields] at h; simp only [outsideFields, Bool.and_eq_true] at ho
    obtain ⟨v, hv, h⟩ := bind_ok h
    obtain ⟨ws, hws, h⟩ := bind_ok h
    cases h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact outside_eval hcall e hP hL ho.1 hv
    · exact outside_fields hcall es hP hL ho.2 hws w hw

theorem outside_dims (hcall : ∀ f args v, M.plain f = true → (∀ a ∈ args, Outside M a) →
      call f args = .ok v → Outside M v) :
    ∀ (ds : List (Nat × List Expr)) {okP okL : Nat → Bool} {params lets : List Value}
      {vs : List (Nat × List Value)},
      Given M okP params → Given M okL lets → outsideDims M okP okL ds = true →
      evalDims call params lets ds = .ok vs →
      tagsOf vs = ds.map (·.1) ∧ ∀ d ∈ vs, ∀ w ∈ d.2, Outside M w
  | [], okP, okL, params, lets, vs, hP, hL, ho, h => by
    simp [evalDims] at h; subst h; simp [tagsOf]
  | (s, es) :: ds, okP, okL, params, lets, vs, hP, hL, ho, h => by
    simp only [evalDims] at h; simp only [outsideDims, Bool.and_eq_true] at ho
    obtain ⟨v, hv, h⟩ := bind_ok h
    obtain ⟨ws, hws, h⟩ := bind_ok h
    cases h
    obtain ⟨h1, h2⟩ := outside_dims hcall ds hP hL ho.2 hws
    refine ⟨by simpa [tagsOf] using h1, fun d hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact outside_all hcall es hP hL ho.1 hv
    · exact h2 d hd
end

/-- Whether a body makes all it holds and gives outside, of parameters made
there. -/
def plainBlock (M : Making) : Block → Bool
  | .ret e => outside M (fun _ => true) (fun _ => true) e
  | .letS _ e rest => outside M (fun _ => true) (fun _ => true) e && plainBlock M rest
  | .check _ _ _ rest => plainBlock M rest
  | .ifS _ thn els rest => plainBlock M thn && plainBlock M els && plainBlock M rest
  | .loop _ _ _ body rest => plainBlock M body && plainBlock M rest
  | _ => true

def FlowOutside (M : Making) : Flow → Prop
  | .returned v => Outside M v
  | .next lets => ∀ w ∈ lets, Outside M w

theorem Given.all {vs : List Value} (h : ∀ w ∈ vs, Outside M w) : Given M (fun _ => true) vs :=
  fun _ v hv _ => h v (List.mem_of_getElem? hv)

theorem outside_setSlot {lets : List Value} {k : Nat} {v : Value} (h : ∀ w ∈ lets, Outside M w)
    (hv : Outside M v) : ∀ w ∈ setSlot lets k v, Outside M w := by
  intro w hw
  unfold setSlot at hw
  split at hw
  · rcases List.mem_or_eq_of_mem_set hw with hw | rfl
    · exact h w hw
    · exact hv
  · simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hw
    rcases hw with (hw | ⟨_, rfl⟩) | rfl
    · exact h w hw
    · exact .none
    · exact hv

theorem outside_iterate {round : List Value → Int → Except Failure Flow}
    (h : ∀ lets i flow, (∀ w ∈ lets, Outside M w) → round lets i = .ok flow → FlowOutside M flow) :
    ∀ (n : Nat) (i : Int) (lets : List Value) (flow : Flow), (∀ w ∈ lets, Outside M w) →
      iterate round n i lets = .ok flow → FlowOutside M flow
  | 0, _, _, _, hl, hr => by simp only [iterate] at hr; cases hr; exact hl
  | n + 1, i, lets, flow, hl, hr => by
    simp only [iterate] at hr
    obtain ⟨fl, hfl, hr⟩ := bind_ok hr
    have := h _ _ _ hl hfl
    cases fl with
    | returned w => cases hr; exact this
    | next => exact outside_iterate h n _ _ _ this hr

theorem outside_block (hcall : ∀ f args v, M.plain f = true → (∀ a ∈ args, Outside M a) →
      call f args = .ok v → Outside M v) {params : List Value} (hP : ∀ w ∈ params, Outside M w) :
    ∀ (b : Block) {lets : List Value} {flow : Flow}, (∀ w ∈ lets, Outside M w) →
      plainBlock M b = true → evalBlock call params lets b = .ok flow → FlowOutside M flow := by
  intro b
  induction b with
  | done => intro lets flow hl _ h; simp only [evalBlock] at h; cases h; exact hl
  | ret e =>
    intro lets flow hl hb h
    simp only [evalBlock] at h
    obtain ⟨w, hw, h⟩ := bind_ok h
    cases h
    exact outside_eval hcall e (Given.all hP) (Given.all hl) hb hw
  | letS k e rest ih =>
    intro lets flow hl hb h
    simp only [plainBlock, Bool.and_eq_true] at hb
    simp only [evalBlock] at h
    obtain ⟨w, hw, h⟩ := bind_ok h
    exact ih (outside_setSlot hl (outside_eval hcall e (Given.all hP) (Given.all hl) hb.1 hw)) hb.2 h
  | check f fields rules rest ih =>
    intro lets flow hl hb h
    exact ih hl hb (check_ok h).2
  | ifS c thn els rest iht ihe ihr =>
    intro lets flow hl hb h
    simp only [plainBlock, Bool.and_eq_true] at hb
    simp only [evalBlock] at h
    obtain ⟨w, _, h⟩ := bind_ok h
    split at h
    · obtain ⟨fl, hfl, h⟩ := bind_ok h
      have := iht hl hb.1.1 hfl
      cases fl with
      | returned u => cases h; exact this
      | next => exact ihr this hb.2 h
    · obtain ⟨fl, hfl, h⟩ := bind_ok h
      have := ihe hl hb.1.2 hfl
      cases fl with
      | returned u => cases h; exact this
      | next => exact ihr this hb.2 h
    · cases h
  | loop k a b body rest ihb ihr =>
    intro lets flow hl hb h
    simp only [plainBlock, Bool.and_eq_true] at hb
    simp only [evalBlock] at h
    obtain ⟨x, _, h⟩ := bind_ok h
    obtain ⟨y, _, h⟩ := bind_ok h
    split at h
    · obtain ⟨fl, hfl, h⟩ := bind_ok h
      have := outside_iterate (fun lets i flow hl h =>
        ihb (outside_setSlot hl (.int i)) hb.1 h) _ _ _ _ hl hfl
      cases fl with
      | returned u => cases h; exact this
      | next => exact ihr this hb.2 h
    · cases h
  | write | ask | deferWrite | stop | repeatS | command | agg =>
    intro lets flow _ _ h; simp [evalBlock] at h

end

/-! ## The functions of a program -/

/-- Whether every function `M` calls plain is, by what it calls plain. -/
def Making.closed (M : Making) (fns : List RFunction) : Bool :=
  fns.zipIdx.all fun x => !M.plain x.2 || plainBlock M x.1.body

/-- The functions that change no entity: all but those that do themselves,
and those that call one that does, found in as many rounds as there are
functions. -/
def Making.settle (M : Making) (fns : List RFunction) : Nat → Making
  | 0 => M
  | n + 1 =>
    let ps := fns.map fun f => plainBlock M f.body
    { M with plain := fun i => ps.getD i false }.settle fns n

/-- **A function that changes no entity gives what is made outside.** -/
theorem call_outside {M : Making} {fns : List RFunction} (hM : M.closed fns = true) :
    ∀ (depth f : Nat) (args : List Value) (v : Value), M.plain f = true →
      (∀ a ∈ args, Outside M a) → callFn fns depth f args = .ok v → Outside M v
  | 0, _, _, _, _, _, h => by simp [callFn] at h
  | depth + 1, f, args, v, hf, ha, h => by
    simp only [callFn] at h
    split at h
    · rename_i g hg
      have := List.all_eq_true.mp hM (g, f) (by
        rw [List.mem_iff_getElem?]; exact ⟨f, by simp [List.getElem?_zipIdx, hg]⟩)
      simp only [hf, Bool.not_true, Bool.false_or] at this
      simp only [Run.runBody] at h
      obtain ⟨flow, hflow, h⟩ := bind_ok h
      have := outside_block (call_outside hM depth) ha g.body (by simp) this hflow
      cases flow with
      | returned w => cases h; exact this
      | next => cases h
    · cases h

/-! ## What the state checker takes of a program -/

open Entia.Types

/-- The owned lists of an entity are lists of entities. -/
def Making.fits (M : Making) (env : Env) (n : Name) : Bool :=
  match env.entities n with
  | some ts => (M.owned n).all fun o => ts[o.1]? = some (.list (.entityRef o.2))
  | none => false

/-- What the proof says of an aggregate's or an entity's checker in a program,
for a body whose parameters have the types `ps`. -/
def Making.shapeIn (M : Making) (env : Env) (fns : List RFunction) (n : Nat) (name : Name)
    (ps : List Ty) : Shape :=
  { M.shape name (quantOf fns n) with
    infer := fun slots e => infer env (fun k => (slots k).isSome) ⟨ps, slots⟩ e none
    made := fun t v => HasTy env v t ∧ Outside M v
    params := fun args => HasTys env args ps }

theorem Making.mem_tags {M : Making} {n : Name} {x : List Nat × List (Option Nat)}
    (h : x ∈ M.starts n) : x.1 ∈ M.tags n := by
  unfold Making.tags; rw [mem_distinct]; exact List.mem_map_of_mem h

theorem Making.fresh_tags {M : Making} {env : Env} {n : Name} {v : Value}
    (h : HasTy env v (.entityRef n)) (ho : Outside M v) : ∃ t ∈ M.tags n, InStates t v := by
  cases h with
  | entity _ _ _ =>
    cases ho with
    | entity hf _ _ =>
      obtain ⟨x, hx, ht, _⟩ := hf
      exact ⟨x.1, Making.mem_tags hx, _, _, _, rfl, ht⟩

theorem HasTyAll.mem {env : Env} {t : Ty} : ∀ {vs : List Value}, HasTyAll env vs t →
    ∀ w ∈ vs, HasTy env w t
  | _, h, w, hw => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hw
    exact h.get hi

/-- **An entity made outside is one of those `Making.born` lists.** -/
theorem Making.born_sound {M : Making} {env : Env} {n : Name} {v : Value} {S : Shape}
    (hfit : M.fits env n = true) (hS : S.lists = (M.owned n).map (·.1))
    (h : HasTy env v (.entityRef n)) (ho : Outside M v) : ∃ x ∈ M.born n, Born S x v := by
  cases h with | @entity _ fs ds ts hts hfs hds =>
  cases ho with | entity hf hin _ =>
  obtain ⟨x, hx, htags, hlen, hsize⟩ := hf
  unfold Making.fits at hfit
  rw [hts] at hfit
  -- A field that is an owned list.
  have hlist : ∀ o ∈ M.owned n, ∃ items, fs[o.1]? = some (.list items) ∧
      ∀ w ∈ items, ∃ t ∈ M.tags o.2, InStates t w := by
    intro o hmem
    have ht := of_decide_eq_true (List.all_eq_true.mp hfit o hmem)
    obtain ⟨w, hw, hwt⟩ := hfs.get ht
    cases hwt with
    | list hall =>
      refine ⟨_, hw, fun u hu => ?_⟩
      have hwo := hin _ (List.mem_of_getElem? hw)
      exact Making.fresh_tags (HasTyAll.mem hall u hu) (hwo.items u hu)
  let items := fun l => (fs.getD (((M.owned n).getD l (0, "")).1) .none).items
  obtain ⟨bags, hbags, hblen, hbag⟩ := choices_mem
    (P := fun l b => Bag.Holds b .rest (restMarked (items l)))
    (xs := ((M.owned n).zip x.2).map fun o => startBags (M.tags o.1.2) o.2) fun l ys hl => by
      rw [List.getElem?_map] at hl
      obtain ⟨⟨o, size⟩, hz, rfl⟩ := Option.map_eq_some_iff.mp hl
      rw [List.getElem?_zip_eq_some] at hz
      obtain ⟨is, his, hall⟩ := hlist o (List.mem_of_getElem? hz.1)
      have hitems : items l = (fs.getD o.1 .none).items := by
        simp [items, List.getD_eq_getElem?_getD, hz.1]
      dsimp only
      rw [hitems]
      refine startBags_mem (distinct_nodup _) ?_ fun k hk => ?_
      · rw [List.getD_eq_getElem?_getD, his]; exact hall
      · exact hsize l k o hz.1 (by rw [hz.2]; exact congrArg some hk)
  refine ⟨(x.1, bags), List.mem_flatMap.mpr ⟨x, hx, List.mem_map_of_mem hbags⟩, ?_⟩
  constructor
  · exact ⟨_, fs, ds, rfl, htags⟩
  · rw [hS, hblen]; simp [hlen]
  · intro f hf
    rw [hS] at hf
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hf
    obtain ⟨_, h, _⟩ := hlist o ho
    exact (List.getElem?_eq_some_iff.mp h).1
  · intro f hf w hw
    rw [hS] at hf
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hf
    obtain ⟨is, h, hall⟩ := hlist o ho
    simp only [Value.toEnt, List.getD_eq_getElem?_getD, h] at hw
    obtain ⟨t, _, ht⟩ := hall w hw
    exact ⟨t, ht⟩
  · intro l f b hl hb
    rw [hS, List.getElem?_map] at hl
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hl
    have := hbag l b hb
    simpa [items, List.getD_eq_getElem?_getD, ho, Value.toEnt] using this

theorem AVal.made_holds {M : Making} {env : Env} {R : Real} {a : AVal} {v : Value} {t : Ty}
    (hR : R.made = fun t v => HasTy env v t ∧ Outside M v) (h : a.Holds R v) (ht : a.type = some t) :
    HasTy env v t ∧ Outside M v := by
  cases a <;> simp only [AVal.type, Option.some.injEq, reduceCtorEq] at ht <;> subst ht <;>
    simp only [AVal.Holds, hR] at h
  all_goals first
    | exact h
    | exact h.2
    | exact h.1
    | (subst h; exact ⟨.bool _, .bool _⟩)
    | (subst h; exact ⟨.int _, .int _⟩)

/-- **What the state checker takes of a program is so**: its functions are
well typed, those called plain change no entity, and the owned lists of the
followed one hold entities. -/
theorem shapeIn_reads {M : Making} {env : Env} {fns : List RFunction} {n depth : Nat} {name : Name}
    {ps : List Ty} (hprog : ProgramTy env fns) (hM : M.closed fns = true)
    (hfit : M.fits env name = true) :
    Reads (M.shapeIn env fns n name ps) (callFn fns depth) where
  ok := quantOf_sound fns n depth
  int k := ⟨.int k, .int k⟩
  eval := by
    intro R as ls params lets e t v hR hparams hps hls hshort hmakes hinfer hev
    refine ⟨?_, ?_⟩
    · have hty := infer_sound e none t hinfer
      have := eval_sound (Γ := ⟨ps, fun k => (ls.getD k .any).type⟩) (call_sound hprog depth) hparams (lets := lets) (fun k t' hk ht' => ?_) hty
      · rw [hev] at this; exact this
      · simp only at ht'
        have hlt : k < lets.length := by
          refine Nat.lt_of_lt_of_le (Nat.lt_of_not_le fun hge => ?_) hshort
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge] at ht'
          cases ht'
        refine ⟨lets[k], List.getElem?_eq_getElem hlt, ?_⟩
        exact (AVal.made_holds hR (hls k _ (List.getElem?_eq_getElem hlt)) ht').1
    · refine outside_eval (call_outside hM depth) e ?_ ?_ hmakes hev
      · intro k w hw hk
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hk
        exact (AVal.made_holds hR (hps k w hw) ht).2
      · intro k w hw hk
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hk
        exact (AVal.made_holds hR (hls k w hw) ht).2
  starts := by
    intro l m tags v hl hv
    simp only [Making.shapeIn, Making.shape, List.getElem?_map] at hl
    obtain ⟨o, _, ho⟩ := Option.map_eq_some_iff.mp hl
    cases ho
    exact Making.fresh_tags hv.1 hv.2
  born := fun hv => Making.born_sound hfit rfl hv.1 hv.2

end Entia.States
