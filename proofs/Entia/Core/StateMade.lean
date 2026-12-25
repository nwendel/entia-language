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
open Entia.Core Entia.Run Entia.Types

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

/-- What `Making.dataNames` says is so: a value of them has only fields, and
a choice only cases, without an entity. -/
def Making.dataOk (M : Making) (env : Env) : Bool :=
  M.dataNames.all fun n => ((env.fields n).getD []).all M.data && ((env.cases n).getD []).all M.data

mutual
/-- **A value of a type without entities has none**, so it is made
outside. -/
theorem data_outside {M : Making} {env : Env} (hd : M.dataOk env = true) :
    ∀ {v : Value} {t : Ty}, HasTy env v t → M.data t = true → Outside M v
  | _, _, .bool _, _ => .bool _
  | _, _, .int _, _ => .int _
  | _, _, .text _, _ => .text _
  | _, _, .date _, _ => .text _
  | _, _, .instant _, _ => .text _
  | _, _, .dec _, _ => .dec _
  | _, _, .none _, _ => .none
  | _, _, .some h, ht => .some (data_outside hd h (by simpa [Making.data, dataTy] using ht))
  | _, _, .list h, ht => .list (data_all hd h (by simpa [Making.data, dataTy] using ht))
  | _, _, .record hf h, ht => .record _ (data_each hd h (by
      have := List.all_eq_true.mp hd _ (by simpa [Making.data, dataTy] using ht)
      simp only [hf, Option.getD_some, Bool.and_eq_true] at this
      exact this.1))
  | _, _, .case hc hi h, ht => .case _ _ (data_outside hd h (by
      have := List.all_eq_true.mp hd _ (by simpa [Making.data, dataTy] using ht)
      simp only [hc, Option.getD_some, Bool.and_eq_true] at this
      exact List.all_eq_true.mp this.2 _ (List.mem_of_getElem? hi)))
  | _, _, .entity _ _ _, ht => by simp [Making.data, dataTy] at ht

theorem data_all {M : Making} {env : Env} (hd : M.dataOk env = true) :
    ∀ {vs : List Value} {t : Ty}, HasTyAll env vs t → M.data t = true → ∀ w ∈ vs, Outside M w
  | _, _, .nil _, _, _, hw => by cases hw
  | _, _, .cons h hs, ht, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact data_outside hd h ht
    · exact data_all hd hs ht w hw

theorem data_each {M : Making} {env : Env} (hd : M.dataOk env = true) :
    ∀ {vs : List Value} {ts : List Ty}, HasTys env vs ts → ts.all M.data = true →
      ∀ w ∈ vs, Outside M w
  | _, _, .nil, _, _, hw => by cases hw
  | _, _, .cons h hs, ht, w, hw => by
    simp only [List.all_cons, Bool.and_eq_true] at ht
    rcases List.mem_cons.mp hw with rfl | hw
    · exact data_outside hd h ht.1
    · exact data_each hd hs ht.2 w hw
end

section
variable {call : Nat → List Value → Except Failure Value} {M : Making} {env : Env}

/-- The values with these places are made outside. -/
def Given (M : Making) (ok : Nat → Bool) (vs : List Value) : Prop :=
  ∀ k v, vs[k]? = some v → ok k = true → Outside M v

theorem Given.cons {M : Making} {ok : Nat → Bool} {b : Bool} {vs : List Value} {v : Value}
    (hv : b = true → Outside M v) (h : Given M ok vs) :
    Given M (fun p => if p = 0 then b else ok (p - 1)) (v :: vs) := by
  intro k w hw hk
  cases k with
  | zero => simp at hw; subst hw; exact hv (by simpa using hk)
  | succ k => exact h k w (by simpa using hw) (by simpa using hk)

/-- What the functions `call` runs give is made outside when the arguments
they give something of are. -/
def Hands (env : Env) (M : Making) (call : Nat → List Value → Except Failure Value) : Prop :=
  ∀ f args ps r v, (M.gives f).plain = true → env.sigs[f]? = some (ps, r) → HasTys env args ps →
    Given M (fun k => (M.gives f).keeps.contains k) args → call f args = .ok v → Outside M v

/-- The types `T` finds are those of the values here, and a call that has
one gets arguments of its parameters' types. -/
structure Typed (env : Env) (call : Nat → List Value → Except Failure Value) (T : Expr → Option Ty)
    (params lets : List Value) : Prop where
  value : ∀ e t v, T e = some t → eval call params lets e = .ok v → HasTy env v t
  args : ∀ f es t vs, T (.call f es) = some t → evalAll call params lets es = .ok vs →
    ∃ ps r, env.sigs[f]? = some (ps, r) ∧ HasTys env vs ps

theorem Typed.none {params lets : List Value} : Typed env call (fun _ => none) params lets :=
  ⟨fun _ _ _ h => by simp at h, fun _ _ _ _ h => by simp at h⟩

/-- What the type checker finds is so (`infer_sound`). -/
theorem Typed.infer (hc : CallOk env call) {Γ : Ctx} {d : Nat → Bool} {exp : Option Ty}
    {params lets : List Value} (hp : HasTys env params Γ.params)
    (hl : LetsOk env Γ (fun k => d k = true) lets) :
    Typed env call (fun e => infer env d Γ e exp) params lets where
  value e t v h he := by
    have := eval_sound hc hp hl (infer_sound e exp t h)
    rw [he] at this; exact this
  args f es t vs h he := by
    cases infer_sound _ exp t h with
    | call hs hes =>
      have := evalTys_sound hc hp hl hes
      rw [he] at this
      exact ⟨_, _, hs, this⟩

theorem Typed.data (hd : M.dataOk env = true) {T : Expr → Option Ty} {params lets : List Value}
    (hT : Typed env call T params lets) {e : Expr} {v : Value} (h : (T e).any M.data = true)
    (he : eval call params lets e = .ok v) : Outside M v := by
  cases ht : T e with
  | none => rw [ht] at h; simp at h
  | some t => rw [ht] at h; exact data_outside hd (hT.value e t v ht he) h

mutual
/-- **What an expression makes of values made outside is made outside.** -/
theorem outside_eval (hd : M.dataOk env = true) (hcall : Hands env M call) :
    ∀ (e : Expr) {okP okL : Nat → Bool} {T : Expr → Option Ty} {params lets : List Value} {v : Value},
      Given M okP params → Given M okL lets →
      Typed env call T params lets → outside M T okP okL e = true →
      eval call params lets e = .ok v → Outside M v
  | .param p, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [outside, Bool.or_eq_true] at ho
    rcases ho with ho | ho
    case inr => exact hT.data hd ho h
    simp only [eval] at h
    split at h
    · rename_i w hw; cases h; exact hP p _ hw ho
    · cases h
  | .letVal k, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [outside, Bool.or_eq_true] at ho
    rcases ho with ho | ho
    case inr => exact hT.data hd ho h
    simp only [eval] at h
    split at h
    · rename_i w hw; cases h; exact hL k _ hw ho
    · cases h
  | .bool b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by simp [eval] at h; subst h; exact .bool _
  | .int b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by simp [eval] at h; subst h; exact .int _
  | .text b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by simp [eval] at h; subst h; exact .text _
  | .dec b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by simp [eval] at h; subst h; exact .dec _
  | .none, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by simp [eval] at h; subst h; exact .none
  | .some e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    cases h; exact .some (outside_eval hd hcall e hP hL hT ho hx)
  | .shape e n is, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    have hox := outside_eval hd hcall e hP hL hT ho hx
    split at h
    · rename_i own
      split at h
      · rename_i picked hp
        cases h
        cases hox with | record _ hw => exact .record _ fun w hm => hw w (pickFields_mem hp w hm)
      · cases h
    · cases h
  | .field e f, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [outside, Bool.or_eq_true] at ho
    rcases ho with ho | ho
    case inr => exact hT.data hd ho h
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    have hox := outside_eval hd hcall e hP hL hT ho hx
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
  | .neg d e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h
    · obtain ⟨y, hy, h⟩ := bind_ok h; cases h; exact .int _
    · obtain ⟨y, hy, h⟩ := bind_ok h; cases h; exact .dec _
    · cases h
  | .not e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h <;> cases h; exact .bool _
  | .length e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h <;> cases h; exact .int _
  | .trim e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h <;> cases h; exact .text _
  | .count e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h <;> cases h; exact .int _
  | .isInt e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h <;> cases h; exact .bool _
  | .toInt e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h
    · split at h <;> cases h; exact .int _
    · cases h
  | .isNone e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h <;> cases h <;> exact .bool _
  | .distinct r e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    cases h; exact .bool _
  | .isCase i e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h <;> cases h; exact .bool _
  | .entityState e d, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    cases h; exact .int _
  | .held e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    have hox := outside_eval hd hcall e hP hL hT ho hx
    split at h <;> cases h
    cases hox; assumption
  | .inCase _ i n e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    cases h; exact .case _ _ (outside_eval hd hcall e hP hL hT ho hx)
  | .caseOf i e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    have hox := outside_eval hd hcall e hP hL hT ho hx
    split at h
    · split at h <;> cases h
      cases hox; assumption
    · cases h
  | .stateField e d t i, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [outside, Bool.or_eq_true] at ho
    rcases ho with ho | ho
    case inr => exact hT.data hd ho h
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    have hox := outside_eval hd hcall e hP hL hT ho hx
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
  | .entity n fs ds, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside, Bool.and_eq_true] at ho
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    obtain ⟨ws, hws, h⟩ := bind_ok h
    cases h
    obtain ⟨htags, hds⟩ := outside_dims hd hcall ds hP hL hT ho.2 hws
    refine .entity ⟨_, by simpa using ho.1.1, htags, by simp [Making.literal], fun l k o hl hk => ?_⟩
      (outside_all hd hcall fs hP hL hT ho.1.2 hvs) hds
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
  | .list es, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    cases h; exact .list (outside_all hd hcall es hP hL hT ho hvs)
  | .record n es, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    cases h; exact .record _ (outside_all hd hcall es hP hL hT ho hvs)
  | .join es, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    split at h <;> cases h; exact .text _
  | .call f es, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [outside, Bool.or_eq_true] at ho
    rcases ho with ho | ho
    case inr => exact hT.data hd ho h
    simp only [eval] at h
    simp only [Bool.and_eq_true] at ho
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ho.1.2
    obtain ⟨ps, r, hs, hargs⟩ := hT.args f es t vs ht hvs
    exact hcall f vs ps r v ho.1.1 hs hargs (outside_kept hd hcall es hP hL hT ho.2 hvs) h
  | .withFields e fs, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside, Bool.and_eq_true] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    have hox := outside_eval hd hcall e hP hL hT ho.1 hx
    split at h
    · obtain ⟨cs, hcs, h⟩ := bind_ok h
      cases h
      cases hox with | record _ hw =>
      refine .record _ fun w hm => ?_
      rcases replaceFields_mem w hm with hm | ⟨c, hc, rfl⟩
      · exact hw w hm
      · exact outside_fields hd hcall fs hP hL hT ho.2 hcs c hc
    · cases h
  | .entityWith .., okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by simp [outside] at ho
  | .entityMove .., okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by simp [outside] at ho
  | .listUpdate .., okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by simp [outside] at ho
  | .arith op d a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    split at h
    · obtain ⟨z, hz, h⟩ := bind_ok h; cases h; exact .int _
    · obtain ⟨z, hz, h⟩ := bind_ok h; cases h; exact .dec _
    · cases h
  | .order op d a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    split at h
    · cases h; exact .bool _
    · obtain ⟨z, hz, h⟩ := bind_ok h; cases h; exact .bool _
    · cases h
  | .textBefore i a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    split at h
    · cases h; exact .bool _
    · cases h
  | .equal a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    cases h; exact .bool _
  | .itemAt a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [outside, Bool.or_eq_true] at ho
    rcases ho with ho | ho
    case inr => exact hT.data hd ho h
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    have hox := outside_eval hd hcall a hP hL hT ho hx
    split at h
    · split at h
      · split at h
        · rename_i w hw; cases h; exact hox.items _ (List.mem_of_getElem? hw)
        · cases h
      · cases h
    · cases h
  | .append a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside, Bool.and_eq_true] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    cases h
    refine .list fun w hw => ?_
    rcases List.mem_append.mp hw with hw | hw
    · exact (outside_eval hd hcall a hP hL hT ho.1 hx).items w hw
    · rw [List.mem_singleton.mp hw]; exact outside_eval hd hcall b hP hL hT ho.2 hy
  | .and a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h
    · cases h; exact .bool _
    · obtain ⟨y, hy, h⟩ := bind_ok h
      split at h <;> cases h; exact .bool _
    · cases h
  | .or a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h
    · cases h; exact .bool _
    · obtain ⟨y, hy, h⟩ := bind_ok h
      split at h <;> cases h; exact .bool _
    · cases h
  | .implies a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h
    · cases h; exact .bool _
    · obtain ⟨y, hy, h⟩ := bind_ok h
      split at h <;> cases h; exact .bool _
    · cases h
  | .remainder a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    split at h
    · split at h <;> cases h; exact .int _
    · cases h
  | .orElse k a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside, Bool.and_eq_true] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    have hox := outside_eval hd hcall a hP hL hT ho.1 hx
    split at h
    · cases h
      split
      · exact hox
      · cases hox; assumption
    · exact outside_eval hd hcall b hP hL hT ho.2 h
    · cases h
  | .listFind a f b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    cases h; exact .int _
  | .listRemoveAt a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    split at h <;> cases h
    exact .list fun w hw =>
      (outside_eval hd hcall a hP hL hT ho hx).items w (List.mem_of_mem_eraseIdx hw)
  | .listMap a item, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    cases h
    refine .list fun w hw => ?_
    obtain ⟨u, hu, hw⟩ := (mapM_ok hvs).2 w hw
    exact outside_eval hd hcall item (Given.cons
      (fun ha => (outside_eval hd hcall a hP hL hT ha hx).items u hu) hP) hL Typed.none ho hw
  | .listAll a item, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    obtain ⟨b, rfl, _⟩ := allTrue_ok h
    exact .bool _
  | .choose c a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside, Bool.and_eq_true] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h
    · exact outside_eval hd hcall a hP hL hT ho.1 h
    · exact outside_eval hd hcall b hP hL hT ho.2 h
    · cases h

theorem outside_all (hd : M.dataOk env = true) (hcall : Hands env M call) :
    ∀ (es : List Expr) {okP okL : Nat → Bool} {T : Expr → Option Ty} {params lets : List Value} {vs : List Value},
      Given M okP params → Given M okL lets →
      Typed env call T params lets → outsideAll M T okP okL es = true →
      evalAll call params lets es = .ok vs → ∀ w ∈ vs, Outside M w
  | [], okP, okL, T, params, lets, vs, hP, hL, hT, ho, h => by simp [evalAll] at h; subst h; simp
  | e :: es, okP, okL, T, params, lets, vs, hP, hL, hT, ho, h => by
    simp only [evalAll] at h; simp only [outsideAll, Bool.and_eq_true] at ho
    obtain ⟨v, hv, h⟩ := bind_ok h
    obtain ⟨ws, hws, h⟩ := bind_ok h
    cases h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact outside_eval hd hcall e hP hL hT ho.1 hv
    · exact outside_all hd hcall es hP hL hT ho.2 hws w hw

theorem outside_kept (hd : M.dataOk env = true) (hcall : Hands env M call) :
    ∀ (es : List Expr) {okP okL keeps : Nat → Bool} {T : Expr → Option Ty} {params lets : List Value} {vs : List Value},
      Given M okP params → Given M okL lets →
      Typed env call T params lets → outsideKept M T okP okL keeps es = true →
      evalAll call params lets es = .ok vs → Given M keeps vs
  | [], okP, okL, keeps, T, params, lets, vs, hP, hL, hT, ho, h => by
    simp [evalAll] at h; subst h; intro k w hw; simp at hw
  | e :: es, okP, okL, keeps, T, params, lets, vs, hP, hL, hT, ho, h => by
    simp only [evalAll] at h; simp only [outsideKept, Bool.and_eq_true] at ho
    obtain ⟨v, hv, h⟩ := bind_ok h
    obtain ⟨ws, hws, h⟩ := bind_ok h
    cases h
    intro k w hw hk
    cases k with
    | zero =>
      simp at hw; subst hw
      exact outside_eval hd hcall e hP hL hT (by simpa [hk] using ho.1) hv
    | succ k => exact outside_kept hd hcall es hP hL hT ho.2 hws k w (by simpa using hw) hk

theorem outside_fields (hd : M.dataOk env = true) (hcall : Hands env M call) :
    ∀ (es : List (Nat × Expr)) {okP okL : Nat → Bool} {T : Expr → Option Ty} {params lets : List Value}
      {cs : List (Nat × Value)},
      Given M okP params → Given M okL lets →
      Typed env call T params lets → outsideFields M T okP okL es = true →
      evalFields call params lets es = .ok cs → ∀ c ∈ cs, Outside M c.2
  | [], okP, okL, T, params, lets, vs, hP, hL, hT, ho, h => by simp [evalFields] at h; subst h; simp
  | (i, e) :: es, okP, okL, T, params, lets, vs, hP, hL, hT, ho, h => by
    simp only [evalFields] at h; simp only [outsideFields, Bool.and_eq_true] at ho
    obtain ⟨v, hv, h⟩ := bind_ok h
    obtain ⟨ws, hws, h⟩ := bind_ok h
    cases h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact outside_eval hd hcall e hP hL hT ho.1 hv
    · exact outside_fields hd hcall es hP hL hT ho.2 hws w hw

theorem outside_dims (hd : M.dataOk env = true) (hcall : Hands env M call) :
    ∀ (ds : List (Nat × List Expr)) {okP okL : Nat → Bool} {T : Expr → Option Ty} {params lets : List Value}
      {vs : List (Nat × List Value)},
      Given M okP params → Given M okL lets →
      Typed env call T params lets → outsideDims M T okP okL ds = true →
      evalDims call params lets ds = .ok vs →
      tagsOf vs = ds.map (·.1) ∧ ∀ d ∈ vs, ∀ w ∈ d.2, Outside M w
  | [], okP, okL, T, params, lets, vs, hP, hL, hT, ho, h => by
    simp [evalDims] at h; subst h; simp [tagsOf]
  | (s, es) :: ds, okP, okL, T, params, lets, vs, hP, hL, hT, ho, h => by
    simp only [evalDims] at h; simp only [outsideDims, Bool.and_eq_true] at ho
    obtain ⟨v, hv, h⟩ := bind_ok h
    obtain ⟨ws, hws, h⟩ := bind_ok h
    cases h
    obtain ⟨h1, h2⟩ := outside_dims hd hcall ds hP hL hT ho.2 hws
    refine ⟨by simpa [tagsOf] using h1, fun d hmem => ?_⟩
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact outside_all hd hcall es hP hL hT ho.1 hv
    · exact h2 d hmem
end

/-- Whether a body gives a value made outside, and keeps only such values
in the slots `okL`, of the parameters `okP` made there. `Γ` has the types of
its parameters and slots, and `d` the slots that hold something. -/
def plainBlock (env : Env) (Γ : Ctx) (M : Making) (okP okL : Nat → Bool) :
    (Nat → Bool) → Block → Bool
  | d, .ret e => outside M (fun e => infer env d Γ e none) okP okL e
  | d, .letS k e rest => (!okL k || outside M (fun e => infer env d Γ e none) okP okL e) &&
    plainBlock env Γ M okP okL (extB d k) rest
  | d, .check _ rest => plainBlock env Γ M okP okL d rest
  | d, .ifS _ thn els rest => plainBlock env Γ M okP okL d thn &&
    plainBlock env Γ M okP okL d els && plainBlock env Γ M okP okL d rest
  | d, .loop k _ _ body rest =>
    plainBlock env Γ M okP okL (extB d k) body && plainBlock env Γ M okP okL d rest
  | _, _ => true

def FlowOutside (M : Making) (okL : Nat → Bool) : Flow → Prop
  | .returned v => Outside M v
  | .next lets => Given M okL lets

theorem Given.all {ok : Nat → Bool} {vs : List Value} (h : ∀ w ∈ vs, Outside M w) :
    Given M ok vs :=
  fun _ v hv _ => h v (List.mem_of_getElem? hv)

theorem outside_setSlot {okL : Nat → Bool} {lets : List Value} {k : Nat} {v : Value}
    (h : Given M okL lets) (hv : okL k = true → Outside M v) : Given M okL (setSlot lets k v) := by
  intro j w hw hj
  unfold setSlot at hw
  split at hw
  · rw [List.getElem?_set] at hw
    split at hw
    · rename_i hk
      subst hk
      cases hw; exact hv hj
    · exact h j w hw hj
  · rename_i hk
    rw [List.append_assoc] at hw
    rcases Nat.lt_or_ge j lets.length with hl | hl
    · rw [List.getElem?_append_left hl] at hw; exact h j w hw hj
    · rw [List.getElem?_append_right hl] at hw
      rcases Nat.lt_or_ge (j - lets.length) (k - lets.length) with hr | hr
      · rw [List.getElem?_append_left (by simpa using hr)] at hw
        have := List.mem_of_getElem? hw
        rw [List.mem_replicate] at this
        rw [this.2]; exact .none
      · rw [List.getElem?_append_right (by simpa using hr)] at hw
        have h0 : j - lets.length - (k - lets.length) = 0 := by
          have := (List.getElem?_eq_some_iff.mp hw).1
          simp at this; simpa using this
        simp [h0] at hw
        have hjk : j = k := by omega
        subst hjk; subst hw; exact hv hj

theorem outside_iterate {I : List Value → Prop} {round : List Value → Int → Except Failure Flow}
    (h : ∀ lets i flow, I lets → round lets i = .ok flow →
      match flow with | .returned v => Outside M v | .next lets => I lets) :
    ∀ (n : Nat) (i : Int) (lets : List Value) (flow : Flow), I lets →
      iterate round n i lets = .ok flow →
      match flow with | .returned v => Outside M v | .next lets => I lets
  | 0, _, _, _, hl, hr => by simp only [iterate] at hr; cases hr; exact hl
  | n + 1, i, lets, flow, hl, hr => by
    simp only [iterate] at hr
    obtain ⟨fl, hfl, hr⟩ := bind_ok hr
    have := h _ _ _ hl hfl
    cases fl with
    | returned w => cases hr; exact this
    | next => exact outside_iterate h n _ _ _ this hr

/-- Where a well-typed block goes on, its slots still have their types. -/
theorem block_next (hc : CallOk env call) {Γ : Ctx} {R : Ty} {d : Nat → Bool} {params : List Value}
    (hp : HasTys env params Γ.params) {b : Block} {lets after : List Value}
    (hb : checkBlock env Γ R d b = true) (hl : LetsOk env Γ (fun k => d k = true) lets)
    (h : evalBlock call params lets b = .ok (.next after)) :
    LetsOk env Γ (fun k => d k = true) after := by
  have := block_sound hc hp (checkBlock_sound hb) hl
  rw [h] at this; exact this.1

theorem outside_block (hd : M.dataOk env = true) (hc : CallOk env call) (hcall : Hands env M call)
    {Γ : Ctx} {R : Ty} {okP okL : Nat → Bool} {params : List Value}
    (hp : HasTys env params Γ.params) (hP : Given M okP params) :
    ∀ (b : Block) {d : Nat → Bool} {lets : List Value} {flow : Flow}, Given M okL lets →
      LetsOk env Γ (fun k => d k = true) lets → checkBlock env Γ R d b = true →
      plainBlock env Γ M okP okL d b = true → evalBlock call params lets b = .ok flow →
      FlowOutside M okL flow := by
  intro b
  induction b with
  | done => intro d lets flow hl _ _ _ h; simp only [evalBlock] at h; cases h; exact hl
  | ret e =>
    intro d lets flow hl ht _ hb h
    simp only [evalBlock] at h
    obtain ⟨w, hw, h⟩ := bind_ok h
    cases h
    exact outside_eval hd hcall e hP hl (.infer hc hp ht) hb hw
  | letS k e rest ih =>
    intro d lets flow hl ht hk hb h
    simp only [plainBlock, Bool.and_eq_true] at hb
    simp only [checkBlock] at hk
    split at hk
    case h_2 => cases hk
    rename_i t hkt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    simp only [evalBlock] at h
    obtain ⟨w, hw, h⟩ := bind_ok h
    have hwt : HasTy env w t := by
      have := eval_sound hc hp ht (infer_sound e _ _ hk.1)
      rw [hw] at this; exact this
    refine ih (outside_setSlot hl fun hk =>
      outside_eval hd hcall e hP hl (.infer hc hp ht) (by simpa [hk] using hb.1) hw) ?_ hk.2 hb.2 h
    rw [ext_extB]; exact ht.set hkt hwt
  | check cond rest ih =>
    intro d lets flow hl ht hk hb h
    simp only [checkBlock, Bool.and_eq_true] at hk
    exact ih hl ht hk.2 hb (check_ok h).2
  | ifS c thn els rest iht ihe ihr =>
    intro d lets flow hl ht hk hb h
    simp only [plainBlock, Bool.and_eq_true] at hb
    simp only [checkBlock, Bool.and_eq_true] at hk
    simp only [evalBlock] at h
    obtain ⟨w, _, h⟩ := bind_ok h
    split at h
    · obtain ⟨fl, hfl, h⟩ := bind_ok h
      have := iht hl ht hk.1.1.2 hb.1.1 hfl
      cases fl with
      | returned u => cases h; exact this
      | next => exact ihr this (block_next hc hp hk.1.1.2 ht hfl) hk.2 hb.2 h
    · obtain ⟨fl, hfl, h⟩ := bind_ok h
      have := ihe hl ht hk.1.2 hb.1.2 hfl
      cases fl with
      | returned u => cases h; exact this
      | next => exact ihr this (block_next hc hp hk.1.2 ht hfl) hk.2 hb.2 h
    · cases h
  | loop k a b body rest ihb ihr =>
    intro d lets flow hl ht hk hb h
    simp only [plainBlock, Bool.and_eq_true] at hb
    simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq] at hk
    simp only [evalBlock] at h
    obtain ⟨x, _, h⟩ := bind_ok h
    obtain ⟨y, _, h⟩ := bind_ok h
    split at h
    · obtain ⟨fl, hfl, h⟩ := bind_ok h
      have := outside_iterate
        (I := fun lets => Given M okL lets ∧ LetsOk env Γ (fun k => d k = true) lets)
        (fun lets i flow hl h => by
          have ht' : LetsOk env Γ (fun j => extB d k j = true) (setSlot lets k (.int i)) := by
            rw [ext_extB]; exact hl.2.set hk.1.1.2 (.int i)
          have ho := ihb (outside_setSlot hl.1 fun _ => .int i) ht' hk.1.2 hb.1 h
          cases flow with
          | returned v => exact ho
          | next after =>
            have hn := block_next hc hp hk.1.2 ht' h
            rw [ext_extB] at hn
            exact ⟨ho, hn.ext_weaken⟩) _ _ _ _ ⟨hl, ht⟩ hfl
      cases fl with
      | returned u => cases h; exact this
      | next => exact ihr this.1 this.2 hk.2 hb.2 h
    · cases h
  | write | ask | deferWrite | stop | repeatS | command | agg | fail | tryS =>
    intro d lets flow _ _ _ _ h; simp [evalBlock] at h

end

/-! ## The functions of a program -/

/-- The types of a body's parameters and slots. -/
def ctxOf (sig : List Ty × Ty) (letTypes : List Ty) : Ctx := ⟨sig.1, fun k => letTypes[k]?⟩

/-- Whether every function does with entities what `M` says, by what it
says of the functions they call. `lets` has the types of each one's let
slots. -/
def Making.closed (M : Making) (env : Env) (lets : List (List Ty)) (fns : List RFunction) : Bool :=
  M.dataOk env && fns.zipIdx.all fun x =>
    !(M.gives x.2).plain || match env.sigs[x.2]? with
      | none => true
      | some sig =>
        checkBlock env (ctxOf sig (lets.getD x.2 [])) sig.2 (fun _ => false) x.1.body &&
        plainBlock env (ctxOf sig (lets.getD x.2 [])) M (fun k => (M.gives x.2).keeps.contains k)
          (fun k => !(M.gives x.2).strange.contains k) (fun _ => false) x.1.body

/-- The slots a body keeps something in that was not made outside, when
those of `okL` were. -/
def strangeIn (env : Env) (Γ : Ctx) (M : Making) (okP okL : Nat → Bool) :
    (Nat → Bool) → Block → List Nat
  | d, .letS k e rest =>
    let more := strangeIn env Γ M okP okL (extB d k) rest
    if outside M (fun e => infer env d Γ e none) okP okL e then more else k :: more
  | d, .check _ rest => strangeIn env Γ M okP okL d rest
  | d, .ifS _ thn els rest => strangeIn env Γ M okP okL d thn ++
    strangeIn env Γ M okP okL d els ++ strangeIn env Γ M okP okL d rest
  | d, .loop k _ _ body rest =>
    strangeIn env Γ M okP okL (extB d k) body ++ strangeIn env Γ M okP okL d rest
  | _, _ => []

/-- All of them: each round finds one more, or none is left. -/
def strangeSlots (env : Env) (Γ : Ctx) (M : Making) (okP : Nat → Bool) (b : Block) :
    Nat → List Nat → List Nat
  | 0, found => found
  | n + 1, found =>
    let more := (strangeIn env Γ M okP (fun k => !found.contains k) (fun _ => false) b).filter
      (!found.contains ·)
    if more.isEmpty then found else strangeSlots env Γ M okP b n (found ++ more)

/-- What a function with the types `Γ` does with entities, where it is well
typed. -/
def Making.givesOf (M : Making) (env : Env) (Γ : Ctx) (typed : Bool) (b : Block) : Gives :=
  let every := (strangeIn env Γ M (fun _ => false) (fun _ => false) (fun _ => false) b).length + 1
  let slots := fun okP => strangeSlots env Γ M okP b every []
  let gives := fun okP => plainBlock env Γ M okP (fun k => !(slots okP).contains k) (fun _ => false) b
  let keeps := (List.range Γ.params.length).filter fun p => !gives (· != p)
  { plain := typed && gives fun _ => true
    keeps
    strange := slots fun k => keeps.contains k }

/-- What every function does with entities, by what those it calls do:
from "nothing" on, as many rounds as it takes. `Making.closed` checks what
is found. `typed` says of each its types, and whether it has them. -/
def Making.settle (M : Making) (env : Env) (fns : List ((Ctx × Bool) × RFunction)) :
    Nat → List Gives → Making
  | 0, found => { M with gives := fun f => found.getD f {} }
  | n + 1, found =>
    let M' := { M with gives := fun f => found.getD f {} }
    let next := fns.map fun x => M'.givesOf env x.1.1 x.1.2 x.2.body
    if next = found then M' else M.settle env fns n next

/-- **A function gives what is made outside when what it gives something of
is.** -/
theorem call_outside {M : Making} {env : Env} {lets : List (List Ty)} {fns : List RFunction}
    (hprog : ProgramTy env fns) (hM : M.closed env lets fns = true) :
    ∀ depth : Nat, Hands env M (callFn fns depth)
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [callFn] at h
  | depth + 1, f, args, ps, r, v, hf, hs, hp, ha, h => by
    simp only [callFn] at h
    split at h
    · rename_i g hg
      have hM0 := hM
      simp only [Making.closed, Bool.and_eq_true] at hM
      have := List.all_eq_true.mp hM.2 (g, f) (by
        rw [List.mem_iff_getElem?]; exact ⟨f, by simp [List.getElem?_zipIdx, hg]⟩)
      simp only [hf, Bool.not_true, Bool.false_or, hs, Bool.and_eq_true] at this
      simp only [Run.runBody] at h
      obtain ⟨flow, hflow, h⟩ := bind_ok h
      have := outside_block hM.1 (call_sound hprog depth)
        (call_outside hprog hM0 depth) hp ha g.body
        (by intro k w hw; simp at hw) (fun _ _ h => by simp at h) this.1 this.2 hflow
      cases flow with
      | returned w => cases h; exact this
      | next => cases h
    · cases h

/-! ## What the state checker takes of a program -/

/-- The owned lists of an entity are lists of entities. -/
def Making.fits (M : Making) (env : Env) (n : Name) : Bool :=
  match env.entities n with
  | some ts => (M.owned n).all fun o => ts[o.1]? = some (.list (.entityRef o.2))
  | none => false

/-- What the proof says of an aggregate's or an entity's checker in a program,
for a body whose parameters have the types `ps` and whose let slots expect
`expects`. -/
def Making.shapeIn (M : Making) (env : Env) (fns : List RFunction) (n : Nat) (name : Name)
    (ps : List Ty) (expects : Nat → Option Ty) : Shape :=
  { M.shape name (quantOf fns n) with
    infer := fun slots exp e => infer env (fun k => (slots k).isSome) ⟨ps, slots⟩ e exp
    lets := expects
    made := fun t v => HasTy env v t ∧ Outside M v
    typed := fun t v => HasTy env v t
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
well typed, they do with entities what `M` says, and the owned lists of the
followed one hold entities. -/
theorem shapeIn_reads {M : Making} {env : Env} {fns : List RFunction} {n depth : Nat} {name : Name}
    {ps : List Ty} {expects : Nat → Option Ty} (hprog : ProgramTy env fns) {lts : List (List Ty)}
    (hM : M.closed env lts fns = true)
    (hfit : M.fits env name = true) :
    Reads (M.shapeIn env fns n name ps expects) (callFn fns depth) where
  ok := quantOf_sound fns n depth
  int k := ⟨⟨.int k, .int k⟩, .int k⟩
  typed := by
    intro types exp params lets e t v hparams htypes hinfer hev
    have := eval_sound (Γ := ⟨ps, types⟩) (call_sound hprog depth) hparams (lets := lets)
      (fun k t' _ ht' => htypes k t' ht') (infer_sound e exp t hinfer)
    rw [hev] at this; exact this
  eval := by
    intro R types exp as ls params lets e t v hR hps hls hparams htypes hmakes hty hev
    have hd : M.dataOk env = true := by
      simp only [Making.closed, Bool.and_eq_true] at hM; exact hM.1
    refine ⟨hty, outside_eval hd (call_outside hprog hM depth) e ?_ ?_
      (.infer (call_sound hprog depth) (Γ := ⟨ps, types⟩) hparams
        (fun k t' _ ht' => htypes k t' ht')) hmakes hev⟩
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
