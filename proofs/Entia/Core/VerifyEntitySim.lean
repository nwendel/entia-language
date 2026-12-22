import Entia.Core.VerifyEntity

/-!
# Entity steps, second half: the step follows a reached entity (V2d)

`Entia/Core/VerifyEntity.lean` showed that every entity of the list at
`path` after an action is one that was there before, one inside an
argument, or one the action reached on every list of the way (`SelFrom`).
This file follows a reached entity through the run of the action and the
statements of its step (`Entia.Verify.entityStep`) side by side: the step's
slots end as the entity's fields and states after the action
(`sim_Ds`). With `kept_action` that gives `entity_sound`: when the step is
valid, every entity of that list after the action keeps the invariants of
its entity.
-/

namespace Entia.Verify
open Entia.Core Entia.Run

/-! ## The entity at the end of a path -/

/-- The owned lists of the entity at the end of `q`. -/
def entLists : List (Nat × REntity) → List Nat → List (Nat × REntity)
  | ls, [] => ls
  | ls, l :: q => entLists (ls.getD l (0, {})).2.lists q

theorem entityAt_lists : ∀ (ls : List (Nat × REntity)) (q : List Nat) (e : REntity),
    entityAt ls q = some e → entLists ls q = e.lists
  | ls, [], e, h => by simp [entityAt] at h
  | ls, [l], e, h => by
    simp only [entityAt, Option.map_eq_some_iff] at h
    obtain ⟨⟨f, e'⟩, h1, rfl⟩ := h
    simp [entLists, List.getD_eq_getElem?_getD, h1]
  | ls, l :: l2 :: q, e, h => by
    simp only [entityAt] at h
    cases h1 : ls[l]? with
    | none => simp [h1] at h
    | some p =>
      obtain ⟨f, e'⟩ := p
      simp only [h1, Option.bind_some] at h
      simp only [entLists, List.getD_eq_getElem?_getD, h1, Option.getD_some]
      exact entityAt_lists e'.lists (l2 :: q) e h

/-- What the rules of an entity read: its fields and its states. -/
def entAgg (x : Ent) : AggVal := { fields := x.fields, dims := x.dims }

/-! ## Unknown parameters of an entity step -/

/-- The unknown parameters are values of their types. -/
inductive TKinds (TV : Ty → Value → Prop) : List Ty → List Value → Prop
  | nil : TKinds TV [] []
  | cons {t : Ty} {v : Value} {ts : List Ty} {vs : List Value} :
    TV t v → TKinds TV ts vs → TKinds TV (t :: ts) (v :: vs)

theorem TKinds.length {TV : Ty → Value → Prop} {ts : List Ty} {vs : List Value}
    (h : TKinds TV ts vs) : vs.length = ts.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem TKinds.append {TV : Ty → Value → Prop} {ts ts' : List Ty} {vs vs' : List Value}
    (h : TKinds TV ts vs) (h' : TKinds TV ts' vs') : TKinds TV (ts ++ ts') (vs ++ vs') := by
  induction h with
  | nil => simpa using h'
  | cons hk _ ih => exact .cons hk ih

theorem TKinds.get {TV : Ty → Value → Prop} {ts : List Ty} {vs : List Value}
    (h : TKinds TV ts vs) : ∀ (j : Nat) (v : Value), vs[j]? = some v →
      ∃ t, ts[j]? = some t ∧ TV t v := by
  induction h with
  | nil => intro j v hv; simp at hv
  | cons hk _ ih =>
    intro j v hv
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
      subst hv
      exact ⟨_, rfl, hk⟩
    | succ j => simpa using ih j v (by simpa using hv)

/-- The types an unknown parameter of an entity step has. -/
def okTy (c : ECtx) (t : Ty) : Prop := t = .bool ∨ ∃ f, t = c.fields.getD f .bool

theorem cond_extE (c : ECtx) (cond : LExpr) (line : Bool) (u : List Ty) :
    ∃ ks, (c.cond cond line u).2 = u ++ ks ∧ ∀ t, t ∈ ks → okTy c t := by
  unfold ECtx.cond
  generalize memberTest _ _ _ cond = m
  cases m with
  | some e => exact ⟨[], by simp, by simp⟩
  | none => exact ⟨[.bool], by simp, by simp [okTy]⟩

theorem own_ext (c : ECtx) (l dep : Nat) (u : List Ty) :
    ∃ ks, (c.own l dep u).2.1 = u ++ ks ∧ ∀ t, t ∈ ks → okTy c t := by
  unfold ECtx.own
  split
  · exact ⟨[c.fields.getD (c.lists.getD l 0) .bool], by simp [ECtx.unknownField],
      by simp only [List.mem_singleton]; intro t ht; exact .inr ⟨_, ht⟩⟩
  · exact ⟨[], by simp, by simp⟩

theorem value_ext (c : ECtx) (f : Nat) (v : Val) (u : List Ty) :
    ∃ ks, (c.value f v u).2 = u ++ ks ∧ ∀ t, t ∈ ks → okTy c t := by
  cases v with
  | param p => exact ⟨[], by simp [ECtx.value], by simp⟩
  | some p => exact ⟨[], by simp [ECtx.value], by simp⟩
  | appended p => exact ⟨[c.fields.getD f .bool], by simp [ECtx.value, ECtx.unknownField],
      by simp only [List.mem_singleton]; intro t ht; exact .inr ⟨_, ht⟩⟩
  | removed p => exact ⟨[c.fields.getD f .bool], by simp [ECtx.value, ECtx.unknownField],
      by simp only [List.mem_singleton]; intro t ht; exact .inr ⟨_, ht⟩⟩

theorem eachSet_ext (c : ECtx) (f l p : Nat) (u : List Ty) :
    ∃ ks, (c.eachSet f l p u).2 = u ++ ks ∧ ∀ t, t ∈ ks → okTy c t := by
  have hu : ∃ ks, (c.unknownField f u).2 = u ++ ks ∧ ∀ t, t ∈ ks → okTy c t :=
    ⟨[c.fields.getD f .bool], by simp [ECtx.unknownField],
      by simp only [List.mem_singleton]; intro t ht; exact .inr ⟨_, ht⟩⟩
  unfold ECtx.eachSet
  split
  · split
    · exact ⟨[], by simp, by simp⟩
    · exact hu
  · split
    · exact ⟨[], by simp, by simp⟩
    · exact hu

theorem ext_trans {c : ECtx} {u u1 u2 k1 k2 : List Ty} (h1 : u1 = u ++ k1)
    (h1' : ∀ t, t ∈ k1 → okTy c t) (h2 : u2 = u1 ++ k2) (h2' : ∀ t, t ∈ k2 → okTy c t) :
    ∃ ks, u2 = u ++ ks ∧ ∀ t, t ∈ ks → okTy c t :=
  ⟨k1 ++ k2, by rw [h2, h1, List.append_assoc], by
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact h1' t h
    · exact h2' t h⟩

mutual
theorem eStep_ext (c : ECtx) : ∀ (s : EStmt) (dep : Nat) (each : Bool) (u : List Ty),
    ∃ ks, (eStep c s dep each u).2.1 = u ++ ks ∧ ∀ t, t ∈ ks → okTy c t
  | .move d ss t fill, dep, each, u => by
    simp only [eStep]; split <;> exact ⟨[], by simp, by simp⟩
  | .set f v, dep, each, u => by
    simp only [eStep]
    split
    · exact value_ext c f v u
    · exact ⟨[], by simp, by simp⟩
  | .setEach f _l p, dep, each, u => by
    simp only [eStep]
    split
    · exact eachSet_ext c f _l p u
    · exact ⟨[], by simp, by simp⟩
  | .ite cond thn els, dep, each, u => by
    obtain ⟨k1, h1, h1'⟩ := cond_extE c cond (dep == c.path.length && each) u
    obtain ⟨k2, h2, h2'⟩ := eSteps_ext c thn dep each (c.cond cond (dep == c.path.length && each) u).2
    obtain ⟨k3, h3, h3'⟩ := eSteps_ext c els dep each
      (eStep.eSteps c thn dep each (c.cond cond (dep == c.path.length && each) u).2).2.1
    obtain ⟨k12, h12, h12'⟩ := ext_trans h1 h1' h2 h2'
    obtain ⟨ks, hks, hks'⟩ := ext_trans h12 h12' h3 h3'
    exact ⟨ks, by simpa [eStep] using hks, hks'⟩
  | .fail _ _, dep, each, u => ⟨[], by simp [eStep], by simp⟩
  | .add l p, dep, each, u => by simpa [eStep] using own_ext c l dep u
  | .drop l k g del rules, dep, each, u => by simpa [eStep] using own_ext c l dep u
  | .atMove l k d ss t fill, dep, each, u => by
    simp only [eStep]
    split
    · exact own_ext c l dep u
    · split <;> exact ⟨[], by simp, by simp⟩
  | .byKey l k x, dep, each, u => by
    simp only [eStep]
    split
    · exact own_ext c l dep u
    · split
      · exact eStep_ext c x (dep + 1) false u
      · exact ⟨[], by simp, by simp⟩
  | .forEach l body, dep, each, u => by
    simp only [eStep]
    split
    · exact own_ext c l dep u
    · split
      · exact eSteps_ext c body (dep + 1) true u
      · exact ⟨[], by simp, by simp⟩

theorem eSteps_ext (c : ECtx) : ∀ (body : List EStmt) (dep : Nat) (each : Bool) (u : List Ty),
    ∃ ks, (eStep.eSteps c body dep each u).2.1 = u ++ ks ∧ ∀ t, t ∈ ks → okTy c t
  | [], dep, each, u => ⟨[], by simp [eStep.eSteps], by simp⟩
  | s :: rest, dep, each, u => by
    obtain ⟨k1, h1, h1'⟩ := eStep_ext c s dep each u
    obtain ⟨k2, h2, h2'⟩ := eSteps_ext c rest dep each (eStep c s dep each u).2.1
    obtain ⟨ks, hks, hks'⟩ := ext_trans h1 h1' h2 h2'
    exact ⟨ks, by simpa [eStep.eSteps] using hks, hks'⟩
end

mutual
theorem rStep_ext (c : ECtx) : ∀ (s : RStmt) (u : List Ty),
    ∃ ks, (rStep c s u).2.1 = u ++ ks ∧ ∀ t, t ∈ ks → okTy c t
  | .atMove l k d ss t fill, u => by
    simp only [rStep]; split <;> exact ⟨[], by simp, by simp⟩
  | .atSet l k f v, u => by
    simp only [rStep]
    split
    · exact value_ext c f v u
    · exact ⟨[], by simp, by simp⟩
  | .atE l k x, u => by
    simp only [rStep]
    split
    · exact eStep_ext c x 1 false u
    · exact ⟨[], by simp, by simp⟩
  | .forEach l body, u => by
    simp only [rStep]
    split
    · exact eSteps_ext c body 1 true u
    · exact ⟨[], by simp, by simp⟩
  | .ite cond thn els, u => by
    obtain ⟨k1, h1, h1'⟩ := cond_extE c cond false u
    obtain ⟨k2, h2, h2'⟩ := rSteps_ext c thn (c.cond cond false u).2
    obtain ⟨k3, h3, h3'⟩ := rSteps_ext c els (rStep.rSteps c thn (c.cond cond false u).2).2.1
    obtain ⟨k12, h12, h12'⟩ := ext_trans h1 h1' h2 h2'
    obtain ⟨ks, hks, hks'⟩ := ext_trans h12 h12' h3 h3'
    exact ⟨ks, by simpa [rStep] using hks, hks'⟩
  | .move _ _ _ _, u => ⟨[], by simp [rStep], by simp⟩
  | .set _ _, u => ⟨[], by simp [rStep], by simp⟩
  | .append _ _, u => ⟨[], by simp [rStep], by simp⟩
  | .remove _ _, u => ⟨[], by simp [rStep], by simp⟩
  | .add _ _, u => ⟨[], by simp [rStep], by simp⟩
  | .drop _ _ _ _ _, u => ⟨[], by simp [rStep], by simp⟩
  | .fail _ _, u => ⟨[], by simp [rStep], by simp⟩

theorem rSteps_ext (c : ECtx) : ∀ (body : List RStmt) (u : List Ty),
    ∃ ks, (rStep.rSteps c body u).2.1 = u ++ ks ∧ ∀ t, t ∈ ks → okTy c t
  | [], u => ⟨[], by simp [rStep.rSteps], by simp⟩
  | s :: rest, u => by
    obtain ⟨k1, h1, h1'⟩ := rStep_ext c s u
    obtain ⟨k2, h2, h2'⟩ := rSteps_ext c rest (rStep c s u).2.1
    obtain ⟨ks, hks, hks'⟩ := ext_trans h1 h1' h2 h2'
    exact ⟨ks, by simpa [rStep.rSteps] using hks, hks'⟩
end

mutual
theorem dStep_ext (c : ECtx) : ∀ (s : DStmt) (u : List Ty),
    ∃ ks, (dStep c s u).2.1 = u ++ ks ∧ ∀ t, t ∈ ks → okTy c t
  | .plain s, u => by simpa [dStep] using rStep_ext c s u
  | .letS _ _, u => ⟨[], by simp [dStep], by simp⟩
  | .ite cond thn els, u => by
    obtain ⟨k1, h1, h1'⟩ := cond_extE c cond false u
    obtain ⟨k2, h2, h2'⟩ := dSteps_ext c thn (c.cond cond false u).2
    obtain ⟨k3, h3, h3'⟩ := dSteps_ext c els (dSteps c thn (c.cond cond false u).2).2.1
    obtain ⟨k12, h12, h12'⟩ := ext_trans h1 h1' h2 h2'
    obtain ⟨ks, hks, hks'⟩ := ext_trans h12 h12' h3 h3'
    exact ⟨ks, by simpa [dStep] using hks, hks'⟩
  | .ifData k thn els, u => by
    obtain ⟨k2, h2, h2'⟩ := dSteps_ext c thn u
    obtain ⟨k3, h3, h3'⟩ := dSteps_ext c els (dSteps c thn u).2.1
    obtain ⟨ks, hks, hks'⟩ := ext_trans h2 h2' h3 h3'
    exact ⟨ks, by simpa [dStep] using hks, hks'⟩
  | .forEachD l vals body, u => by
    obtain ⟨ks, hks, hks'⟩ := rStep_ext { c with vals, vList := l } (.forEach l body) u
    exact ⟨ks, by simpa [dStep] using hks, hks'⟩

theorem dSteps_ext (c : ECtx) : ∀ (body : List DStmt) (u : List Ty),
    ∃ ks, (dSteps c body u).2.1 = u ++ ks ∧ ∀ t, t ∈ ks → okTy c t
  | [], u => ⟨[], by simp [dSteps], by simp⟩
  | s :: rest, u => by
    obtain ⟨k1, h1, h1'⟩ := dStep_ext c s u
    obtain ⟨k2, h2, h2'⟩ := dSteps_ext c rest (dStep c s u).2.1
    obtain ⟨ks, hks, hks'⟩ := ext_trans h1 h1' h2 h2'
    exact ⟨ks, by simpa [dSteps] using hks, hks'⟩
end

/-! ## One entity, followed through an action -/

/-- What is fixed while the step of one entity is compared with a run of
the action: the aggregate `a` before the action, the arguments the run
reads `A` (the action's, then its let slots `F`), the step's parameters
before its unknown ones `P0`, the entity before (`x0`) and after (`xf`) the
action, and `TV`, which values the step's unknown parameters may have. -/
structure EFrame where
  call : Nat → List Value → Except Failure Value
  evalI : List Value → List Value → Expr → Option Value
  r : RAggregate
  a : AggVal
  c : ECtx
  A : List Value
  F : List Value
  PW : List Value
  P0 : List Value
  x0 : Ent
  xf : Ent
  eDims : Nat
  TV : Ty → Value → Prop

structure EFrame.Ok (fr : EFrame) : Prop where
  agrees : Agrees fr.call fr.evalI
  pw : ∃ more, fr.P0 = fr.PW ++ more
  plen : fr.P0.length = fr.c.unknown0
  arg : ∀ p, p < fr.c.n → fr.P0[1 + p]? = some (Run.arg fr.A p)
  slot : ∀ p, fr.c.n ≤ p → Run.arg fr.A p = fr.F.getD (p - fr.c.n) .none
  atag : ∀ i, i < fr.r.dims.length → fr.P0[fr.c.aTags + i]? = some (.int (stateOf fr.a.dims i))
  etag : ∀ i, i < fr.eDims → fr.P0[fr.c.eTags + i]? = some (.int (stateOf fr.x0.dims i))
  bool : ∀ b, fr.TV .bool (.bool b)
  tvf : ∀ f, f < fr.c.fields.length →
    fr.TV (fr.c.fields.getD f .bool) (fr.xf.fields.getD f .none)
  /-- The values are worked out on the aggregate before the step. -/
  before : fr.PW[0]? = some (.record fr.r.name fr.a.fields)
  aLists : fr.c.aLists = fr.r.lists.map (·.1)
  /-- The entity before the step: its fields, and it as a whole (§7.12.13). -/
  efield : ∀ j, j < fr.c.fields.length → fr.P0[fr.c.fields0 + j]? = some (fr.x0.fields.getD j .none)
  whole : fr.P0[fr.c.whole]? = some fr.x0.toValue
  x0len : fr.x0.fields.length = fr.c.fields.length
  top : ∀ l, fr.c.path = [l] → fr.x0.toValue ∈ fr.r.entities fr.a l
  /-- A step's entity in a loop nested at any depth is at the loop's path
  from the aggregate. -/
  nested : ∀ o q, fr.c.path = o :: q → q ≠ [] → fr.x0.toValue ∈ fr.r.pathItems fr.a (o :: q)
  ents : ∀ l v, v ∈ fr.r.entities fr.a l → v.toEnt.toValue = v
  /-- The entities at any path below them are entities too. -/
  under : ∀ o w q v, w ∈ fr.r.entities fr.a o → v ∈ (fr.r.entity o).under w q →
    v.toEnt.toValue = v
  aRoot : fr.c.aRoot = fr.r.lists
  /-- What the run worked out for the loop the step's members are in. -/
  each : fr.c.path.head? = some fr.c.vList → ∀ k e, fr.c.vals.lookup k = some e →
    ∃ lk xs, lk.length ≤ k ∧ (∀ i v, lk[i]? = some v → fr.F.getD i .none = v) ∧
      (fr.r.entities fr.a fr.c.vList).mapM (fun w => eval fr.call (w :: fr.PW) lk e) = .ok xs ∧
      fr.F.getD k .none = .list xs

theorem evalFields_params (call : Nat → List Value → Except Failure Value) (P L xs : List Value)
    (f0 : Nat) : ∀ js : List Nat, (∀ j, j ∈ js → P[f0 + j]? = some (xs.getD j .none)) →
    evalFields call P L (js.map fun j => (j, Expr.param (f0 + j))) =
      .ok (js.map fun j => (j, xs.getD j .none))
  | [], _ => rfl
  | j :: js, h => by
    have hj := h j (by simp)
    have hr := evalFields_params call P L xs f0 js (fun j hj => h j (by simp [hj]))
    simp [evalFields, eval, hj, hr, bind, Except.bind, pure, Except.pure]

theorem replaceFields_same (xs : List Value) : ∀ js : List Nat, (∀ j, j ∈ js → j < xs.length) →
    replaceFields xs (js.map fun j => (j, xs.getD j .none)) = xs
  | [], _ => rfl
  | j :: js, h => by
    have hj := h j (by simp)
    have : xs.set j (xs.getD j .none) = xs := by
      simp [List.getD_eq_getElem?_getD, hj]
    simp only [List.map_cons, replaceFields, this]
    exact replaceFields_same xs js (fun j hj => h j (by simp [hj]))

/-- The value of a loop on the entity before the step, as the step reads
it (§7.12.13). -/
theorem eachValue_eval (call : Nat → List Value → Except Failure Value) (c : ECtx)
    (P L : List Value) (x : Ent) (e : Expr) (v : Value)
    (hw : P[c.whole]? = some x.toValue)
    (hf : ∀ j, j < c.fields.length → P[c.fields0 + j]? = some (x.fields.getD j .none))
    (hlen : x.fields.length = c.fields.length)
    (h : eval call (x.toValue :: P) L e = .ok v) :
    eval call P L (c.eachValue e) = .ok v := by
  have hfs := evalFields_params call P L x.fields c.fields0 (List.range c.fields.length)
    (fun j hj => hf j (List.mem_range.mp hj))
  have hrep := replaceFields_same x.fields (List.range c.fields.length)
    (fun j hj => by rw [hlen]; exact List.mem_range.mp hj)
  have hte : x.toValue.toEnt = x := by cases x; rfl
  have hx : Ent.toValue { x with fields := x.fields } = x.toValue := rfl
  unfold ECtx.eachValue
  simp only [eval, evalAll, hw, hfs, hte, hrep, hx, bind, Except.bind, pure, Except.pure,
    Value.items, List.mapM_cons, List.mapM_nil, h]
  rfl

/-- The step's slots say what the run has made of the entity `E` so far:
the action's own let slots `lets`, `ok`, a field as it is now or as it is
after the action, and the states. -/
structure EInv (fr : EFrame) (lets : List Value) (E : Ent) (L : List Value) : Prop where
  letsLen : lets.length ≤ fr.c.ok
  sync : ∀ j, j < fr.c.ok → L[j]? = some (lets.getD j .none)
  len : L.length = fr.c.ok + 1 + fr.c.fields.length + fr.eDims
  ok : L[fr.c.ok]? = some (.bool true)
  field : ∀ f, f < fr.c.fields.length →
    L[fr.c.fieldSlot f]? = some (E.fields.getD f .none) ∨
      L[fr.c.fieldSlot f]? = some (fr.xf.fields.getD f .none)
  tag : ∀ i, i < fr.eDims → L[fr.c.tagSlot i]? = some (.int (stateOf E.dims i))
  flen : E.fields.length = fr.c.fields.length
  dlen : E.dims.length = fr.eDims

theorem EInv.setLet {fr : EFrame} {lets : List Value} {E : Ent} {L : List Value}
    (h : EInv fr lets E L) (k : Nat) (v : Value) (hk : k < fr.c.ok) :
    EInv fr (setSlot lets k v) E (setSlot L k v) := by
  obtain ⟨hlen, hval, hother⟩ := setSlot_in L k v (by have := h.len; omega)
  refine ⟨setSlot_length lets k v _ h.letsLen hk, ?_, by rw [hlen, h.len], ?_, ?_, ?_, h.flen,
    h.dlen⟩
  · intro j hj
    rw [setSlot_getD]
    by_cases hjk : j = k
    · subst hjk; simpa using hval
    · simpa [hjk, hother j hjk] using h.sync j hj
  · rw [hother _ (by omega)]; exact h.ok
  · intro f hf
    rw [hother _ (by unfold ECtx.fieldSlot; omega)]; exact h.field f hf
  · intro i hi
    rw [hother _ (by unfold ECtx.tagSlot; omega)]; exact h.tag i hi

/-- The entity changes in one field, and the field's slot gets what the
field is now or what it is after the action. -/
theorem EInv.setField {fr : EFrame} {lets : List Value} {E E' : Ent} {L : List Value}
    (h : EInv fr lets E L) (f : Nat) (hf : f < fr.c.fields.length) (v : Value)
    (hv : v = E'.fields.getD f .none ∨ v = fr.xf.fields.getD f .none)
    (hdims : E'.dims = E.dims) (hflen : E'.fields.length = E.fields.length)
    (hsame : ∀ g, g ≠ f → E'.fields.getD g .none = E.fields.getD g .none) :
    EInv fr lets E' (setSlot L (fr.c.fieldSlot f) v) := by
  obtain ⟨hlen, hval, hother⟩ := setSlot_in L (fr.c.fieldSlot f) v
    (by have := h.len; unfold ECtx.fieldSlot; omega)
  refine ⟨h.letsLen, ?_, by rw [hlen, h.len], ?_, ?_, ?_, by rw [hflen, h.flen],
    by rw [hdims, h.dlen]⟩
  · intro j hj
    rw [hother _ (by unfold ECtx.fieldSlot; omega)]; exact h.sync j hj
  · rw [hother _ (by unfold ECtx.fieldSlot; omega)]; exact h.ok
  · intro g hg
    by_cases hgf : g = f
    · subst hgf
      rcases hv with hv | hv
      · left; rw [hval, hv]
      · right; rw [hval, hv]
    · rw [hother _ (by unfold ECtx.fieldSlot; omega), hsame g hgf]; exact h.field g hg
  · intro i hi
    rw [hother _ (by unfold ECtx.fieldSlot ECtx.tagSlot; omega), hdims]; exact h.tag i hi

/-- The entity moves in one dimension, and the dimension's slot gets the
state it is in now. -/
theorem EInv.setTag {fr : EFrame} {lets : List Value} {E E' : Ent} {L : List Value}
    (h : EInv fr lets E L) (d : Nat) (hd : d < fr.eDims)
    (hfields : E'.fields = E.fields) (hdlen : E'.dims.length = E.dims.length)
    (hsame : ∀ i, i ≠ d → stateOf E'.dims i = stateOf E.dims i) :
    EInv fr lets E' (setSlot L (fr.c.tagSlot d) (.int (stateOf E'.dims d))) := by
  obtain ⟨hlen, hval, hother⟩ := setSlot_in L (fr.c.tagSlot d) (.int (stateOf E'.dims d))
    (by have := h.len; unfold ECtx.tagSlot; omega)
  refine ⟨h.letsLen, ?_, by rw [hlen, h.len], ?_, ?_, ?_, by rw [hfields, h.flen],
    by rw [hdlen, h.dlen]⟩
  · intro j hj
    rw [hother _ (by unfold ECtx.tagSlot; omega)]; exact h.sync j hj
  · rw [hother _ (by unfold ECtx.tagSlot; omega)]; exact h.ok
  · intro g hg
    rw [hother _ (by unfold ECtx.fieldSlot ECtx.tagSlot; omega), hfields]; exact h.field g hg
  · intro i hi
    by_cases hid : i = d
    · subst hid; exact hval
    · rw [hother _ (by unfold ECtx.tagSlot; omega), hsame i hid]; exact h.tag i hi

theorem EInv.lets {fr : EFrame} {lets : List Value} {E : Ent} {L : List Value}
    (h : EInv fr lets E L) : ∀ (k : Nat) (w : Value), lets[k]? = some w → L[k]? = some w := by
  intro k w hk
  have hlt : k < lets.length := by
    cases Nat.lt_or_ge k lets.length with
    | inl h' => exact h'
    | inr h' => simp [List.getElem?_eq_none h'] at hk
  rw [h.sync k (by have := h.letsLen; omega)]
  simp [List.getD_eq_getElem?_getD, hk]

theorem EFrame.Ok.param {fr : EFrame} (h : fr.Ok) (U L : List Value) (i : Nat) (v : Value)
    (hv : (fr.P0 ++ U)[i]? = some v) : fr.evalI (fr.P0 ++ U) L (.param i) = some v :=
  h.agrees.same (by simp [eval, hv])

theorem EFrame.Ok.letVal {fr : EFrame} (h : fr.Ok) (P L : List Value) (k : Nat) (v : Value)
    (hv : L[k]? = some v) : fr.evalI P L (.letVal k) = some v :=
  h.agrees.same (by simp [eval, hv])

/-- What the run works out, the step works out. -/
theorem EFrame.Ok.value {fr : EFrame} (hfr : fr.Ok) {lets : List Value} {E : Ent}
    {L : List Value} (hinv : EInv fr lets E L) (e : Expr) (v : Value)
    (h : eval fr.call fr.PW lets e = .ok v) (U : List Value) :
    fr.evalI (fr.P0 ++ U) L e = some v := by
  obtain ⟨more, hmore⟩ := hfr.pw
  have := hfr.agrees fr.PW lets e v (more ++ U) L h hinv.lets
  simpa [hmore, List.append_assoc] using this

/-- Values of the types the unknown parameters have exist. -/
theorem tkinds_exist (fr : EFrame) (hfr : fr.Ok) :
    ∀ ks : List Ty, (∀ t, t ∈ ks → okTy fr.c t) → ∃ vs, TKinds fr.TV ks vs
  | [], _ => ⟨[], .nil⟩
  | t :: ks, h => by
    obtain ⟨vs, hvs⟩ := tkinds_exist fr hfr ks (fun t ht => h t (by simp [ht]))
    rcases h t (by simp) with rfl | ⟨f, rfl⟩
    · exact ⟨.bool false :: vs, .cons (hfr.bool false) hvs⟩
    · by_cases hf : f < fr.c.fields.length
      · exact ⟨_ :: vs, .cons (hfr.tvf f hf) hvs⟩
      · have : fr.c.fields.getD f .bool = .bool := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hf)]
        rw [this]
        exact ⟨.bool false :: vs, .cons (hfr.bool false) hvs⟩

/-! ## Conditions -/

/-- A condition the step reads as an expression has the value the run
gives it. -/
theorem etest_eval (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (r : RAggregate) (a : AggVal) (aDims eDims : Nat) (line : Bool) (tag lineE : Nat → Expr)
    (ldims : List DimVal) (ent : Option (List DimVal))
    (htag : ∀ d, d < aDims → eval call params lets (tag d) = .ok (.int (stateOf a.dims d)))
    (hline : line = true → ∀ d, d < eDims →
      eval call params lets (lineE d) = .ok (.int (stateOf ldims d)))
    (hent : line = true → ent = some ldims)
    (data : Nat → Nat → Option Expr) (o : LExpr → Bool) (n next : Nat)
    (hdata : ∀ l p e, data l p = some e → n ≤ p → p - n < next →
      ∃ v, eval call params lets e = .ok v ∧ o (.data l p) = Value.eq v (.bool true)) :
    ∀ (t : LExpr) (e : Expr), condOk aDims eDims line t = true → dataFits n next t = true →
      memberTest tag (if line then some lineE else none) data t = some e →
      eval call params lets e = .ok (.bool (evalOn r a ent (t.fill o)))
  | .is d ss, e, hd, hf, h => by
    simp only [memberTest, Option.some.injEq] at h
    subst h
    simp only [condOk, decide_eq_true_eq] at hd
    simpa [evalOn, LExpr.fill] using isAny_eval call params lets (tag d) _ (htag d hd) ss
  | .line d ss, e, hd, hf, h => by
    cases line with
    | false => simp [memberTest] at h
    | true =>
      simp only [memberTest, ↓reduceIte, Option.map_some, Option.some.injEq] at h
      subst h
      simp only [condOk, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hd
      rw [hent rfl]
      simpa [evalOn, LExpr.fill] using isAny_eval call params lets (lineE d) _ (hline rfl d hd) ss
  | .lit b, e, _, hf, h => by
    simp only [memberTest, Option.some.injEq] at h
    subst h
    simp [eval, evalOn, LExpr.fill]
  | .not t, e, hd, hf, h => by
    simp only [dataFits] at hf
    simp only [memberTest, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    simp only [condOk] at hd
    simp [eval, etest_eval call params lets r a aDims eDims line tag lineE ldims ent htag hline
      hent data o n next hdata t x hd hf hx, evalOn, LExpr.fill, bind, Except.bind, pure, Except.pure]
  | .and t u, e, hd, hf, h => by
    simp only [condOk, Bool.and_eq_true] at hd
    simp only [dataFits, Bool.and_eq_true] at hf
    simp only [memberTest] at h
    split at h
    · rename_i x y hx hy
      simp only [Option.some.injEq] at h
      subst h
      have h1 := etest_eval call params lets r a aDims eDims line tag lineE ldims ent htag hline
        hent data o n next hdata t x hd.1 hf.1 hx
      have h2 := etest_eval call params lets r a aDims eDims line tag lineE ldims ent htag hline
        hent data o n next hdata u y hd.2 hf.2 hy
      cases h3 : evalOn r a ent (t.fill o) <;> cases h4 : evalOn r a ent (u.fill o) <;>
        simp [eval, h1, h2, h3, h4, evalOn, LExpr.fill, bind, Except.bind, pure, Except.pure]
    · cases h
  | .or t u, e, hd, hf, h => by
    simp only [condOk, Bool.and_eq_true] at hd
    simp only [dataFits, Bool.and_eq_true] at hf
    simp only [memberTest] at h
    split at h
    · rename_i x y hx hy
      simp only [Option.some.injEq] at h
      subst h
      have h1 := etest_eval call params lets r a aDims eDims line tag lineE ldims ent htag hline
        hent data o n next hdata t x hd.1 hf.1 hx
      have h2 := etest_eval call params lets r a aDims eDims line tag lineE ldims ent htag hline
        hent data o n next hdata u y hd.2 hf.2 hy
      cases h3 : evalOn r a ent (t.fill o) <;> cases h4 : evalOn r a ent (u.fill o) <;>
        simp [eval, h1, h2, h3, h4, evalOn, LExpr.fill, bind, Except.bind, pure, Except.pure]
    · cases h
  | .all _ _ _, e, _, hf, h => by simp [memberTest] at h
  | .any _ _ _, e, _, hf, h => by simp [memberTest] at h
  | .each _ _, e, _, hf, h => by simp [memberTest] at h
  | .sub _ _ _ _, e, _, hf, h => by simp [memberTest] at h
  | .data l p, e, _, hf, h => by
    simp only [memberTest, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    simp only [dataFits, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨v, hv, ho⟩ := hdata l p x hx hf.1 hf.2
    simp [eval, hv, evalOn, LExpr.fill, ho, bind, Except.bind, pure, Except.pure]

/-- A condition the step reads with no values for conditions on data has
none of them. -/
theorem memberTest_noData (tag : Nat → Expr) (line : Option (Nat → Expr))
    (data : Nat → Nat → Option Expr) (hnone : ∀ l p, data l p = none) (n next : Nat) :
    ∀ (t : LExpr) (e : Expr), memberTest tag line data t = some e → dataFits n next t = true
  | .data l p, e, h => by simp [memberTest, hnone] at h
  | .not t, e, h => by
    simp only [memberTest, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, -⟩ := h
    simpa [dataFits] using memberTest_noData tag line data hnone n next t x hx
  | .and t u, e, h => by
    simp only [memberTest] at h
    split at h
    · rename_i x y hx hy
      simp [dataFits, memberTest_noData tag line data hnone n next t x hx,
        memberTest_noData tag line data hnone n next u y hy]
    · cases h
  | .or t u, e, h => by
    simp only [memberTest] at h
    split at h
    · rename_i x y hx hy
      simp [dataFits, memberTest_noData tag line data hnone n next t x hx,
        memberTest_noData tag line data hnone n next u y hy]
    · cases h
  | .sub _ _ _ _, _, _ | .is _ _, _, _ | .lit _, _, _ | .all _ _ _, _, _ | .any _ _ _, _, _
  | .each _ _, _, _ | .line _ _, _, _ => by simp [dataFits]

/-- A condition with no atoms the run fills reads the same filled with
`false`. -/
theorem evalOn_fill_false (r : RAggregate) (a : AggVal) (ent : Option (List DimVal)) :
    ∀ t : LExpr, evalOn r a ent (t.fill fun _ => false) = evalOn r a ent t
  | .not t => by simp [LExpr.fill, evalOn, evalOn_fill_false r a ent t]
  | .and t u => by simp [LExpr.fill, evalOn, evalOn_fill_false r a ent t, evalOn_fill_false r a ent u]
  | .or t u => by simp [LExpr.fill, evalOn, evalOn_fill_false r a ent t, evalOn_fill_false r a ent u]
  | .sub _ _ _ _ | .data _ _ | .is _ _ | .lit _ | .all _ _ _ | .any _ _ _ | .each _ _ | .line _ _ => rfl

/-- A condition of the step: an expression with the condition's value,
perhaps after one more unknown parameter. -/
theorem cond_evalE (fr : EFrame) (hfr : fr.Ok) (cond : LExpr) (line : Bool) (u : List Ty)
    (U0 L : List Value) (hU0 : U0.length = u.length) (ent : Option (List DimVal))
    (hok : condOk fr.r.dims.length fr.eDims line cond = true)
    (hent : line = true → ent = some fr.x0.dims) (hnl : line = false) :
    ∃ ks Ve, (fr.c.cond cond line u).2 = u ++ ks ∧ TKinds fr.TV ks Ve ∧
      ∀ U2, fr.evalI (fr.P0 ++ (U0 ++ Ve ++ U2)) L (fr.c.cond cond line u).1 =
        some (.bool (evalOn fr.r fr.a ent cond)) := by
  subst hnl
  unfold ECtx.cond
  generalize hm : memberTest _ _ _ cond = m
  cases m with
  | some e =>
    refine ⟨[], [], by simp, .nil, ?_⟩
    intro U2
    apply hfr.agrees.same
    rw [← evalOn_fill_false]
    apply etest_eval fr.call _ L fr.r fr.a fr.r.dims.length fr.eDims false _ fr.c.eTag
      fr.x0.dims ent _ _ hent _ _ 0 0 (fun l p e h => by simp [ECtx.dataRead] at h) cond e hok
      (memberTest_noData _ _ _ (fun l p => by simp [ECtx.dataRead]) 0 0 cond e hm) hm
    · intro d hd
      simp [eval, prefix_get _ _ _ _ (hfr.atag d hd)]
    · intro _ d hd
      simp [ECtx.eTag, eval, prefix_get _ _ _ _ (hfr.etag d hd)]
  | none =>
    refine ⟨[.bool], [.bool (evalOn fr.r fr.a ent cond)], by simp, .cons (hfr.bool _) .nil, ?_⟩
    intro U2
    apply hfr.param
    show (fr.P0 ++ _)[fr.c.unknown0 + u.length]? = _
    rw [← hfr.plen, unknown_get _ _ _ _ _ _ rfl hU0]
    simp

/-- A condition inside an entity's body, as the run reads it: what the
entity's own lists answer (`o`, §7.14.10) is one more unknown parameter,
like any condition the step does not read. -/
theorem cond_evalE_fill (fr : EFrame) (hfr : fr.Ok) (cond : LExpr) (line : Bool) (u : List Ty)
    (U0 L : List Value) (hU0 : U0.length = u.length) (ent : Option (List DimVal))
    (o : LExpr → Bool)
    (hok : condOk fr.r.dims.length fr.eDims line cond = true)
    (hent : line = true → ent = some fr.x0.dims)
    (next : Nat) (hfd : dataFits fr.c.n next cond = true)
    (hdata : ∀ U l p e, fr.c.dataRead line l p = some e →
      fr.c.n ≤ p → p - fr.c.n < next →
      ∃ v, eval fr.call (fr.P0 ++ U) L e = .ok v ∧ o (.data l p) = Value.eq v (.bool true)) :
    ∃ ks Ve, (fr.c.cond cond line u).2 = u ++ ks ∧ TKinds fr.TV ks Ve ∧
      ∀ U2, fr.evalI (fr.P0 ++ (U0 ++ Ve ++ U2)) L (fr.c.cond cond line u).1 =
        some (.bool (evalOn fr.r fr.a ent (cond.fill o))) := by
  unfold ECtx.cond
  generalize hm : memberTest _ _ _ cond = m
  cases m with
  | some e =>
    refine ⟨[], [], by simp, .nil, ?_⟩
    intro U2
    apply hfr.agrees.same
    apply etest_eval fr.call _ L fr.r fr.a fr.r.dims.length fr.eDims line _ fr.c.eTag
      fr.x0.dims ent _ _ hent _ o fr.c.n next (hdata _) cond e hok hfd hm
    · intro d hd
      simp [eval, prefix_get _ _ _ _ (hfr.atag d hd)]
    · intro _ d hd
      simp [ECtx.eTag, eval, prefix_get _ _ _ _ (hfr.etag d hd)]
  | none =>
    refine ⟨[.bool], [.bool (evalOn fr.r fr.a ent (cond.fill o))], by simp,
      .cons (hfr.bool _) .nil, ?_⟩
    intro U2
    apply hfr.param
    show (fr.P0 ++ _)[fr.c.unknown0 + u.length]? = _
    rw [← hfr.plen, unknown_get _ _ _ _ _ _ rfl hU0]
    simp

/-! ## Values of loops nested at any depth (§7.12.13) -/

/-- Path `q` names owned lists below an entity of type `ent`, each one
there is. -/
def PathIn (ent : REntity) : List Nat → Prop
  | [] => True
  | i :: q => i < ent.lists.length ∧ PathIn (ent.list i).2 q

theorem mem_listPaths : ∀ (lists : List (Nat × REntity)) (i0 : Nat) (q : List Nat),
    q ∈ REntity.listPaths lists i0 → ∃ k, ∃ hk : k < lists.length, ∃ rest,
      q = (i0 + k) :: rest ∧ (rest = [] ∨ rest ∈ (lists[k]'hk).2.paths)
  | [], _, _, h => by simp [REntity.listPaths] at h
  | (f, e) :: rest, i0, q, h => by
    simp only [REntity.listPaths, List.cons_append, List.mem_cons, List.mem_append,
      List.mem_map] at h
    rcases h with h | ⟨r, hr, rfl⟩ | h
    · exact ⟨0, by simp, [], by simp [h], Or.inl rfl⟩
    · exact ⟨0, by simp, r, by simp, Or.inr (by simpa using hr)⟩
    · obtain ⟨k, hk, r, hq, hr⟩ := mem_listPaths rest (i0 + 1) q h
      exact ⟨k + 1, by simp; omega, r, by rw [hq]; congr 1; omega, by simpa using hr⟩

theorem mem_paths (ent : REntity) (q : List Nat) (h : q ∈ ent.paths) :
    ∃ i rest, q = i :: rest ∧ i < ent.lists.length ∧ (rest = [] ∨ rest ∈ (ent.list i).2.paths) := by
  obtain ⟨n, k, d, s, lists⟩ := ent
  simp only [REntity.paths] at h
  obtain ⟨i, hi, rest, rfl, hr⟩ := mem_listPaths lists 0 q h
  refine ⟨i, rest, by simp, hi, ?_⟩
  simpa [REntity.list, List.getD_eq_getElem?_getD, hi] using hr

theorem pathIn_of_mem : ∀ (q : List Nat) (ent : REntity), q ∈ ent.paths → PathIn ent q
  | [], ent, h => trivial
  | i :: q, ent, h => by
    obtain ⟨i', rest, hq, hi, hr⟩ := mem_paths ent _ h
    simp only [List.cons.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    refine ⟨hi, ?_⟩
    rcases hr with rfl | hr
    · trivial
    · exact pathIn_of_mem q _ hr

theorem mem_nestedPaths {lists : List (Nat × REntity)} {o : Nat} {q : List Nat}
    (h : o :: q ∈ nestedPaths lists) :
    o < lists.length ∧ q ≠ [] ∧ PathIn (lists.getD o default).2 q := by
  simp only [nestedPaths, List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨o', ho, p, hp, he⟩ := h
  simp only [List.cons.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨ho, ?_, pathIn_of_mem _ _ hp⟩
  obtain ⟨i, rest, rfl, _⟩ := mem_paths _ _ hp
  simp

/-- The value of a loop at path `q` below an entity of type `ent`, as the
outermost loop works it out per entity (`nestedItem` takes it apart). -/
def nestValue (ent : REntity) : List Nat → Expr → Expr
  | [], item => item
  | i :: q, item => .listMap (.field (.param 0) (ent.list i).1) (nestValue (ent.list i).2 q item)

theorem asNestMap_eq {e : Expr} {f : Nat} {inner : Expr} (h : asNestMap e = some (f, inner)) :
    e = .listMap (.field (.param 0) f) inner := by
  unfold asNestMap at h
  split at h
  · cases h; rfl
  · cases h

theorem nestedItem_eq : ∀ (q : List Nat) (ent : REntity) (v item : Expr),
    nestedItem ent q v = some item → v = nestValue ent q item
  | [], _, v, item, h => by simp [nestedItem] at h; simp [nestValue, h]
  | i :: q, ent, v, item, h => by
    unfold nestedItem at h
    split at h
    · rename_i f inner hv
      split at h
      · rename_i hf
        rw [asNestMap_eq hv, nestValue, ← nestedItem_eq q _ inner item h, hf]
      · cases h
    · cases h

theorem flatMap_single_fst {α : Type} (ps : List (Value × α)) :
    ps.flatMap (fun p => [p.1]) = ps.map Prod.fst := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [List.flatMap_cons, ih]

/-- In a list of entities each with its own parameters, one whose entity
is `x` gets the value that `pickEach` finds for `x`. -/
theorem pick_pairs (F : Value × List Value → Except Failure Value) :
    ∀ (ps : List (Value × List Value)) (xs : List Value), ps.mapM F = .ok xs →
      ∀ x, x ∈ ps.map Prod.fst → ∃ p, p ∈ ps ∧ p.1 = x ∧ F p = .ok (pickEach (ps.map Prod.fst) xs x)
  | [], _, _, x, hx => by simp at hx
  | p :: ps, xs, h, x, hx => by
    simp only [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨ys, hys, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [List.map_cons, pickEach]
    split
    · rename_i hs
      exact ⟨p, by simp, same_sound _ _ hs, hy⟩
    · rename_i hs
      have hne : x ≠ p.1 := by intro he; subst he; exact hs (same_refl _)
      have hx' : x ∈ ps.map Prod.fst := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h hne
        · exact h
      obtain ⟨q, hq, hq1, hq2⟩ := pick_pairs F ps ys hys x hx'
      exact ⟨q, List.mem_cons_of_mem _ hq, hq1, hq2⟩

theorem mapM_append_ok {α : Type} (F : α → Except Failure Value) :
    ∀ (as bs : List α) (xs ys : List Value), as.mapM F = .ok xs → bs.mapM F = .ok ys →
      (as ++ bs).mapM F = .ok (xs ++ ys)
  | [], _, xs, ys, ha, hb => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at ha; subst ha; simpa using hb
  | a :: as, bs, xs, ys, ha, hb => by
    simp only [List.mapM_cons] at ha
    obtain ⟨x, hx, ha⟩ := bind_ok ha
    obtain ⟨xs', hxs', ha⟩ := bind_ok ha
    simp only [pure, Except.pure, Except.ok.injEq] at ha
    subst ha
    simp [List.mapM_cons, hx, mapM_append_ok F as bs xs' ys hxs' hb, bind, Except.bind, pure,
      Except.pure]

/-- One map per item over its own list: the values of all the lists in
order, when each item's map gives one list of them. -/
theorem mapM_flatMap {α β : Type} (G : α → List β) (E : α → Except Failure Value)
    (F : β → Except Failure Value) :
    ∀ (ps : List α) (xs : List Value),
      (∀ p, p ∈ ps → ∀ out, E p = .ok out → ∃ ys, (G p).mapM F = .ok ys ∧ out = .list ys) →
      ps.mapM E = .ok xs → (ps.flatMap G).mapM F = .ok (xs.flatMap Value.items)
  | [], xs, _, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | p :: ps, xs, hE, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨out, hout, h⟩ := bind_ok h
    obtain ⟨outs, houts, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨ys, hys, rfl⟩ := hE p (by simp) out hout
    simp only [List.flatMap_cons, Value.items]
    exact mapM_append_ok F _ _ _ _ hys
      (mapM_flatMap G E F ps outs (fun q hq => hE q (List.mem_cons_of_mem p hq)) houts)

/-- §7.12.13, one rule at every depth: for entities each with its own
parameters (the `k` entities of the loops around it, then `PW`), the
values of the loop at path `q` below them, worked out per entity and
flattened `q.length` times, give each entity at that path the value of
`item` on it and the entities of the loops around it. -/
theorem pick_nest (call : Nat → List Value → Except Failure Value) (PW lk : List Value)
    (item : Expr) :
    ∀ (q : List Nat) (ent : REntity) (k : Nat) (ps : List (Value × List Value))
      (xs : List Value), PathIn ent q →
      (∀ p, p ∈ ps → (∃ c, p.2 = c ++ PW ∧ c.length = k) ∧
        ∀ q' v, v ∈ ent.under p.1 q' → v.toEnt.toValue = v) →
      ps.mapM (fun p => eval call (p.1 :: p.2) lk (nestValue ent q item)) = .ok xs →
      ∀ x, x ∈ ps.flatMap (fun p => ent.under p.1 q) →
      ∃ c, c.length = k + q.length ∧
        eval call (x :: (c ++ PW)) lk item =
          .ok (pickEach (ps.flatMap fun p => ent.under p.1 q) (flatN q.length xs) x)
  | [], ent, k, ps, xs, _, hps, h, x, hx => by
    have hfm : ps.flatMap (fun p => ent.under p.1 []) = ps.map Prod.fst := by
      simp only [REntity.under]
      exact flatMap_single_fst ps
    rw [hfm] at hx ⊢
    obtain ⟨p, hp, rfl, hv⟩ := pick_pairs _ ps xs h _ hx
    obtain ⟨⟨c, hc, hcl⟩, _⟩ := hps p hp
    refine ⟨c, by simpa using hcl, ?_⟩
    rw [← hc]
    exact hv
  | i :: q, ent, k, ps, xs, hpath, hps, h, x, hx => by
    obtain ⟨hi, hq⟩ := hpath
    let ps' := ps.flatMap fun p => (ent.itemsOf p.1.toEnt i).map fun u => (u, p.1 :: p.2)
    have hunder : ps.flatMap (fun p => ent.under p.1 (i :: q)) =
        ps'.flatMap (fun p => (ent.list i).2.under p.1 q) := by
      simp [ps', REntity.under, List.flatMap_assoc, List.flatMap_map]
    have hmap : ps'.mapM (fun p => eval call (p.1 :: p.2) lk (nestValue (ent.list i).2 q item)) =
        .ok (xs.flatMap Value.items) := by
      apply mapM_flatMap _ (fun p => eval call (p.1 :: p.2) lk (nestValue ent (i :: q) item)) _ ps xs
        _ h
      intro p hp out hout
      have hwf := (hps p hp).2 [] p.1 (by simp [REntity.under])
      generalize hT : p.1.toEnt = T at hwf
      obtain ⟨n, fs, ds⟩ := T
      simp only [nestValue, eval] at hout
      obtain ⟨lv, hlv, hout⟩ := bind_ok hout
      obtain ⟨ys, hys, hout⟩ := bind_ok hout
      simp only [pure, Except.pure, Except.ok.injEq] at hout
      subst hout
      rw [← hwf] at hlv
      simp only [eval, List.getElem?_cons_zero, Ent.toValue, ok_bind] at hlv
      refine ⟨ys, ?_, rfl⟩
      have hitems : ent.itemsOf ⟨n, fs, ds⟩ i = lv.items := by
        split at hlv
        · rename_i v hv
          simp only [pure, Except.pure, Except.ok.injEq] at hlv
          subst hlv
          simp [REntity.itemsOf, hi, Ent.items, List.getD_eq_getElem?_getD, hv]
        · cases hlv
      rw [List.mapM_map, hitems]
      exact hys
    rw [hunder] at hx ⊢
    have hps' : ∀ p, p ∈ ps' → (∃ c, p.2 = c ++ PW ∧ c.length = k + 1) ∧
        ∀ q' v, v ∈ (ent.list i).2.under p.1 q' → v.toEnt.toValue = v := by
      intro p' hp'
      simp only [ps', List.mem_flatMap, List.mem_map] at hp'
      obtain ⟨p, hp, u, hu, rfl⟩ := hp'
      obtain ⟨⟨c, hc, hcl⟩, hwf⟩ := hps p hp
      refine ⟨⟨p.1 :: c, by simp [hc], by simp [hcl]⟩, fun q' v hv => hwf (i :: q') v ?_⟩
      simp only [REntity.under, List.mem_flatMap]
      exact ⟨u, hu, hv⟩
    obtain ⟨c, hcl, hc⟩ := pick_nest call PW lk item q (ent.list i).2 (k + 1) ps'
      (xs.flatMap Value.items) hq hps' hmap x hx
    exact ⟨c, by simp at hcl ⊢; omega, hc⟩

theorem agreeBut_mid (pre rest : List Value) (a a' : Value) :
    AgreeBut pre.length (pre ++ a :: rest) (pre ++ a' :: rest) := by
  intro i hi
  rcases Nat.lt_or_ge i pre.length with h | h
  · rw [List.getElem?_append_left h, List.getElem?_append_left h]
  · rw [List.getElem?_append_right h, List.getElem?_append_right h]
    obtain ⟨j, rfl⟩ : ∃ j, i = pre.length + j := ⟨i - pre.length, by omega⟩
    rcases j with _ | j
    · omega
    · simp

/-- An expression that reads none of the parameters after `pre` in `c`
works out the same whatever they are. -/
theorem eval_skips_mid (call : Nat → List Value → Except Failure Value) (P L : List Value)
    (e : Expr) : ∀ (c c' pre : List Value), c.length = c'.length →
      (∀ j, pre.length ≤ j → j < pre.length + c.length → e.skips j = true) →
      eval call (pre ++ c ++ P) L e = eval call (pre ++ c' ++ P) L e
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp at h
  | a :: c, a' :: c', pre, hl, hs => by
    have h1 : eval call (pre ++ a :: c ++ P) L e = eval call (pre ++ a' :: c ++ P) L e := by
      simp only [List.append_assoc, List.cons_append]
      exact eval_skip call pre.length e _ _ L (agreeBut_mid pre (c ++ P) a a')
        (hs pre.length (by omega) (by simp))
    rw [h1]
    have h2 := eval_skips_mid call P L e c c' (pre ++ [a']) (by simpa using hl)
      (fun j hj hj' => hs j (by simp at hj; omega) (by simp at hj' ⊢; omega))
    simpa using h2

theorem skipsUpTo_skips {d : Nat} {e : Expr} (h : skipsUpTo d e = true) :
    ∀ j, 1 ≤ j → j ≤ d → e.skips j = true := by
  intro j h1 h2
  simp only [skipsUpTo, List.all_eq_true, List.mem_range] at h
  have := h (j - 1) (by omega)
  rwa [show j - 1 + 1 = j by omega] at this

/-- `standIns d e` works out what `e` does with `d` stand-ins in front of
the parameters. -/
theorem standIns_eval (call : Nat → List Value → Except Failure Value) (L : List Value)
    (e : Expr) (v : Value) : ∀ (d : Nat) (P : List Value),
      eval call (List.replicate d (.int 0) ++ P) L e = .ok v → eval call P L (standIns d e) = .ok v
  | 0, P, h => by simpa [standIns] using h
  | d + 1, P, h => by
    have h' : eval call (List.replicate d (.int 0) ++ (Value.int 0 :: P)) L e = .ok v := by
      rw [← h, List.replicate_succ', List.append_assoc]; rfl
    have ih := standIns_eval call L e v d (.int 0 :: P) h'
    simp only [standIns, eval, evalAll, ih, bind, Except.bind, pure, Except.pure, Value.items,
      List.mapM_cons, List.mapM_nil]
    rfl

theorem loopValue_path {r : RAggregate} {a : AggVal} {l o : Nat} {q : List Nat}
    (hl : r.lists.length ≤ l) (h : r.nested[l - r.lists.length]? = some (o :: q)) (xs v : Value) :
    r.loopValue a l xs v = pickEach (r.pathItems a (o :: q)) (flatN q.length xs.items) v := by
  simp [RAggregate.loopValue, RAggregate.loopItems, RAggregate.loopDepth, Nat.not_lt.mpr hl, h]

/-- What the step reads for a value of a loop nested at any depth
(`ECtx.nestedExpr`) is the value the run worked out for the entity before
the step. -/
theorem nestedOk (fr : EFrame) (hfr : fr.Ok) (L U : List Value) (l p : Nat) (e : Expr)
    (hx : fr.c.nestedExpr l p = some e)
    (hL : ∀ i, i < p - fr.c.n → L[i]? = some (fr.F.getD i .none)) :
    eval fr.call (fr.P0 ++ U) L e = .ok (fr.r.loopValue fr.a l (Run.arg fr.A p) fr.x0.toValue) := by
  unfold ECtx.nestedExpr at hx
  split at hx
  · rename_i o q hpath
    split at hx
    · rename_i hc
      obtain ⟨hq, rfl, hll, hnest, hnp⟩ := hc
      split at hx
      · rename_i v hlook
        split at hx
        · rename_i item hitem
          split at hx
          · rename_i hskip
            cases hx
            have hhead : fr.c.path.head? = some fr.c.vList := by rw [hpath]; rfl
            obtain ⟨lk, xs, hlk, hlkF, hmap, hFk⟩ := hfr.each hhead (p - fr.c.n) _ hlook
            have harg : Run.arg fr.A p = .list xs := by rw [hfr.slot p hnp, hFk]
            have hlen : fr.c.aLists.length = fr.r.lists.length := by rw [hfr.aLists]; simp
            have hnest' : fr.r.nested[l - fr.r.lists.length]? = some (fr.c.vList :: q) := by
              rw [← hlen]; unfold RAggregate.nested; rw [← hfr.aRoot]; exact hnest
            rw [hlen] at hll
            obtain ⟨_, _, hin⟩ := mem_nestedPaths (List.mem_of_getElem? hnest')
            rw [hfr.aRoot] at hitem
            have hv := nestedItem_eq q _ v item hitem
            subst hv
            -- The value per entity of the outermost loop, as pairs.
            let ps := (fr.r.entities fr.a fr.c.vList).map fun w => (w, fr.PW)
            have hmap' : ps.mapM (fun p => eval fr.call (p.1 :: p.2) lk
                (nestValue (fr.r.lists.getD fr.c.vList default).2 q item)) = .ok xs := by
              simp only [ps, List.mapM_map]
              exact hmap
            have hitems : ps.flatMap (fun p => (fr.r.lists.getD fr.c.vList default).2.under p.1 q) =
                fr.r.pathItems fr.a (fr.c.vList :: q) := by
              simp [ps, RAggregate.pathItems, RAggregate.entity, List.flatMap_map]
            have hx0 : fr.x0.toValue ∈ ps.flatMap
                (fun p => (fr.r.lists.getD fr.c.vList default).2.under p.1 q) := by
              rw [hitems]; exact hfr.nested _ _ hpath hq
            obtain ⟨c, hcl, hc⟩ := pick_nest fr.call fr.PW lk item q _ 0 ps xs hin
              (fun p hp => by
                simp only [ps, List.mem_map] at hp
                obtain ⟨w, hw, rfl⟩ := hp
                exact ⟨⟨[], by simp, rfl⟩, fun q' u hu => hfr.under _ w q' u hw hu⟩)
              hmap' _ hx0
            rw [hitems] at hc
            rw [harg, loopValue_path hll hnest']
            simp only [Value.items]
            generalize pickEach _ _ _ = V at hc ⊢
            have hholds : Holds lk L := by
              intro j w hj
              have hjl : j < lk.length := (List.getElem?_eq_some_iff.mp hj).1
              rw [hL j (by omega), hlkF j w hj]
            obtain ⟨more, hmore⟩ := hfr.pw
            have h1 : eval fr.call (fr.x0.toValue :: (c ++ (fr.P0 ++ U))) L item = .ok V := by
              apply eval_mono fr.call item _ _ lk L V _ hholds hc
              rw [hmore, List.append_assoc]
              intro j w hj
              rcases j with _ | j
              · exact hj
              · simp only [List.getElem?_cons_succ] at hj ⊢
                rw [← List.append_assoc]
                exact Holds.prefix (c ++ fr.PW) (more ++ U) j w hj
            have hcl' : c.length = q.length := by omega
            have h2 : eval fr.call (fr.x0.toValue :: (List.replicate q.length (.int 0) ++
                (fr.P0 ++ U))) L item = .ok V := by
              rw [← h1]
              have := eval_skips_mid fr.call (fr.P0 ++ U) L item (List.replicate q.length (.int 0)) c
                [fr.x0.toValue] (by simp [hcl']) (fun j hj hj' => skipsUpTo_skips hskip j
                  (by simpa using hj) (by simp at hj'; omega))
              simpa using this
            have h3 := eachValue_eval fr.call
              { fr.c with whole := q.length + fr.c.whole, fields0 := q.length + fr.c.fields0 }
              (List.replicate q.length (.int 0) ++ (fr.P0 ++ U)) L fr.x0 item V
              (by
                show (List.replicate q.length (Value.int 0) ++ (fr.P0 ++ U))[q.length + fr.c.whole]? = _
                rw [List.getElem?_append_right (by simp), List.length_replicate,
                  Nat.add_sub_cancel_left]
                exact prefix_get _ _ _ _ hfr.whole)
              (fun j hj => by
                show (List.replicate q.length (Value.int 0) ++ (fr.P0 ++ U))[q.length + fr.c.fields0 + j]? = _
                rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
                  show q.length + fr.c.fields0 + j - q.length = fr.c.fields0 + j by omega]
                exact prefix_get _ _ _ _ (hfr.efield j hj)) hfr.x0len h2
            unfold ECtx.eachNested
            exact standIns_eval fr.call L _ V q.length (fr.P0 ++ U) h3
          · cases hx
        · cases hx
      · cases hx
    · cases hx
  · cases hx

/-- What the step reads for a condition on data (§7.56) is the value the
run worked out for the entity before the step (`Entia.Run.atomOf`). -/
theorem dataOk_each (fr : EFrame) (hfr : fr.Ok) (line : Bool) (ent : REntity) (Bd E : Ent)
    (next : Nat) (hnext : next ≤ fr.c.ok) (L lets : List Value) (hinv : EInv fr lets E L)
    (hF : ∀ j, j < next → fr.F.getD j .none = lets.getD j .none)
    (hB : line = true → Bd = fr.x0) (U : List Value) :
    ∀ l p e, fr.c.dataRead line l p = some e →
      fr.c.n ≤ p → p - fr.c.n < next →
      ∃ v, eval fr.call (fr.P0 ++ U) L e = .ok v ∧
        atomOf fr.r fr.a fr.A ent Bd (.data l p) = Value.eq v (.bool true) := by
  intro l p x hx _ hfitp
  unfold ECtx.dataRead at hx
  split at hx
  · rename_i hc
    obtain ⟨hl, hpath, rfl, hnp⟩ := hc
    obtain rfl := hB hl
    simp only [Option.map_eq_some_iff] at hx
    obtain ⟨e, hlook, rfl⟩ := hx
    obtain ⟨lk, xs, hlk, hlkF, hmap, hFk⟩ := hfr.each (by rw [hpath]; rfl) (p - fr.c.n) e hlook
    have harg : Run.arg fr.A p = .list xs := by rw [hfr.slot p hnp, hFk]
    have hmem := hfr.top fr.c.vList hpath
    have hpick := pickEach_mapM _ _ xs hmap _ hmem
    have hholds : Holds lk L := by
      intro i v hi
      have hil : i < lk.length := (List.getElem?_eq_some_iff.mp hi).1
      rw [hinv.sync i (by omega), ← hF i (by omega), hlkF i v hi]
    refine ⟨pickEach (fr.r.entities fr.a fr.c.vList) xs fr.x0.toValue, ?_, ?_⟩
    · apply eachValue_eval fr.call fr.c _ L fr.x0 e _
        (prefix_get _ _ _ _ hfr.whole)
        (fun j hj => prefix_get _ _ _ _ (hfr.efield j hj)) hfr.x0len
      obtain ⟨more, hmore⟩ := hfr.pw
      apply eval_mono fr.call e _ _ lk L _ _ hholds hpick
      rw [hmore, List.append_assoc]
      exact (Holds.prefix fr.PW (more ++ U)).cons _
    · rw [eq_true_atom]
      simp only [atomOf, loopValue_list (lt_of_mem_entities hmem), harg, Value.items]
      generalize pickEach _ _ _ = v
      cases v <;> rfl
  · split at hx
    · rename_i _ hl
      obtain rfl := hB hl
      refine ⟨_, nestedOk fr hfr L U l p x hx (fun i hi => ?_), ?_⟩
      · rw [hinv.sync i (by omega), ← hF i (by omega)]
      · rw [eq_true_atom]
        simp only [atomOf]
        generalize fr.r.loopValue _ _ _ _ = v
        cases v <;> rfl
    · cases hx

/-! ## Statements of the step and the run side by side -/

/-- What a member leaves is what its statements leave; when the member
changes nothing the step says, the slots from `ok` on stay. -/
def SimE (fr : EFrame) (out : List SStmt × List Ty × Bool) (u : List Ty)
    (U0 L lets : List Value) (E' : Ent) : Prop :=
  ∃ ks U1 L', out.2.1 = u ++ ks ∧ TKinds fr.TV ks U1 ∧
    (∀ U2, runSs fr.evalI (fr.P0 ++ (U0 ++ U1 ++ U2)) L out.1 = some L') ∧
    EInv fr lets E' L' ∧ (out.2.2 = false → ∀ j, fr.c.ok ≤ j → L'[j]? = L[j]?)

/-- Nothing: no statements. -/
theorem SimE.nil {fr : EFrame} {u : List Ty} {U0 L lets : List Value} {E : Ent}
    (h : EInv fr lets E L) : SimE fr ([], u, false) u U0 L lets E :=
  ⟨[], [], L, by simp, .nil, fun _ => by simp [runSs], h, fun _ _ _ => rfl⟩

/-- One after the other. -/
theorem SimE.seq {fr : EFrame} {u : List Ty} {U0 L lets1 lets2 : List Value}
    {E1 E2 : Ent} {o1 : List SStmt × List Ty × Bool}
    (hU0 : U0.length = u.length)
    (h1 : SimE fr o1 u U0 L lets1 E1)
    (o2 : List Ty → List SStmt × List Ty × Bool)
    (h2 : ∀ (U0' L1 : List Value), U0'.length = o1.2.1.length → EInv fr lets1 E1 L1 →
      SimE fr (o2 o1.2.1) o1.2.1 U0' L1 lets2 E2) :
    SimE fr (o1.1 ++ (o2 o1.2.1).1, (o2 o1.2.1).2.1, o1.2.2 || (o2 o1.2.1).2.2) u U0 L lets2 E2 := by
  obtain ⟨ks1, U1, L1, hk1, hkinds1, hrun1, hinv1, hsame1⟩ := h1
  have hlen : (U0 ++ U1).length = o1.2.1.length := by
    rw [hk1]; simp [hU0, hkinds1.length]
  obtain ⟨ks2, U1', L2, hk2, hkinds2, hrun2, hinv2, hsame2⟩ := h2 (U0 ++ U1) L1 hlen hinv1
  refine ⟨ks1 ++ ks2, U1 ++ U1', L2, by rw [hk2, hk1, List.append_assoc],
    hkinds1.append hkinds2, ?_, hinv2, ?_⟩
  · intro U2
    have a1 := hrun1 (U1' ++ U2)
    have a2 := hrun2 U2
    simp only [List.append_assoc] at a1 a2 ⊢
    rw [runSs_append, a1]
    exact a2
  · intro hc j hj
    simp only [Bool.or_eq_false_iff] at hc
    rw [hsame2 hc.2 j hj, hsame1 hc.1 j hj]

/-- An `if` of the step: the branch the run takes is the one the
statements take; the unknown parameters of the other are any values. -/
theorem simE_if (fr : EFrame) (hfr : fr.Ok) (e : Expr) (u u1 ks0 : List Ty)
    (U0 Ve L lets' : List Value) (E' : Ent) (hU0 : U0.length = u.length)
    (hu1 : u1 = u ++ ks0) (hK0 : TKinds fr.TV ks0 Ve) (b : Bool)
    (heval : ∀ U2, fr.evalI (fr.P0 ++ (U0 ++ Ve ++ U2)) L e = some (.bool b))
    (thn els : List Ty → List SStmt × List Ty × Bool)
    (hthn : ∀ u, ∃ ks, (thn u).2.1 = u ++ ks ∧ ∀ t, t ∈ ks → okTy fr.c t)
    (hels : ∀ u, ∃ ks, (els u).2.1 = u ++ ks ∧ ∀ t, t ∈ ks → okTy fr.c t)
    (hT : b = true → ∀ U0', U0'.length = u1.length → SimE fr (thn u1) u1 U0' L lets' E')
    (hE : b = false → ∀ U0', U0'.length = (thn u1).2.1.length →
      SimE fr (els (thn u1).2.1) (thn u1).2.1 U0' L lets' E') :
    SimE fr ([.ifS e (thn u1).1 (els (thn u1).2.1).1], (els (thn u1).2.1).2.1,
      (thn u1).2.2 || (els (thn u1).2.1).2.2) u U0 L lets' E' := by
  have hlen0 : (U0 ++ Ve).length = u1.length := by simp [hu1, hU0, hK0.length]
  cases b with
  | true =>
    obtain ⟨ks1, U1, L', hk1, hK1, hrun1, hinv1, hsame1⟩ := hT rfl (U0 ++ Ve) hlen0
    obtain ⟨ks2, hk2, hk2'⟩ := hels (thn u1).2.1
    obtain ⟨V2, hV2⟩ := tkinds_exist fr hfr ks2 hk2'
    refine ⟨ks0 ++ ks1 ++ ks2, Ve ++ U1 ++ V2, L', ?_, (hK0.append hK1).append hV2, ?_, hinv1, ?_⟩
    · simp only
      rw [hk2, hk1, hu1]; simp
    · intro U2
      have h := heval (U1 ++ V2 ++ U2)
      have r1 := hrun1 (V2 ++ U2)
      simp only [List.append_assoc] at h r1 ⊢
      rw [runS_if _ _ _ _ _ _ true h]
      simpa using r1
    · intro hc
      simp only [Bool.or_eq_false_iff] at hc
      exact hsame1 hc.1
  | false =>
    obtain ⟨ks1, hk1, hk1'⟩ := hthn u1
    obtain ⟨V1, hV1⟩ := tkinds_exist fr hfr ks1 hk1'
    have hlen1 : (U0 ++ Ve ++ V1).length = (thn u1).2.1.length := by
      rw [hk1]; simp [hu1, hU0, hK0.length, hV1.length]
    obtain ⟨ks2, U2', L', hk2, hK2, hrun2, hinv2, hsame2⟩ := hE rfl (U0 ++ Ve ++ V1) hlen1
    refine ⟨ks0 ++ ks1 ++ ks2, Ve ++ V1 ++ U2', L', ?_, (hK0.append hV1).append hK2, ?_, hinv2, ?_⟩
    · simp only at hk2 ⊢
      rw [hk2, hk1, hu1]; simp
    · intro U2
      have h := heval (V1 ++ U2' ++ U2)
      have r2 := hrun2 U2
      simp only [List.append_assoc] at h r2 ⊢
      rw [runS_if _ _ _ _ _ _ false h]
      simpa using r2
    · intro hc
      simp only [Bool.or_eq_false_iff] at hc
      exact hsame2 hc.2

/-! ## Members whose statements set one slot -/

theorem EInv.setOk {fr : EFrame} {lets : List Value} {E : Ent} {L : List Value}
    (h : EInv fr lets E L) : EInv fr lets E (setSlot L fr.c.ok (.bool true)) := by
  obtain ⟨hlen, hval, hother⟩ := setSlot_in L fr.c.ok (.bool true) (by have := h.len; omega)
  refine ⟨h.letsLen, ?_, by rw [hlen, h.len], hval, ?_, ?_, h.flen, h.dlen⟩
  · intro j hj
    rw [hother _ (by omega)]; exact h.sync j hj
  · intro f hf
    rw [hother _ (by unfold ECtx.fieldSlot; omega)]; exact h.field f hf
  · intro i hi
    rw [hother _ (by unfold ECtx.tagSlot; omega)]; exact h.tag i hi

theorem ent_set_frame (x : Ent) (f : Nat) (v : Value) :
    ∀ g, g ≠ f → (x.fields.set f v).getD g .none = x.fields.getD g .none := by
  intro g hg
  have : ¬ f = g := fun h => hg h.symm
  simp [List.getD_eq_getElem?_getD, this]

/-- A field set to what the step does not say: its slot gets what the field
is after the action. -/
theorem sim_unknownE (fr : EFrame) (hfr : fr.Ok) (f : Nat) (hf : f < fr.c.fields.length)
    (u : List Ty) (U0 : List Value) (hU0 : U0.length = u.length) (lets : List Value)
    (E E' : Ent) (L : List Value) (hinv : EInv fr lets E L)
    (hdims : E'.dims = E.dims) (hflen : E'.fields.length = E.fields.length)
    (hsame : ∀ g, g ≠ f → E'.fields.getD g .none = E.fields.getD g .none) :
    SimE fr ((fr.c.unknownField f u).1, (fr.c.unknownField f u).2, true) u U0 L lets E' := by
  refine ⟨[fr.c.fields.getD f .bool], [fr.xf.fields.getD f .none], _, rfl,
    .cons (hfr.tvf f hf) .nil, ?_, hinv.setField f hf _ (.inr rfl) hdims hflen hsame,
    fun h => by cases h⟩
  intro U2
  have : fr.evalI (fr.P0 ++ (U0 ++ [fr.xf.fields.getD f .none] ++ U2)) L
      (.param (fr.c.unknown0 + u.length)) = some (fr.xf.fields.getD f .none) := by
    apply hfr.param
    rw [← hfr.plen, unknown_get _ _ _ _ _ _ rfl hU0]
    simp
  show runSs fr.evalI _ L [.letS (fr.c.fieldSlot f) (.param (fr.c.unknown0 + u.length))] = _
  rw [runSs_let _ _ _ _ _ _ _ this]
  rfl

/-- A field set to a value the step says. -/
theorem sim_knownE (fr : EFrame) (f : Nat) (hf : f < fr.c.fields.length)
    (u : List Ty) (U0 : List Value) (lets : List Value) (E E' : Ent) (L : List Value)
    (hinv : EInv fr lets E L) (e : Expr)
    (he : ∀ U, fr.evalI (fr.P0 ++ U) L e = some (E'.fields.getD f .none))
    (hdims : E'.dims = E.dims) (hflen : E'.fields.length = E.fields.length)
    (hsame : ∀ g, g ≠ f → E'.fields.getD g .none = E.fields.getD g .none) :
    SimE fr ([.letS (fr.c.fieldSlot f) e], u, true) u U0 L lets E' := by
  refine ⟨[], [], _, by simp, .nil, ?_, hinv.setField f hf _ (.inl rfl) hdims hflen hsame,
    fun h => by cases h⟩
  intro U2
  show runSs fr.evalI _ L [.letS (fr.c.fieldSlot f) e] = _
  rw [runSs_let _ _ _ _ _ _ _ (he _)]
  rfl

/-- `field := v` on the entity the step follows. -/
theorem sim_value (fr : EFrame) (hfr : fr.Ok) (ac : Ctx) (hacn : ac.n = fr.c.n) (next : Nat)
    (hnext : next ≤ fr.c.ok) (lets : List Value)
    (hF : ∀ j, j < next → fr.F.getD j .none = lets.getD j .none)
    (f : Nat) (hf : f < fr.c.fields.length) (v : Val) (hv : valFits ac next v = true)
    (old : Value) (u : List Ty) (U0 L : List Value) (hU0 : U0.length = u.length) (E : Ent)
    (hinv : EInv fr lets E L) :
    SimE fr ((fr.c.value f v u).1, (fr.c.value f v u).2, true) u U0 L lets
      { E with fields := E.fields.set f (v.eval fr.A old) } := by
  have hflen : f < E.fields.length := by rw [hinv.flen]; exact hf
  have hlen : (E.fields.set f (v.eval fr.A old)).length = E.fields.length := List.length_set ..
  have hget : (E.fields.set f (v.eval fr.A old)).getD f .none = v.eval fr.A old := by
    simp [List.getD_eq_getElem?_getD, hflen]
  cases v with
  | param p =>
    simp only [ECtx.value]
    apply sim_knownE fr f hf u U0 lets E { E with fields := E.fields.set f (Val.eval fr.A old (.param p)) } L hinv _ _ rfl hlen (ent_set_frame E f _)
    intro U
    rw [hget]
    simp only [valFits, Bool.or_eq_true, decide_eq_true_eq, hacn] at hv
    by_cases hpn : p < fr.c.n
    · simp only [hpn, ↓reduceIte, Val.eval]
      exact hfr.param _ _ _ _ (prefix_get _ _ _ _ (hfr.arg p hpn))
    · simp only [hpn, ↓reduceIte, Val.eval]
      apply hfr.letVal
      rw [hinv.sync _ (by omega), hfr.slot p (by omega), hF _ (by omega)]
  | some p =>
    simp only [ECtx.value]
    apply sim_knownE fr f hf u U0 lets E { E with fields := E.fields.set f (Val.eval fr.A old (.some p)) } L hinv _ _ rfl hlen (ent_set_frame E f _)
    intro U
    rw [hget]
    simp only [valFits, decide_eq_true_eq, hacn] at hv
    apply hfr.agrees.same
    have := prefix_get _ U _ _ (hfr.arg p hv)
    simp [eval, Val.eval, this, bind, Except.bind, pure, Except.pure]
  | appended p =>
    exact sim_unknownE fr hfr f hf u U0 hU0 lets E _ L hinv rfl hlen (ent_set_frame E f _)
  | removed p =>
    exact sim_unknownE fr hfr f hf u U0 hU0 lets E _ L hinv rfl hlen (ent_set_frame E f _)

theorem isAny_evalI (fr : EFrame) (hfr : fr.Ok) (d : Nat) (hd : d < fr.eDims) (ss : List Nat)
    (U L : List Value) :
    fr.evalI (fr.P0 ++ U) L (isAny (fr.c.eTag d) ss) =
      some (.bool (ss.contains (stateOf fr.x0.dims d))) := by
  apply hfr.agrees.same
  apply isAny_eval
  simp [ECtx.eTag, eval, prefix_get _ _ _ _ (hfr.etag d hd)]

/-- A move of the entity reached by `for each`: a filter. -/
theorem sim_moveEach (fr : EFrame) (hfr : fr.Ok) (d : Nat) (hd : d < fr.eDims) (ss : List Nat)
    (t : Nat) (u : List Ty) (U0 L lets : List Value) (E E' : Ent) (hinv : EInv fr lets E L)
    (hE' : (ss.contains (stateOf fr.x0.dims d) = true ∧ E'.fields = E.fields ∧
        E'.dims.length = E.dims.length ∧ stateOf E'.dims d = t ∧
        ∀ i, i ≠ d → stateOf E'.dims i = stateOf E.dims i) ∨
      (ss.contains (stateOf fr.x0.dims d) = false ∧ E' = E)) :
    SimE fr (fr.c.move true d ss t, u, true) u U0 L lets E' := by
  rcases hE' with ⟨hc, hfields, hdlen, ht, hsame⟩ | ⟨hc, rfl⟩
  · refine ⟨[], [], setSlot L (fr.c.tagSlot d) (.int (stateOf E'.dims d)), by simp, .nil, ?_,
      hinv.setTag d hd hfields hdlen hsame, fun h => by cases h⟩
    intro U2
    simp only [ECtx.move, ↓reduceIte, List.append_nil]
    rw [runS_if _ _ _ _ _ _ _ (isAny_evalI fr hfr d hd ss _ L), hc, ht]
    simp only [↓reduceIte]
    rw [runSs_let _ _ _ _ _ _ _ (hfr.agrees.same (v := .int t) (by simp [eval]))]
    rfl
  · refine ⟨[], [], L, by simp, .nil, ?_, hinv, fun h => by cases h⟩
    intro U2
    simp only [ECtx.move, ↓reduceIte, List.append_nil]
    rw [runS_if _ _ _ _ _ _ _ (isAny_evalI fr hfr d hd ss _ L), hc]
    simp [runSs]

/-- A move of the entity by identity: its source holds, or the action fails. -/
theorem sim_moveKey (fr : EFrame) (hfr : fr.Ok) (d : Nat) (hd : d < fr.eDims) (ss : List Nat)
    (t : Nat) (u : List Ty) (U0 L lets : List Value) (E E' : Ent) (hinv : EInv fr lets E L)
    (hc : ss.contains (stateOf fr.x0.dims d) = true) (hfields : E'.fields = E.fields)
    (hdlen : E'.dims.length = E.dims.length) (ht : stateOf E'.dims d = t)
    (hsame : ∀ i, i ≠ d → stateOf E'.dims i = stateOf E.dims i) :
    SimE fr (fr.c.move false d ss t, u, true) u U0 L lets E' := by
  refine ⟨[], [], setSlot (setSlot L fr.c.ok (.bool true)) (fr.c.tagSlot d)
      (.int (stateOf E'.dims d)), by simp, .nil, ?_,
      hinv.setOk.setTag d hd hfields hdlen hsame, fun h => by cases h⟩
  intro U2
  simp only [ECtx.move, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  rw [ht]
  have h2 : eval fr.call (fr.P0 ++ (U0 ++ U2)) L (isAny (fr.c.eTag d) ss) = .ok (.bool true) := by
    rw [← hc]
    apply isAny_eval
    simp [ECtx.eTag, eval, prefix_get _ _ _ _ (hfr.etag d hd)]
  have h1 : fr.evalI (fr.P0 ++ (U0 ++ U2)) L (.and (.letVal fr.c.ok)
      (isAny (fr.c.eTag d) ss)) = some (.bool true) := by
    apply hfr.agrees.same
    simp [eval, hinv.ok, h2, bind, Except.bind, pure, Except.pure]
  rw [runSs_let _ _ _ _ _ _ _ h1,
    runSs_let _ _ _ _ _ _ _ (hfr.agrees.same (v := .int t) (by simp [eval]))]
  rfl

/-! ## How the action uses the lists on the way -/

theorem oneUse_cases : ∀ L : List LUse, oneUse L = true →
    ((∀ x, x ∈ L → x = .whole) ∧ L.length ≤ 1) ∨ ((∀ x, x ∈ L → x = .each) ∧ L.length ≤ 1) ∨
      ∃ k, ∀ x, x ∈ L → x = .key k
  | [], _ => .inl ⟨by simp, by simp⟩
  | [.whole], _ => .inl ⟨by simp, by simp⟩
  | [.each], _ => .inr (.inl ⟨by simp, by simp⟩)
  | .key k :: rest, h => by
    simp only [oneUse, List.all_eq_true, beq_iff_eq] at h
    refine .inr (.inr ⟨k, ?_⟩)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact h x hx
  | .whole :: _ :: _, h => by simp [oneUse] at h
  | .each :: _ :: _, h => by simp [oneUse] at h

theorem mem_usesAt {us : List (Nat × LUse)} {j : Nat} {x : LUse} (h : (j, x) ∈ us) :
    x ∈ usesAt us j := by
  simp only [usesAt, List.mem_filterMap]
  exact ⟨(j, x), h, by simp⟩

theorem key_eq {us : List (Nat × LUse)} {j k k' : Nat} (hone : oneUse (usesAt us j) = true)
    (h1 : (j, LUse.key k) ∈ us) (h2 : (j, LUse.key k') ∈ us) : k = k' := by
  rcases oneUse_cases _ hone with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨k0, ha⟩
  · cases ha _ (mem_usesAt h1)
  · cases ha _ (mem_usesAt h1)
  · have e1 := ha _ (mem_usesAt h1)
    have e2 := ha _ (mem_usesAt h2)
    simp only [LUse.key.injEq] at e1 e2
    omega

theorem key_each {us : List (Nat × LUse)} {j k : Nat} (hone : oneUse (usesAt us j) = true)
    (h1 : (j, LUse.key k) ∈ us) (h2 : (j, LUse.each) ∈ us) : False := by
  rcases oneUse_cases _ hone with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨k0, ha⟩
  · cases ha _ (mem_usesAt h1)
  · cases ha _ (mem_usesAt h1)
  · cases ha _ (mem_usesAt h2)

theorem whole_other {us : List (Nat × LUse)} {j : Nat} (hone : oneUse (usesAt us j) = true)
    (h1 : (j, LUse.whole) ∈ us) (h2 : (∃ k, (j, LUse.key k) ∈ us) ∨ (j, LUse.each) ∈ us) :
    False := by
  rcases oneUse_cases _ hone with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨k0, ha⟩
  · rcases h2 with ⟨k, h2⟩ | h2 <;> cases ha _ (mem_usesAt h2)
  · cases ha _ (mem_usesAt h1)
  · cases ha _ (mem_usesAt h1)

/-- A list used by `for each` is used by no other member. -/
theorem each_alone {us xs ys : List (Nat × LUse)} {j : Nat} (hone : oneUse (usesAt us j) = true)
    (hsub : (xs ++ ys).Sublist us) (h : (j, LUse.each) ∈ ys) : ∀ y, y ∈ xs → y.1 ≠ j := by
  intro y hy hyj
  have hs : (usesAt (xs ++ ys) j).Sublist (usesAt us j) := hsub.filterMap _
  have hy' : (j, y.2) ∈ xs := by rw [← hyj]; exact hy
  have h1 := mem_usesAt hy'
  have h2 := mem_usesAt h
  have happ : usesAt (xs ++ ys) j = usesAt xs j ++ usesAt ys j := by
    simp [usesAt, List.filterMap_append]
  rcases oneUse_cases _ hone with ⟨ha, _⟩ | ⟨ha, hl⟩ | ⟨k0, ha⟩
  · cases ha _ (hs.subset (by rw [happ]; exact List.mem_append_right _ h2))
  · have hlen := hs.length_le
    rw [happ, List.length_append] at hlen
    have := List.length_pos_of_mem h1
    have := List.length_pos_of_mem h2
    omega
  · cases ha _ (hs.subset (by rw [happ]; exact List.mem_append_right _ h2))

/-! ## Where a member runs -/

/-- What holds of the whole run while the step of one entity is compared
with it: how the step's context and the uses' context agree, and the
uses the audit allows (`pathFits`). -/
structure SOk (fr : EFrame) (us : List (Nat × LUse)) (uc : UCtx) (ac : Ctx)
    (elists : List (Nat × REntity)) : Prop where
  path : uc.path = fr.c.path
  n : uc.n = fr.c.n
  acn : ac.n = fr.c.n
  eF : uc.eF = fr.c.fields.length
  eDims : uc.eDims = fr.eDims
  aDims : uc.aDims = fr.r.dims.length
  clists : fr.c.lists = elists.map (·.1)
  alists : ac.lists = fr.r.lists.map (·.1)
  aflen : ac.fields.length = fr.a.fields.length
  inF : ∀ p, p ∈ elists → p.1 < fr.c.fields.length
  one : ∀ j, j < uc.path.length → oneUse (usesAt us j) = true

/-- What holds where a member runs `dep` lists down the way: `ls` are the
owned lists there, `q` the rest of the way, `ch` the positions on it of
the entity the step follows, `Bd` what is there before the action, `Cd`
what is there now, and `E` the entity now. -/
structure Here (fr : EFrame) (us : List (Nat × LUse)) (uc : UCtx)
    (elists : List (Nat × REntity)) (dep : Nat) (ls : List (Nat × REntity))
    (q ch : List Nat) (Bd Cd E : Ent) : Prop where
  kctx : KCtx (fun _ => True) fr.A uc dep ls q Bd
  hdep : dep + q.length = uc.path.length
  lists : entLists ls q = elists
  sel : SelFrom us fr.A dep ls Bd q ch
  before : entAt ls Bd q ch = some fr.x0
  now : entAt ls Cd q ch = some E

theorem Here.nil {fr : EFrame} {us : List (Nat × LUse)} {uc : UCtx}
    {elists : List (Nat × REntity)} {dep : Nat} {ls : List (Nat × REntity)} {ch : List Nat}
    {Bd Cd E : Ent} (h : Here fr us uc elists dep ls [] ch Bd Cd E) :
    ch = [] ∧ Bd = fr.x0 ∧ Cd = E ∧ ls = elists ∧ dep = uc.path.length ∧
      ∀ l, uc.inRange dep l = true → l < ls.length := by
  have hch : ch = [] := by
    have := h.sel
    cases ch with
    | nil => rfl
    | cons _ _ => simp [SelFrom] at this
  subst hch
  have hb := h.before
  have hn := h.now
  simp only [entAt, Option.some.injEq] at hb hn
  have hdep : dep = uc.path.length := by have := h.hdep; simpa using this
  refine ⟨rfl, hb, hn, by simpa [entLists] using h.lists, hdep, ?_⟩
  intro l hr
  have hc := congrArg (·[0]?) h.kctx.counts
  simp [List.getElem?_drop, pathCounts] at hc
  have hc' : uc.counts.getD dep 0 = ls.length := by simp [List.getD_eq_getElem?_getD, hc]
  simp only [UCtx.inRange, hc', Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at hr
  omega

theorem Here.cons {fr : EFrame} {us : List (Nat × LUse)} {uc : UCtx}
    {elists : List (Nat × REntity)} {dep : Nat} {ls : List (Nat × REntity)} {l0 : Nat}
    {q ch : List Nat} {Bd Cd E : Ent} (h : Here fr us uc elists dep ls (l0 :: q) ch Bd Cd E) :
    ∃ i0 ch' f0 e0 v w, ch = i0 :: ch' ∧ ls[l0]? = some (f0, e0) ∧
      (Bd.items f0)[i0]? = some v ∧ (Cd.items f0)[i0]? = some w ∧
      ((∃ k, (dep, LUse.key k) ∈ us ∧ findKey e0 (Bd.items f0) (Run.arg fr.A k) = some i0) ∨
        (dep, LUse.each) ∈ us) ∧
      dep < uc.path.length ∧ uc.path[dep]? = some l0 ∧
      Here fr us uc elists (dep + 1) e0.lists q ch' v.toEnt w.toEnt E ∧
      entAt e0.lists v.toEnt q ch' = some fr.x0 := by
  have hsel := h.sel
  cases ch with
  | nil => simp [SelFrom] at hsel
  | cons i0 ch' =>
    obtain ⟨f0, e0, v, hl0, hv, how, hsel'⟩ := hsel
    have hn := h.now
    rw [entAt_cons _ _ _ _ _ _ f0 e0 hl0] at hn
    split at hn
    · rename_i w hw
      have hb := h.before
      rw [entAt_cons _ _ _ _ _ _ f0 e0 hl0, hv] at hb
      have hlt : dep < uc.path.length := by have := h.hdep; simp at this; omega
      have hget : uc.path[dep]? = some l0 := by
        have := congrArg (·[0]?) h.kctx.path
        simpa [List.getElem?_drop] using this
      refine ⟨i0, ch', f0, e0, v, w, rfl, hl0, hv, hw, how, hlt, hget, ?_, hb⟩
      exact {
        kctx := h.kctx.child (fun _ => True) fr.A uc hl0 hv
        hdep := by have := h.hdep; simp at this; omega
        lists := by
          have := h.lists
          simpa [entLists, List.getD_eq_getElem?_getD, hl0] using this
        sel := hsel'
        before := hb
        now := hn }
    · cases hn

/-- The child where `for each` runs: the entity before the action. -/
theorem Here.fresh {fr : EFrame} {us : List (Nat × LUse)} {uc : UCtx}
    {elists : List (Nat × REntity)} {dep : Nat} {ls : List (Nat × REntity)} {q ch : List Nat}
    {Bd Cd E : Ent} (h : Here fr us uc elists dep ls q ch Bd Cd E) :
    Here fr us uc elists dep ls q ch Bd Bd fr.x0 :=
  { h with now := h.before }

/-- The entity reached is at the position the member names. -/
theorem key_found {us : List (Nat × LUse)} {fr : EFrame} {dep k i0 : Nat} {e0 : REntity}
    {items : List Value} (hone : oneUse (usesAt us dep) = true) (hkey : (dep, LUse.key k) ∈ us)
    (how : (∃ k, (dep, LUse.key k) ∈ us ∧ findKey e0 items (Run.arg fr.A k) = some i0) ∨
      (dep, LUse.each) ∈ us) : findKey e0 items (Run.arg fr.A k) = some i0 := by
  rcases how with ⟨k', hk', hf⟩ | he
  · rw [key_eq hone hkey hk']; exact hf
  · exact (key_each hone hkey he).elim

/-- A list other than the one on the way leaves the entity as it is. -/
theorem Here.other {fr : EFrame} {us : List (Nat × LUse)} {uc : UCtx}
    {elists : List (Nat × REntity)} {dep : Nat} {ls : List (Nat × REntity)} {l0 l : Nat}
    {q ch : List Nat} {Bd Cd E : Ent} (h : Here fr us uc elists dep ls (l0 :: q) ch Bd Cd E)
    (hr : uc.inRange dep l = true) (hne : l ≠ l0) (items : List Value) :
    entAt ls (Cd.setItems (ls.getD l (0, {})).1 items) (l0 :: q) ch = some E := by
  obtain ⟨⟨f0, e0⟩, hl0⟩ : ∃ p, ls[l0]? = some p := by
    have := h.kctx.inRange (fun _ => True) fr.A uc l0 (by
      have hc := congrArg (·[0]?) h.kctx.counts
      simp [List.getElem?_drop, pathCounts] at hc
      have hlt : dep < uc.path.length := by have := h.hdep; simp at this; omega
      have hpc := h.kctx.apart
      simp only [listsApart] at hpc
      cases hh : ls[l0]? with
      | none => simp [hh] at hpc
      | some p =>
        have : l0 < ls.length := (List.getElem?_eq_some_iff.mp hh).1
        simp [UCtx.inRange, List.getD_eq_getElem?_getD, hc, this])
    exact ⟨ls[l0], by simp [this]⟩
  obtain ⟨f, e, _, hget, hff⟩ := other_list (fun _ => True) fr.A uc h.kctx hl0 hr hne
  rw [hget, entAt_items ls _ Cd l0 q ch f0 e0 hl0 (setItems_items Cd f f0 items (Ne.symm hff))]
  exact h.now

theorem onPath_lt {path : List Nat} {dep l : Nat} (h : onPath path dep l = true) :
    dep < path.length := by
  simp only [Verify.onPath, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem range_app {dep len : Nat} {a b : List (Nat × LUse)}
    (ha : ∀ y, y ∈ a → dep ≤ y.1 ∧ y.1 < len) (hb : ∀ y, y ∈ b → dep ≤ y.1 ∧ y.1 < len) :
    ∀ y, y ∈ a ++ b → dep ≤ y.1 ∧ y.1 < len := by
  intro y hy
  rcases List.mem_append.mp hy with h | h
  · exact ha y h
  · exact hb y h

mutual
/-- The uses a member at depth `dep` records are of lists from `dep` on. -/
theorem eUses_range (c : UCtx) : ∀ (s : EStmt) (dep : Nat) (each : Bool)
    (uses : List (Nat × LUse)), eUses c s dep each = some uses →
    ∀ y, y ∈ uses → dep ≤ y.1 ∧ y.1 < c.path.length
  | .move _ _ _ _, dep, each, uses, h => by
    simp only [eUses] at h
    split at h
    · cases h
    · simp only [Option.some.injEq] at h; subst h; simp
  | .set _ _, dep, each, uses, h => by
    simp only [eUses] at h
    split at h
    · cases h
    · split at h
      · cases h
      · simp only [Option.some.injEq] at h; subst h; simp
  | .setEach _ _l _, dep, each, uses, h => by
    simp only [eUses] at h
    split at h
    · cases h
    · split at h
      · cases h
      · simp only [Option.some.injEq] at h; subst h; simp
  | .ite cond thn els, dep, each, uses, h => by
    simp only [eUses] at h
    split at h
    · cases h
    · split at h
      · rename_i a b ha hb
        simp only [Option.some.injEq] at h; subst h
        exact range_app (eUsesAll_range c thn dep each a ha) (eUsesAll_range c els dep each b hb)
      · cases h
  | .fail _ _, dep, each, uses, h => by
    simp only [eUses, Option.some.injEq] at h; subst h; simp
  | .add l p, dep, each, uses, h => by
    simp only [eUses] at h
    split at h
    · cases h
    · split at h
      · rename_i hon
        split at h
        · simp only [Option.some.injEq] at h; subst h
          intro y hy
          simp only [List.mem_singleton] at hy; subst hy
          exact ⟨Nat.le_refl _, onPath_lt hon⟩
        · cases h
      · simp only [Option.some.injEq] at h; subst h; simp
  | .drop l _ _ _ _, dep, each, uses, h => by
    simp only [eUses] at h
    split at h
    · cases h
    · split at h
      · rename_i hon
        simp only [Option.some.injEq] at h; subst h
        intro y hy
        simp only [List.mem_singleton] at hy; subst hy
        exact ⟨Nat.le_refl _, onPath_lt hon⟩
      · simp only [Option.some.injEq] at h; subst h; simp
  | .atMove l k d _ _ _, dep, each, uses, h => by
    simp only [eUses] at h
    split at h
    · cases h
    · split at h
      · rename_i hon
        split at h
        · cases h
        · simp only [Option.some.injEq] at h; subst h
          intro y hy
          simp only [List.mem_singleton] at hy; subst hy
          exact ⟨Nat.le_refl _, onPath_lt hon⟩
      · simp only [Option.some.injEq] at h; subst h; simp
  | .byKey l k x, dep, each, uses, h => by
    simp only [eUses] at h
    split at h
    · cases h
    · split at h
      · rename_i hon
        cases hx : eUses c x (dep + 1) false with
        | none => simp [hx] at h
        | some a =>
          simp only [hx, Option.map_some, Option.some.injEq] at h; subst h
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨Nat.le_refl _, onPath_lt hon⟩
          · have := eUses_range c x (dep + 1) false a hx y hy; omega
      · simp only [Option.some.injEq] at h; subst h; simp
  | .forEach l body, dep, each, uses, h => by
    simp only [eUses] at h
    split at h
    · cases h
    · split at h
      · rename_i hon
        cases hx : eUsesAll c body (dep + 1) true with
        | none => simp [hx] at h
        | some a =>
          simp only [hx, Option.map_some, Option.some.injEq] at h; subst h
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨Nat.le_refl _, onPath_lt hon⟩
          · have := eUsesAll_range c body (dep + 1) true a hx y hy; omega
      · simp only [Option.some.injEq] at h; subst h; simp

theorem eUsesAll_range (c : UCtx) : ∀ (body : List EStmt) (dep : Nat) (each : Bool)
    (uses : List (Nat × LUse)), eUsesAll c body dep each = some uses →
    ∀ y, y ∈ uses → dep ≤ y.1 ∧ y.1 < c.path.length
  | [], dep, each, uses, h => by
    simp only [eUsesAll, Option.some.injEq] at h; subst h; simp
  | s :: rest, dep, each, uses, h => by
    simp only [eUsesAll] at h
    split at h
    · rename_i a b ha hb
      simp only [Option.some.injEq] at h; subst h
      exact range_app (eUses_range c s dep each a ha) (eUsesAll_range c rest dep each b hb)
    · cases h
end

theorem eSteps_cons (c : ECtx) (s : EStmt) (rest : List EStmt) (dep : Nat) (each : Bool)
    (u : List Ty) :
    eStep.eSteps c (s :: rest) dep each u =
      ((eStep c s dep each u).1 ++ (eStep.eSteps c rest dep each (eStep c s dep each u).2.1).1,
       (eStep.eSteps c rest dep each (eStep c s dep each u).2.1).2.1,
       (eStep c s dep each u).2.2 ||
         (eStep.eSteps c rest dep each (eStep c s dep each u).2.1).2.2) := by
  simp [eStep.eSteps]

theorem eStep_ite (c : ECtx) (cond : LExpr) (thn els : List EStmt) (dep : Nat) (each : Bool)
    (u : List Ty) :
    eStep c (.ite cond thn els) dep each u =
      ([.ifS (c.cond cond (dep == c.path.length && each) u).1
          (eStep.eSteps c thn dep each (c.cond cond (dep == c.path.length && each) u).2).1
          (eStep.eSteps c els dep each (eStep.eSteps c thn dep each
            (c.cond cond (dep == c.path.length && each) u).2).2.1).1],
       (eStep.eSteps c els dep each (eStep.eSteps c thn dep each
            (c.cond cond (dep == c.path.length && each) u).2).2.1).2.1,
       (eStep.eSteps c thn dep each (c.cond cond (dep == c.path.length && each) u).2).2.2 ||
         (eStep.eSteps c els dep each (eStep.eSteps c thn dep each
            (c.cond cond (dep == c.path.length && each) u).2).2.1).2.2) := by
  simp [eStep]

theorem eStep_set (c : ECtx) (f : Nat) (v : Val) (dep : Nat) (each : Bool) (u : List Ty) :
    eStep c (.set f v) dep each u =
      if dep == c.path.length then ((c.value f v u).1, (c.value f v u).2, true)
      else ([], u, false) := by
  cases h : c.value f v u
  simp [eStep, h]

theorem eStep_setEach (c : ECtx) (f l p : Nat) (dep : Nat) (each : Bool) (u : List Ty) :
    eStep c (.setEach f l p) dep each u =
      if dep == c.path.length then
        ((c.eachSet f l p u).1, (c.eachSet f l p u).2, true)
      else ([], u, false) := by
  cases h : c.eachSet f l p u
  simp [eStep, h]

theorem own_eq (c : ECtx) (l dep : Nat) (u : List Ty) :
    c.own l dep u = if dep == c.path.length then
      ((c.unknownField (c.lists.getD l 0) u).1, (c.unknownField (c.lists.getD l 0) u).2, true)
    else ([], u, false) := by
  unfold ECtx.own
  split <;> rfl

theorem eachIn_length (run : Ent → Except Failure Ent) :
    ∀ (vs out : List Value), eachIn run vs = .ok out → out.length = vs.length
  | [], out, h => by
    simp only [eachIn, Except.ok.injEq] at h
    subst h; rfl
  | v :: rest, out, h => by
    simp only [eachIn] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i done hdone
        simp only [Except.ok.injEq] at h
        subst h
        simp [eachIn_length run rest done hdone]

theorem items_lt (x : Ent) (f i : Nat) (w : Value) (h : (x.items f)[i]? = some w) :
    f < x.fields.length := by
  by_cases hf : f < x.fields.length
  · exact hf
  · have : x.items f = [] := by
      simp [Ent.items, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hf),
        Value.items]
    rw [this] at h
    simp at h

/-- The entity down a list set to new items. -/
theorem entAt_setItems_get {ls : List (Nat × REntity)} {l0 f0 : Nat} {e0 : REntity}
    {q : List Nat} {i0 : Nat} {ch : List Nat} {Cd : Ent} {items : List Value} {X : Value}
    (hl0 : ls[l0]? = some (f0, e0)) (hf : f0 < Cd.fields.length) (hitem : items[i0]? = some X) :
    entAt ls (Cd.setItems f0 items) (l0 :: q) (i0 :: ch) = entAt e0.lists X.toEnt q ch := by
  rw [entAt_cons _ _ _ _ _ _ f0 e0 hl0, setItems_same _ _ _ hf, hitem]

theorem setDim_state (dims : List DimVal) (decl : List Dimension) (old : List DimVal)
    (args : List Value) (pick : Nat → Nat → Value) (d t : Nat) (fill : List Fill)
    (hd : d < dims.length) :
    (setDim dims decl old args pick d t fill).length = dims.length ∧
      stateOf (setDim dims decl old args pick d t fill) d = t ∧
      ∀ i, i ≠ d → stateOf (setDim dims decl old args pick d t fill) i = stateOf dims i := by
  unfold setDim
  exact ⟨List.length_set .., (stateOf_set _ _ _ hd).1, (stateOf_set _ _ _ hd).2⟩

/-- What the step says of a member: the entity after it (at the same
place), that it is the entity before when the member uses a list on the
way not at all, and that the step's statements follow it. -/
def SimOut (fr : EFrame) (uc : UCtx) (dep : Nat) (ls : List (Nat × REntity)) (q ch : List Nat)
    (Cd' E : Ent) (uses : List (Nat × LUse)) (fit : Nat → Bool)
    (out : List Ty → List SStmt × List Ty × Bool) : Prop :=
  ∃ E', entAt ls Cd' q ch = some E' ∧
    (∀ j, dep ≤ j → j < uc.path.length → (∀ y, y ∈ uses → y.1 ≠ j) → E' = E) ∧
    ∀ (next : Nat) (u : List Ty) (U0 L lets : List Value), fit next = true → next ≤ fr.c.ok →
      (∀ j, j < next → fr.F.getD j .none = lets.getD j .none) →
      EInv fr lets E L → U0.length = u.length → SimE fr (out u) u U0 L lets E'

section Sim
variable (fr : EFrame) (hfr : fr.Ok) (us : List (Nat × LUse)) (uc : UCtx) (ac : Ctx)
  (elists : List (Nat × REntity)) (hs : SOk fr us uc ac elists)
include hfr hs

/-- A change of one of the entity's own lists: its field is unknown. -/
theorem out_end {dep : Nat} {ent : REntity} {ch : List Nat} {Bd Cd Cd' E : Ent}
    {uses : List (Nat × LUse)} {fit : Nat → Bool}
    {out : List Ty → List SStmt × List Ty × Bool} (l : Nat) (items : List Value)
    (hh : Here fr us uc elists dep ent.lists [] ch Bd Cd E) (hr : uc.inRange dep l = true)
    (hx : Cd' = Cd.setItems (ent.list l).1 items)
    (hout : ∀ u, out u = fr.c.own l dep u) :
    SimOut fr uc dep ent.lists [] ch Cd' E uses fit out := by
  obtain ⟨rfl, _, hCE, hls, hdep, hin⟩ := hh.nil
  subst hCE
  have hlt := hin l hr
  have hmem : ent.lists[l] ∈ elists := by rw [← hls]; exact List.getElem_mem hlt
  have hlist : ent.list l = ent.lists[l] := by
    simp [REntity.list, List.getD_eq_getElem?_getD, hlt]
  have hcl : fr.c.lists.getD l 0 = (ent.list l).1 := by
    rw [hs.clists, hlist, ← hls]; simp [List.getD_eq_getElem?_getD, hlt]
  have hfl : (ent.list l).1 < fr.c.fields.length := hlist ▸ hs.inF _ hmem
  have hdl : (dep == fr.c.path.length) = true := by rw [← hs.path, hdep]; simp
  refine ⟨Cd', by simp [entAt], fun j h1 h2 _ => absurd h2 (by omega), ?_⟩
  intro next u U0 L lets _ _ _ hinv hU0
  rw [hout, own_eq, hdl, if_pos rfl, hcl]
  subst hx
  exact sim_unknownE fr hfr _ hfl u U0 hU0 lets _ _ L hinv rfl (List.length_set ..)
    (ent_set_frame _ _ _)

omit hfr hs in
/-- A list other than the one on the way. -/
theorem out_other {dep : Nat} {ls : List (Nat × REntity)} {l0 l : Nat} {q ch : List Nat}
    {Bd Cd Cd' E : Ent} {uses : List (Nat × LUse)} {fit : Nat → Bool}
    {out : List Ty → List SStmt × List Ty × Bool}
    (hh : Here fr us uc elists dep ls (l0 :: q) ch Bd Cd E) (hr : uc.inRange dep l = true)
    (hne : l ≠ l0) (hx : Cd' = Cd ∨ ∃ items, Cd' = Cd.setItems (ls.getD l (0, {})).1 items)
    (hout : ∀ u, out u = ([], u, false)) :
    SimOut fr uc dep ls (l0 :: q) ch Cd' E uses fit out := by
  refine ⟨E, ?_, fun _ _ _ _ => rfl, ?_⟩
  · rcases hx with rfl | ⟨items, rfl⟩
    · exact hh.now
    · exact hh.other hr hne items
  · intro next u U0 L lets _ _ _ hinv _
    rw [hout]; exact SimE.nil hinv

omit hfr hs in
/-- A member that leaves the entity as it is and says nothing of it. -/
theorem out_same {dep : Nat} {ls : List (Nat × REntity)} {q ch : List Nat}
    {Cd' E : Ent} {uses : List (Nat × LUse)} {fit : Nat → Bool}
    {out : List Ty → List SStmt × List Ty × Bool} (hnow : entAt ls Cd' q ch = some E)
    (hout : ∀ u, out u = ([], u, false)) :
    SimOut fr uc dep ls q ch Cd' E uses fit out := by
  refine ⟨E, hnow, fun _ _ _ _ => rfl, ?_⟩
  intro next u U0 L lets _ _ _ hinv _
  rw [hout]; exact SimE.nil hinv

omit hfr in
theorem dep_false {dep : Nat} (hlt : dep < uc.path.length) :
    (dep == fr.c.path.length) = false := by
  rw [← hs.path]; simp; omega

mutual
/-- **A member of `for each` or by identity, `dep` lists down the way, and
its statements in the step.** -/
theorem sim_E : ∀ (s : EStmt) (dep : Nat) (each : Bool) (ent : REntity) (q ch : List Nat)
    (Bd Cd Cd' E : Ent) (uses : List (Nat × LUse)),
    Here fr us uc elists dep ent.lists q ch Bd Cd E →
    eUses uc s dep each = some uses → uses.Sublist us →
    ((∃ j, (j, LUse.each) ∈ uses) → E = fr.x0) →
    execE fr.r ent fr.a fr.A Bd s Cd = .ok Cd' →
    SimOut fr uc dep ent.lists q ch Cd' E uses (fun next => oneFits ac next s)
      (fun u => eStep fr.c s dep each u)
  | .move d ss t fill, dep, each, ent, q, ch, Bd, Cd, Cd', E, uses, hh, hu, hsub, hfresh, hx => by
    cases q with
    | nil =>
      obtain ⟨rfl, rfl, hCE, hls, hdep, hin⟩ := hh.nil
      subst hCE
      have hdl : (dep == fr.c.path.length) = true := by rw [← hs.path, hdep]; simp
      have hd : each = true ∧ d < uc.eDims := by
        cases each
        · simp [eUses, hdep] at hu
        · by_cases hd : d < uc.eDims
          · exact ⟨rfl, hd⟩
          · simp [eUses, hdep, hd] at hu
      obtain ⟨rfl, hd⟩ := hd
      rw [hs.eDims] at hd
      refine ⟨Cd', by simp [entAt], fun j h1 h2 _ => absurd h2 (by omega), ?_⟩
      intro next u U0 L lets _ _ _ hinv _
      simp only [eStep, hdl, ↓reduceIte]
      apply sim_moveEach fr hfr d hd ss t u U0 L lets Cd Cd' hinv
      simp only [execE] at hx
      split at hx
      · rename_i hc
        simp only [Except.ok.injEq] at hx
        subst hx
        have hdlen : d < Cd.dims.length := by rw [hinv.dlen]; exact hd
        obtain ⟨h1, h2, h3⟩ := setDim_state Cd.dims ent.dims fr.x0.dims fr.A _ d t fill hdlen
        exact .inl ⟨hc, rfl, h1, h2, h3⟩
      · rename_i hc
        simp only [Except.ok.injEq] at hx
        exact .inr ⟨by simpa using hc, hx.symm⟩
    | cons l0 q =>
      obtain ⟨i0, ch', f0, e0, v, w, rfl, hl0, hv, hw, how, hlt, hget, hchild, hbefore⟩ := hh.cons
      have hdl := dep_false fr us uc ac elists hs hlt
      have hfields : Cd'.fields = Cd.fields := by
        simp only [execE] at hx
        split at hx <;> (simp only [Except.ok.injEq] at hx; subst hx; rfl)
      apply out_same (fr := fr) (uc := uc) _ (fun u => by simp [eStep, hdl])
      rw [entAt_fields _ Cd' Cd _ _ (by simp) hfields]
      exact hh.now
  | .set f v, dep, each, ent, q, ch, Bd, Cd, Cd', E, uses, hh, hu, hsub, hfresh, hx => by
    cases q with
    | nil =>
      obtain ⟨rfl, rfl, hCE, hls, hdep, hin⟩ := hh.nil
      subst hCE
      have hdl : (dep == fr.c.path.length) = true := by rw [← hs.path, hdep]; simp
      have hf : f < uc.eF := by
        by_cases hf : f < uc.eF
        · exact hf
        · simp [eUses, hdep, hf] at hu
      refine ⟨Cd', by simp [entAt], fun j h1 h2 _ => absurd h2 (by omega), ?_⟩
      intro next u U0 L lets hfit hnext hF hinv hU0
      show SimE fr (eStep fr.c (.set f v) dep each u) u U0 L lets Cd'
      rw [eStep_set, hdl, if_pos rfl]
      simp only [execE, Except.ok.injEq] at hx
      subst hx
      exact sim_value fr hfr ac hs.acn next hnext lets hF f (hs.eF ▸ hf) v
        (by simpa [oneFits] using hfit) _ u U0 L hU0 Cd hinv
    | cons l0 q =>
      obtain ⟨i0, ch', f0, e0, v', w, rfl, hl0, hv, hw, how, hlt, hget, hchild, hbefore⟩ := hh.cons
      have hdl := dep_false fr us uc ac elists hs hlt
      obtain ⟨hpf, _⟩ := hh.kctx.pfAt (fun _ => True) fr.A uc hl0
      have hne : f ≠ f0 := by
        intro hf; subst hf
        simp [eUses, hlt, hpf] at hu
      apply out_same (fr := fr) (uc := uc) _ (fun u => by rw [eStep_set, hdl]; rfl)
      simp only [execE, Except.ok.injEq] at hx
      subst hx
      rw [entAt_items _ _ Cd l0 q _ f0 e0 hl0 (by
        have : ¬ f = f0 := hne
        simp [Ent.items, List.getD_eq_getElem?_getD, this])]
      exact hh.now
  | .setEach f l p, dep, each, ent, q, ch, Bd, Cd, Cd', E, uses, hh, hu, hsub, hfresh, hx => by
    cases q with
    | nil =>
      obtain ⟨rfl, rfl, hCE, hls, hdep, hin⟩ := hh.nil
      subst hCE
      have hdl : (dep == fr.c.path.length) = true := by rw [← hs.path, hdep]; simp
      have hf : f < uc.eF := by
        by_cases hf : f < uc.eF
        · exact hf
        · simp [eUses, hdep, hf] at hu
      refine ⟨Cd', by simp [entAt], fun j h1 h2 _ => absurd h2 (by omega), ?_⟩
      intro next u U0 L lets hfit hnext hF hinv hU0
      show SimE fr (eStep fr.c (.setEach f l p) dep each u) u U0 L lets Cd'
      rw [eStep_setEach, hdl, if_pos rfl]
      simp only [execE, Except.ok.injEq] at hx
      subst hx
      have hf' : f < fr.c.fields.length := hs.eF ▸ hf
      have hflen : f < Cd.fields.length := by rw [hinv.flen]; exact hf'
      have hunk : SimE fr ((fr.c.unknownField f u).1, (fr.c.unknownField f u).2, true) u U0 L lets
          { Cd with fields := Cd.fields.set f (fr.r.loopValue fr.a l (Run.arg fr.A p) fr.x0.toValue) } :=
        sim_unknownE fr hfr f hf' u U0 hU0 lets Cd _ L hinv rfl (List.length_set ..)
          (ent_set_frame Cd f _)
      have hfitp : p - fr.c.n < next := by
        have := hfit
        simp only [oneFits, Bool.and_eq_true, decide_eq_true_eq, hs.acn] at this
        exact this.2
      unfold ECtx.eachSet
      split
      · rename_i hc
        obtain ⟨hpath, rfl, hnp⟩ := hc
        split
        · rename_i e hlook
          obtain ⟨lk, xs, hlk, hlkF, hmap, hFk⟩ :=
            hfr.each (by rw [hpath]; rfl) (p - fr.c.n) e hlook
          have harg : Run.arg fr.A p = .list xs := by rw [hfr.slot p hnp, hFk]
          have hmem := hfr.top fr.c.vList hpath
          have hpick := pickEach_mapM _ _ xs hmap _ hmem
          have hholds : Holds lk L := by
            intro i v hi
            have hil : i < lk.length := (List.getElem?_eq_some_iff.mp hi).1
            rw [hinv.sync i (by omega), ← hF i (by omega), hlkF i v hi]
          refine sim_knownE fr f hf' u U0 lets Cd _ L hinv _ ?_ rfl (List.length_set ..)
            (ent_set_frame Cd f _)
          intro U
          apply hfr.agrees.same
          have hget : (Cd.fields.set f (fr.r.loopValue fr.a fr.c.vList (Run.arg fr.A p) fr.x0.toValue)).getD f .none =
              pickEach (fr.r.entities fr.a fr.c.vList) xs fr.x0.toValue := by
            simp [List.getD_eq_getElem?_getD, hflen, harg, Value.items,
              loopValue_list (lt_of_mem_entities hmem)]
          simp only [hget]
          apply eachValue_eval fr.call fr.c _ L fr.x0 e _
            (prefix_get _ _ _ _ hfr.whole)
            (fun j hj => prefix_get _ _ _ _ (hfr.efield j hj)) hfr.x0len
          obtain ⟨more, hmore⟩ := hfr.pw
          apply eval_mono fr.call e _ _ lk L _ _ hholds hpick
          rw [hmore, List.append_assoc]
          exact (Holds.prefix fr.PW (more ++ U)).cons _
        · exact hunk
      · split
        · rename_i e hx
          refine sim_knownE fr f hf' u U0 lets Cd _ L hinv _ ?_ rfl (List.length_set ..)
            (ent_set_frame Cd f _)
          intro U
          apply hfr.agrees.same
          have hget : (Cd.fields.set f (fr.r.loopValue fr.a l (Run.arg fr.A p) fr.x0.toValue)).getD f
              .none = fr.r.loopValue fr.a l (Run.arg fr.A p) fr.x0.toValue := by
            simp [List.getD_eq_getElem?_getD, hflen]
          simp only [hget]
          exact nestedOk fr hfr L _ l p e hx (fun i hi => by
            rw [hinv.sync i (by omega), ← hF i (by omega)])
        · exact hunk
    | cons l0 q =>
      obtain ⟨i0, ch', f0, e0, v', w, rfl, hl0, hv, hw, how, hlt, hget, hchild, hbefore⟩ := hh.cons
      have hdl := dep_false fr us uc ac elists hs hlt
      obtain ⟨hpf, _⟩ := hh.kctx.pfAt (fun _ => True) fr.A uc hl0
      have hne : f ≠ f0 := by
        intro hf; subst hf
        simp [eUses, hlt, hpf] at hu
      apply out_same (fr := fr) (uc := uc) _ (fun u => by rw [eStep_setEach, hdl]; rfl)
      simp only [execE, Except.ok.injEq] at hx
      subst hx
      rw [entAt_items _ _ Cd l0 q _ f0 e0 hl0 (by
        have : ¬ f = f0 := hne
        simp [Ent.items, List.getD_eq_getElem?_getD, this])]
      exact hh.now
  | .ite cond thn els, dep, each, ent, q, ch, Bd, Cd, Cd', E, uses, hh, hu, hsub, hfresh, hx => by
    simp only [eUses] at hu
    split at hu
    · cases hu
    rename_i hok
    split at hu
    · rename_i a b ha hb
      simp only [Option.some.injEq] at hu
      subst hu
      have hcond : condOk fr.r.dims.length fr.eDims (dep == fr.c.path.length && each) cond =
          true := by
        rw [← hs.aDims, ← hs.eDims, ← hs.path]; simpa using hok
      have hent : (dep == fr.c.path.length && each) = true → some Bd.dims = some fr.x0.dims := by
        intro h1
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        cases q with
        | nil => obtain ⟨_, hb0, _⟩ := hh.nil; rw [hb0]
        | cons l0 q => have := hh.hdep; rw [hs.path] at this; simp at this; omega
      have hB : (dep == fr.c.path.length && each) = true → Bd = fr.x0 := by
        intro h1
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        cases q with
        | nil => exact hh.nil.2.1
        | cons l0 q => have := hh.hdep; rw [hs.path] at this; simp at this; omega
      simp only [execE] at hx
      cases hc : evalOn fr.r fr.a (some Bd.dims) (cond.fill (atomOf fr.r fr.a fr.A ent Bd)) with
      | true =>
        rw [hc] at hx
        simp only [↓reduceIte] at hx
        obtain ⟨E', htgt, hnt, hstep⟩ := sim_Es thn dep each ent q ch Bd Cd Cd' E a hh ha
          ((List.sublist_append_left a b).trans hsub)
          (fun ⟨j, hj⟩ => hfresh ⟨j, List.mem_append_left _ hj⟩) hx
        refine ⟨E', htgt, fun j h1 h2 h3 => hnt j h1 h2
          (fun y hy => h3 y (List.mem_append_left _ hy)), ?_⟩
        intro next u U0 L lets hfit hnext hF hinv hU0
        simp only [oneFits, Bool.and_eq_true] at hfit
        obtain ⟨ks0, Ve, hu1, hK0, heval⟩ :=
          cond_evalE_fill fr hfr cond _ u U0 L hU0 (some Bd.dims) (atomOf fr.r fr.a fr.A ent Bd) hcond hent
            next (by rw [← hs.acn]; exact hfit.1.1.2)
            (dataOk_each fr hfr _ ent Bd _ next hnext L lets hinv hF hB)
        dsimp only
        rw [eStep_ite]
        apply simE_if fr hfr _ u _ ks0 U0 Ve L lets E' hU0 hu1 hK0 true
          (by intro U2; rw [heval U2, hc])
          (fun u => eStep.eSteps fr.c thn dep each u) (fun u => eStep.eSteps fr.c els dep each u)
          (eSteps_ext fr.c thn dep each) (eSteps_ext fr.c els dep each)
        · intro _ U0' hlen
          exact hstep next _ U0' L lets hfit.1.2 hnext hF hinv hlen
        · intro h; cases h
      | false =>
        rw [hc] at hx
        simp only [Bool.false_eq_true, ↓reduceIte] at hx
        obtain ⟨E', htgt, hnt, hstep⟩ := sim_Es els dep each ent q ch Bd Cd Cd' E b hh hb
          ((List.sublist_append_right a b).trans hsub)
          (fun ⟨j, hj⟩ => hfresh ⟨j, List.mem_append_right _ hj⟩) hx
        refine ⟨E', htgt, fun j h1 h2 h3 => hnt j h1 h2
          (fun y hy => h3 y (List.mem_append_right _ hy)), ?_⟩
        intro next u U0 L lets hfit hnext hF hinv hU0
        simp only [oneFits, Bool.and_eq_true] at hfit
        obtain ⟨ks0, Ve, hu1, hK0, heval⟩ :=
          cond_evalE_fill fr hfr cond _ u U0 L hU0 (some Bd.dims) (atomOf fr.r fr.a fr.A ent Bd) hcond hent
            next (by rw [← hs.acn]; exact hfit.1.1.2)
            (dataOk_each fr hfr _ ent Bd _ next hnext L lets hinv hF hB)
        dsimp only
        rw [eStep_ite]
        apply simE_if fr hfr _ u _ ks0 U0 Ve L lets E' hU0 hu1 hK0 false
          (by intro U2; rw [heval U2, hc])
          (fun u => eStep.eSteps fr.c thn dep each u) (fun u => eStep.eSteps fr.c els dep each u)
          (eSteps_ext fr.c thn dep each) (eSteps_ext fr.c els dep each)
        · intro h; cases h
        · intro _ U0' hlen
          exact hstep next _ U0' L lets hfit.2 hnext hF hinv hlen
    · cases hu
  | .fail _ _, dep, each, ent, q, ch, Bd, Cd, Cd', E, uses, hh, hu, hsub, hfresh, hx => by
    simp [execE] at hx
  | .add l p, dep, each, ent, q, ch, Bd, Cd, Cd', E, uses, hh, hu, hsub, hfresh, hx => by
    simp only [eUses] at hu
    split at hu
    · cases hu
    rename_i hr
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hr
    simp only [execE] at hx
    split at hx
    · cases hx
    simp only [Except.ok.injEq] at hx
    cases q with
    | nil => exact out_end fr hfr us uc ac elists hs l _ hh hr hx.symm (fun u => rfl)
    | cons l0 q =>
      obtain ⟨i0, ch', f0, e0, v, w, rfl, hl0, hv, hw, how, hlt, hget, hchild, hbefore⟩ := hh.cons
      have hdl := dep_false fr us uc ac elists hs hlt
      by_cases hl : l = l0
      · subst hl
        simp only [hh.kctx.onPath (fun _ => True) fr.A uc l, beq_self_eq_true, ↓reduceIte] at hu
        split at hu
        · simp only [Option.some.injEq] at hu
          subst hu
          exact (whole_other (hs.one dep hlt) (hsub.subset (by simp))
            (how.imp (fun ⟨k, hk, _⟩ => ⟨k, hk⟩) id)).elim
        · cases hu
      · exact out_other (fr := fr) (us := us) (uc := uc) (elists := elists) hh hr hl (.inr ⟨_, hx.symm⟩)
          (fun u => by simp [eStep, own_eq, hdl])
  | .drop l k g del rules, dep, each, ent, q, ch, Bd, Cd, Cd', E, uses, hh, hu, hsub, hfresh,
      hx => by
    simp only [eUses] at hu
    split at hu
    · cases hu
    rename_i hr
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hr
    simp only [execE] at hx
    split at hx
    · cases hx
    split at hx
    · simp only [Except.ok.injEq] at hx
      cases q with
      | nil => exact out_end fr hfr us uc ac elists hs l _ hh hr hx.symm (fun u => rfl)
      | cons l0 q =>
        obtain ⟨i0, ch', f0, e0, v, w, rfl, hl0, hv, hw, how, hlt, hget, hchild, hbefore⟩ :=
          hh.cons
        have hdl := dep_false fr us uc ac elists hs hlt
        by_cases hl : l = l0
        · subst hl
          simp only [hh.kctx.onPath (fun _ => True) fr.A uc l, beq_self_eq_true, ↓reduceIte,
            Option.some.injEq] at hu
          subst hu
          exact (whole_other (hs.one dep hlt) (hsub.subset (by simp))
            (how.imp (fun ⟨k, hk, _⟩ => ⟨k, hk⟩) id)).elim
        · exact out_other (fr := fr) (us := us) (uc := uc) (elists := elists) hh hr hl (.inr ⟨_, hx.symm⟩)
            (fun u => by simp [eStep, own_eq, hdl])
    · cases hx
  | .atMove l k d ss t fill, dep, each, ent, q, ch, Bd, Cd, Cd', E, uses, hh, hu, hsub, hfresh,
      hx => by
    simp only [eUses] at hu
    split at hu
    · cases hu
    rename_i hr
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hr
    simp only [execE] at hx
    split at hx
    · cases hx
    rename_i i hi
    split at hx
    · rename_i hsrc
      simp only [Except.ok.injEq] at hx
      cases q with
      | nil =>
        have hdl : (dep == fr.c.path.length) = true := by
          obtain ⟨_, _, _, _, hdep, _⟩ := hh.nil; rw [← hs.path, hdep]; simp
        exact out_end fr hfr us uc ac elists hs l _ hh hr hx.symm
          (fun u => by simp [eStep, hdl])
      | cons l0 q =>
        obtain ⟨i0, ch', f0, e0, v, w, rfl, hl0, hv, hw, how, hlt, hget, hchild, hbefore⟩ :=
          hh.cons
        have hdl := dep_false fr us uc ac elists hs hlt
        have hpget : fr.c.path[dep]? = some l0 := hs.path ▸ hget
        by_cases hl : l = l0
        · subst hl
          simp only [hh.kctx.onPath (fun _ => True) fr.A uc l, beq_self_eq_true, ↓reduceIte] at hu
          split at hu
          · cases hu
          rename_i hdd
          simp only [Option.some.injEq] at hu
          subst hu
          have hkey : (dep, LUse.key k) ∈ us := hsub.subset (by simp)
          rw [ent_list hl0] at hi hsrc hx
          dsimp only at hi hsrc hx
          have hi0 : i = i0 := by
            have := key_found (fr := fr) (hs.one dep hlt) hkey how
            rw [hi] at this; exact Option.some.inj this
          subst hi0
          have hf0 : f0 < Cd.fields.length := items_lt Cd f0 i w hw
          have hgetv : (Bd.items f0).getD i .none = v := by
            simp [List.getD_eq_getElem?_getD, hv]
          have hgetw : (Cd.items f0).getD i .none = w := by
            simp [List.getD_eq_getElem?_getD, hw]
          rw [hgetv, hgetw] at hx
          rw [hgetv] at hsrc
          have hilt : i < (Cd.items f0).length := (List.getElem?_eq_some_iff.mp hw).1
          have hitem : ((Cd.items f0).set i ({ w.toEnt with
              dims := (setDim w.toEnt.dims e0.dims v.toEnt.dims fr.A noPick d t fill) } : Ent).toValue)[i]? =
              some ({ w.toEnt with
                dims := (setDim w.toEnt.dims e0.dims v.toEnt.dims fr.A noPick d t fill) } : Ent).toValue := by
            simp [hilt]
          have htgt := entAt_setItems_get (q := q) (ch := ch') hl0 hf0 hitem
          rw [hx] at htgt
          cases q with
          | nil =>
            obtain ⟨rfl, hvx, hwE, _, hdep1, _⟩ := hchild.nil
            have hdl1 : (fr.c.path[dep]? == some l ∧ (dep + 1 == fr.c.path.length) = true) := by
              refine ⟨by simp [hpget], ?_⟩
              rw [← hs.path, ← hdep1]; simp
            have hd : d < fr.eDims := by
              rw [← hs.eDims]
              by_cases hd : d < uc.eDims
              · exact hd
              · simp [hdep1, hd] at hdd
            refine ⟨{ w.toEnt with
                dims := (setDim w.toEnt.dims e0.dims v.toEnt.dims fr.A noPick d t fill) },
              by rw [htgt]; simp [entAt, toEnt_toValue'], ?_, ?_⟩
            · intro j h1 h2 h3
              have := h3 (dep, LUse.key k) (by simp)
              simp at this
              omega
            · intro next u U0 L lets _ _ _ hinv _
              simp only [eStep, hdl, Bool.false_eq_true, ↓reduceIte]
              rw [if_pos (by simpa using hdl1), hwE, hvx]
              rw [hvx] at hsrc
              have hdlen : d < E.dims.length := by rw [hinv.dlen]; exact hd
              obtain ⟨h1, h2, h3⟩ := setDim_state E.dims e0.dims fr.x0.dims fr.A noPick d t fill hdlen
              exact sim_moveKey fr hfr d hd ss t u U0 L lets E _ hinv hsrc rfl h1 h2 h3
          | cons l1 q1 =>
            have hdl1 : ¬ (fr.c.path[dep]? == some l ∧ (dep + 1 == fr.c.path.length) = true) := by
              intro ⟨_, h2⟩
              have := hh.hdep
              rw [hs.path] at this
              simp at h2 this
              omega
            have hne1 : (dep + 1 == fr.c.path.length) = false := by
              have := hh.hdep
              rw [hs.path] at this
              simp at this ⊢
              omega
            apply out_same (fr := fr) (uc := uc) _ (fun u => by simp [eStep, hdl, hne1])
            have hfx : ({ w.toEnt with
                dims := (setDim w.toEnt.dims e0.dims v.toEnt.dims fr.A noPick d t fill) } : Ent).fields =
                w.toEnt.fields := rfl
            rw [htgt, toEnt_toValue', entAt_fields _ _ _ _ _ (by simp) hfx]
            exact hchild.now
        · exact out_other (fr := fr) (us := us) (uc := uc) (elists := elists) hh hr hl (.inr ⟨_, hx.symm⟩)
            (fun u => by simp [eStep, hdl, hpget, Ne.symm hl])
    · cases hx
  | .byKey l k x, dep, each, ent, q, ch, Bd, Cd, Cd', E, uses, hh, hu, hsub, hfresh, hx => by
    simp only [eUses] at hu
    split at hu
    · cases hu
    rename_i hr
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hr
    simp only [execE] at hx
    split at hx
    · cases hx
    rename_i i hi
    split at hx
    · cases hx
    rename_i e' he'
    simp only [Except.ok.injEq] at hx
    cases q with
    | nil =>
      have hdl : (dep == fr.c.path.length) = true := by
        obtain ⟨_, _, _, _, hdep, _⟩ := hh.nil; rw [← hs.path, hdep]; simp
      exact out_end fr hfr us uc ac elists hs l _ hh hr hx.symm (fun u => by simp [eStep, hdl])
    | cons l0 q =>
      obtain ⟨i0, ch', f0, e0, v, w, rfl, hl0, hv, hw, how, hlt, hget, hchild, hbefore⟩ := hh.cons
      have hdl := dep_false fr us uc ac elists hs hlt
      have hpget : fr.c.path[dep]? = some l0 := hs.path ▸ hget
      by_cases hl : l = l0
      · subst hl
        simp only [hh.kctx.onPath (fun _ => True) fr.A uc l, beq_self_eq_true, ↓reduceIte] at hu
        cases ha : eUses uc x (dep + 1) false with
        | none => simp [ha] at hu
        | some a =>
          simp only [ha, Option.map_some, Option.some.injEq] at hu
          subst hu
          have hkey : (dep, LUse.key k) ∈ us := hsub.subset (by simp)
          rw [ent_list hl0] at hi he' hx
          dsimp only at hi he' hx
          have hi0 : i = i0 := by
            have := key_found (fr := fr) (hs.one dep hlt) hkey how
            rw [hi] at this; exact Option.some.inj this
          subst hi0
          have hf0 : f0 < Cd.fields.length := items_lt Cd f0 i w hw
          have hgetv : (Bd.items f0).getD i .none = v := by
            simp [List.getD_eq_getElem?_getD, hv]
          have hgetw : (Cd.items f0).getD i .none = w := by
            simp [List.getD_eq_getElem?_getD, hw]
          rw [hgetv, hgetw] at he'
          try rw [hgetw] at hx
          have hilt : i < (Cd.items f0).length := (List.getElem?_eq_some_iff.mp hw).1
          have hitem : ((Cd.items f0).set i e'.toValue)[i]? = some e'.toValue := by simp [hilt]
          have htgt := entAt_setItems_get (q := q) (ch := ch') hl0 hf0 hitem
          rw [hx, toEnt_toValue'] at htgt
          obtain ⟨E', htgt', hnt, hstep⟩ := sim_E x (dep + 1) false e0 q ch' v.toEnt w.toEnt e' E a
            hchild ha ((List.sublist_cons_self _ a).trans hsub)
            (fun ⟨j, hj⟩ => hfresh ⟨j, List.mem_cons_of_mem _ hj⟩) he'
          refine ⟨E', by rw [htgt]; exact htgt', ?_, ?_⟩
          · intro j h1 h2 h3
            have hj : j ≠ dep := fun hj => h3 (dep, LUse.key k) (by simp) hj.symm
            exact hnt j (by omega) h2 (fun y hy => h3 y (List.mem_cons_of_mem _ hy))
          · intro next u U0 L lets hfit hnext hF hinv hU0
            simp only [eStep, hdl, Bool.false_eq_true, ↓reduceIte, hpget, beq_self_eq_true]
            exact hstep next u U0 L lets (by simpa [oneFits] using hfit) hnext hF hinv hU0
      · exact out_other (fr := fr) (us := us) (uc := uc) (elists := elists) hh hr hl (.inr ⟨_, hx.symm⟩)
          (fun u => by
            have : (fr.c.path[dep]? == some l) = false := by
              rw [hpget]; simp; exact fun h => hl h.symm
            simp [eStep, hdl, this])
  | .forEach l body, dep, each, ent, q, ch, Bd, Cd, Cd', E, uses, hh, hu, hsub, hfresh, hx => by
    simp only [eUses] at hu
    split at hu
    · cases hu
    rename_i hr
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hr
    simp only [execE] at hx
    split at hx
    · cases hx
    rename_i items hitems
    simp only [Except.ok.injEq] at hx
    cases q with
    | nil =>
      have hdl : (dep == fr.c.path.length) = true := by
        obtain ⟨_, _, _, _, hdep, _⟩ := hh.nil; rw [← hs.path, hdep]; simp
      exact out_end fr hfr us uc ac elists hs l _ hh hr hx.symm (fun u => by simp [eStep, hdl])
    | cons l0 q =>
      obtain ⟨i0, ch', f0, e0, v, w, rfl, hl0, hv, hw, how, hlt, hget, hchild, hbefore⟩ := hh.cons
      have hdl := dep_false fr us uc ac elists hs hlt
      have hpget : fr.c.path[dep]? = some l0 := hs.path ▸ hget
      by_cases hl : l = l0
      · subst hl
        simp only [hh.kctx.onPath (fun _ => True) fr.A uc l, beq_self_eq_true, ↓reduceIte] at hu
        cases ha : eUsesAll uc body (dep + 1) true with
        | none => simp [ha] at hu
        | some a =>
          simp only [ha, Option.map_some, Option.some.injEq] at hu
          subst hu
          have hE : E = fr.x0 := hfresh ⟨dep, by simp⟩
          subst hE
          rw [ent_list hl0] at hitems hx
          dsimp only at hitems hx
          have hf0 : f0 < Cd.fields.length := items_lt Cd f0 i0 w hw
          have hlen := eachIn_length _ _ _ hitems
          have hilt : i0 < items.length := by
            rw [hlen]; exact (List.getElem?_eq_some_iff.mp hv).1
          obtain ⟨v', e', hv', hrun, hX⟩ :=
            eachIn_get _ _ _ hitems i0 items[i0] (List.getElem?_eq_getElem hilt)
          rw [hv] at hv'
          cases hv'
          have htgt := entAt_setItems_get (q := q) (ch := ch') hl0 hf0
            (List.getElem?_eq_getElem hilt)
          rw [hx, hX, toEnt_toValue'] at htgt
          obtain ⟨E', htgt', hnt, hstep⟩ := sim_Es body (dep + 1) true e0 q ch' v.toEnt v.toEnt e'
            fr.x0 a hchild.fresh ha ((List.sublist_cons_self _ a).trans hsub) (fun _ => rfl) hrun
          refine ⟨E', by rw [htgt]; exact htgt', ?_, ?_⟩
          · intro j h1 h2 h3
            have hj : j ≠ dep := fun hj => h3 (dep, LUse.each) (by simp) hj.symm
            exact hnt j (by omega) h2 (fun y hy => h3 y (List.mem_cons_of_mem _ hy))
          · intro next u U0 L lets hfit hnext hF hinv hU0
            simp only [eStep, hdl, Bool.false_eq_true, ↓reduceIte, hpget, beq_self_eq_true]
            exact hstep next u U0 L lets (by simpa [oneFits] using hfit) hnext hF hinv hU0
      · exact out_other (fr := fr) (us := us) (uc := uc) (elists := elists) hh hr hl (.inr ⟨_, hx.symm⟩)
          (fun u => by
            have : (fr.c.path[dep]? == some l) = false := by
              rw [hpget]; simp; exact fun h => hl h.symm
            simp [eStep, hdl, this])

theorem sim_Es : ∀ (body : List EStmt) (dep : Nat) (each : Bool) (ent : REntity)
    (q ch : List Nat) (Bd Cd Cd' E : Ent) (uses : List (Nat × LUse)),
    Here fr us uc elists dep ent.lists q ch Bd Cd E →
    eUsesAll uc body dep each = some uses → uses.Sublist us →
    ((∃ j, (j, LUse.each) ∈ uses) → E = fr.x0) →
    execEs fr.r ent fr.a fr.A Bd body Cd = .ok Cd' →
    SimOut fr uc dep ent.lists q ch Cd' E uses (fun next => eachFits ac next body)
      (fun u => eStep.eSteps fr.c body dep each u)
  | [], dep, each, ent, q, ch, Bd, Cd, Cd', E, uses, hh, hu, hsub, hfresh, hx => by
    simp only [execEs, Except.ok.injEq] at hx
    subst hx
    exact out_same (fr := fr) (uc := uc) hh.now (fun u => by simp [eStep.eSteps])
  | s :: rest, dep, each, ent, q, ch, Bd, Cd, Cd', E, uses, hh, hu, hsub, hfresh, hx => by
    simp only [eUsesAll] at hu
    split at hu
    · rename_i a b ha hb
      simp only [Option.some.injEq] at hu
      subst hu
      simp only [execEs] at hx
      split at hx
      · rename_i mid hmid
        obtain ⟨E1, htgt1, hnt1, hstep1⟩ := sim_E s dep each ent q ch Bd Cd mid E a hh ha
          ((List.sublist_append_left a b).trans hsub)
          (fun ⟨j, hj⟩ => hfresh ⟨j, List.mem_append_left _ hj⟩) hmid
        have hfresh1 : (∃ j, (j, LUse.each) ∈ b) → E1 = fr.x0 := by
          intro ⟨j, hj⟩
          have hjr := eUsesAll_range uc rest dep each b hb _ hj
          have hnone := each_alone (hs.one j hjr.2) hsub hj
          rw [hnt1 j hjr.1 hjr.2 hnone]
          exact hfresh ⟨j, List.mem_append_right _ hj⟩
        obtain ⟨E2, htgt2, hnt2, hstep2⟩ := sim_Es rest dep each ent q ch Bd mid Cd' E1 b
          { hh with now := htgt1 } hb ((List.sublist_append_right a b).trans hsub) hfresh1 hx
        refine ⟨E2, htgt2, ?_, ?_⟩
        · intro j h1 h2 h3
          rw [hnt2 j h1 h2 (fun y hy => h3 y (List.mem_append_right _ hy)),
            hnt1 j h1 h2 (fun y hy => h3 y (List.mem_append_left _ hy))]
        · intro next u U0 L lets hfit hnext hF hinv hU0
          simp only [eachFits, Bool.and_eq_true] at hfit
          dsimp only
          rw [eSteps_cons]
          exact SimE.seq hU0 (hstep1 next u U0 L lets hfit.1 hnext hF hinv hU0)
            (fun u => eStep.eSteps fr.c rest dep each u)
            (fun U0' L1 hlen hinv1 => hstep2 next _ U0' L1 lets hfit.2 hnext hF hinv1 hlen)
      · cases hx
    · cases hu
end

end Sim

/-! ## The aggregate's own members -/

/-- The aggregate read as an entity whose owned lists are the aggregate's:
a member by identity of the aggregate is one of this entity. -/
def aggREnt (r : RAggregate) : REntity := { lists := r.lists }

theorem aggREnt_list {r : RAggregate} {l f : Nat} {e : REntity} (h : r.lists[l]? = some (f, e)) :
    (aggREnt r).list l = (f, e) := list_lookup h

theorem SimOut.mono {fr : EFrame} {uc : UCtx} {dep : Nat} {ls : List (Nat × REntity)}
    {q ch : List Nat} {C E : Ent} {uses : List (Nat × LUse)} {fit fit' : Nat → Bool}
    {out out' : List Ty → List SStmt × List Ty × Bool}
    (h : SimOut fr uc dep ls q ch C E uses fit out) (hfit : ∀ n, fit' n = true → fit n = true)
    (hout : ∀ u, out' u = out u) : SimOut fr uc dep ls q ch C E uses fit' out' := by
  obtain ⟨E', h1, h2, h3⟩ := h
  refine ⟨E', h1, h2, ?_⟩
  intro next u U0 L lets hf hn hF hinv hU0
  rw [hout]
  exact h3 next u U0 L lets (hfit next hf) hn hF hinv hU0

theorem Here.inRange0 {fr : EFrame} {us : List (Nat × LUse)} {uc : UCtx}
    {elists : List (Nat × REntity)} {ls : List (Nat × REntity)} {l0 : Nat} {q ch : List Nat}
    {Bd Cd E : Ent} (h : Here fr us uc elists 0 ls (l0 :: q) ch Bd Cd E) (l : Nat)
    (hl : l < ls.length) : uc.inRange 0 l = true := by
  have hc := congrArg (·[0]?) h.kctx.counts
  simp [pathCounts] at hc
  simp [UCtx.inRange, List.getD_eq_getElem?_getD, hc, hl]

theorem execS_atE {r : RAggregate} {a : AggVal} {A : List Value} {l k f : Nat} {e : REntity}
    {x : EStmt} {cur cur' : AggVal} (hl : r.lists[l]? = some (f, e))
    (h : execS r a A (.atE l k x) cur = .ok cur') :
    execE r (aggREnt r) a A (aggEnt a) (.byKey l k x) (aggEnt cur) = .ok (aggEnt cur') := by
  simp only [execS, agg_entity hl, agg_entities hl] at h
  simp only [execE, aggREnt_list hl]
  split at h
  · cases h
  · rename_i i hi
    try rw [hi]
    try simp only
    split at h
    · cases h
    · rename_i e' he'
      try rw [he']
      simp only [Except.ok.injEq] at h ⊢
      rw [← h, agg_setList hl]

theorem execS_forEach {r : RAggregate} {a : AggVal} {A : List Value} {l f : Nat} {e : REntity}
    {body : List EStmt} {cur cur' : AggVal} (hl : r.lists[l]? = some (f, e))
    (h : execS r a A (.forEach l body) cur = .ok cur') :
    execE r (aggREnt r) a A (aggEnt a) (.forEach l body) (aggEnt cur) = .ok (aggEnt cur') := by
  simp only [execS, eachEntity_eq, agg_entity hl, agg_entities hl] at h
  simp only [execE, aggREnt_list hl]
  split at h
  · cases h
  · rename_i items hitems
    try rw [hitems]
    simp only [Except.ok.injEq] at h ⊢
    rw [← h, agg_setList hl]

theorem execS_atMove {r : RAggregate} {a : AggVal} {A : List Value} {l k d f : Nat}
    {e : REntity} {ss : List Nat} {t : Nat} {fill : List Fill} {cur cur' : AggVal}
    (hl : r.lists[l]? = some (f, e)) (h : execS r a A (.atMove l k d ss t fill) cur = .ok cur') :
    execE r (aggREnt r) a A (aggEnt a) (.atMove l k d ss t fill) (aggEnt cur) =
      .ok (aggEnt cur') := by
  simp only [execS, agg_entity hl, agg_entities hl] at h
  simp only [execE, aggREnt_list hl]
  split at h
  · cases h
  · rename_i i hi
    try rw [hi]
    try simp only
    split at h
    · rename_i hsrc
      try rw [if_pos hsrc]
      simp only [Except.ok.injEq] at h ⊢
      rw [← h, agg_setList hl]
    · cases h

theorem execS_atSet {r : RAggregate} {a : AggVal} {A : List Value} {l k f0 f : Nat}
    {e : REntity} {v : Val} {cur cur' : AggVal}
    (hl : r.lists[l]? = some (f, e)) (h : execS r a A (.atSet l k f0 v) cur = .ok cur') :
    execE r (aggREnt r) a A (aggEnt a) (.byKey l k (.set f0 v)) (aggEnt cur) =
      .ok (aggEnt cur') := by
  simp only [execS, agg_entity hl, agg_entities hl] at h
  simp only [execE, aggREnt_list hl]
  split at h
  · cases h
  · rename_i i hi
    try rw [hi]
    simp only [Except.ok.injEq] at h ⊢
    rw [← h, agg_setList hl]

mutual
theorem rUses_range (c : UCtx) : ∀ (s : RStmt) (uses : List (Nat × LUse)),
    rUses c s = some uses → ∀ y, y ∈ uses → y.1 < c.path.length
  | .set _ _, uses, h => by
    simp only [rUses] at h; split at h
    · cases h
    · simp only [Option.some.injEq] at h; subst h; simp
  | .append _ _, uses, h => by
    simp only [rUses] at h; split at h
    · cases h
    · simp only [Option.some.injEq] at h; subst h; simp
  | .remove _ _, uses, h => by
    simp only [rUses] at h; split at h
    · cases h
    · simp only [Option.some.injEq] at h; subst h; simp
  | .add l p, uses, h => by
    simp only [rUses] at h
    split at h
    · rename_i hon
      split at h
      · simp only [Option.some.injEq] at h; subst h
        intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact onPath_lt hon
      · cases h
    · simp only [Option.some.injEq] at h; subst h; simp
  | .drop l _ _ _ _, uses, h => by
    simp only [rUses] at h
    split at h
    · rename_i hon
      simp only [Option.some.injEq] at h; subst h
      intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact onPath_lt hon
    · simp only [Option.some.injEq] at h; subst h; simp
  | .atMove l _ _ _ _ _, uses, h => by
    simp only [rUses] at h
    split at h
    · rename_i hon
      split at h
      · cases h
      · simp only [Option.some.injEq] at h; subst h
        intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact onPath_lt hon
    · simp only [Option.some.injEq] at h; subst h; simp
  | .atSet l _ _ _, uses, h => by
    simp only [rUses] at h
    split at h
    · rename_i hon
      split at h
      · cases h
      · simp only [Option.some.injEq] at h; subst h
        intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact onPath_lt hon
    · simp only [Option.some.injEq] at h; subst h; simp
  | .atE l k x, uses, h => by
    simp only [rUses] at h
    split at h
    · rename_i hon
      cases hx : eUses c x 1 false with
      | none => simp [hx] at h
      | some a =>
        simp only [hx, Option.map_some, Option.some.injEq] at h; subst h
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact onPath_lt hon
        · exact (eUses_range c x 1 false a hx y hy).2
    · simp only [Option.some.injEq] at h; subst h; simp
  | .forEach l body, uses, h => by
    simp only [rUses] at h
    split at h
    · rename_i hon
      cases hx : eUsesAll c body 1 true with
      | none => simp [hx] at h
      | some a =>
        simp only [hx, Option.map_some, Option.some.injEq] at h; subst h
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact onPath_lt hon
        · exact (eUsesAll_range c body 1 true a hx y hy).2
    · simp only [Option.some.injEq] at h; subst h; simp
  | .ite cond thn els, uses, h => by
    simp only [rUses] at h
    split at h
    · cases h
    · split at h
      · rename_i a b ha hb
        simp only [Option.some.injEq] at h; subst h
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact rUsesAll_range c thn a ha y hy
        · exact rUsesAll_range c els b hb y hy
      · cases h
  | .move _ _ _ _, uses, h => by simp only [rUses, Option.some.injEq] at h; subst h; simp
  | .fail _ _, uses, h => by simp only [rUses, Option.some.injEq] at h; subst h; simp

theorem rUsesAll_range (c : UCtx) : ∀ (body : List RStmt) (uses : List (Nat × LUse)),
    rUsesAll c body = some uses → ∀ y, y ∈ uses → y.1 < c.path.length
  | [], uses, h => by simp only [rUsesAll, Option.some.injEq] at h; subst h; simp
  | s :: rest, uses, h => by
    simp only [rUsesAll] at h
    split at h
    · rename_i a b ha hb
      simp only [Option.some.injEq] at h; subst h
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact rUses_range c s a ha y hy
      · exact rUsesAll_range c rest b hb y hy
    · cases h
end

section SimR
variable (fr : EFrame) (hfr : fr.Ok) (us : List (Nat × LUse)) (uc : UCtx) (ac : Ctx)
  (elists : List (Nat × REntity)) (hs : SOk fr us uc ac elists)
include hfr hs

omit hfr in
theorem path_ne {l0 : Nat} {q : List Nat} (hq : uc.path.drop 0 = l0 :: q) :
    (0 == fr.c.path.length) = false := by
  rw [← hs.path]
  simp at hq
  simp [hq]

/-- An aggregate member that is a member by identity of the aggregate read
as an entity. -/
theorem sim_as {s : RStmt} {s' : EStmt} {l0 : Nat} {q ch : List Nat} {cur cur' : AggVal}
    {E : Ent} {uses : List (Nat × LUse)}
    (hh : Here fr us uc elists 0 fr.r.lists (l0 :: q) ch (aggEnt fr.a) (aggEnt cur) E)
    (hu : eUses uc s' 0 false = some uses) (hsub : uses.Sublist us)
    (hfresh : (∃ j, (j, LUse.each) ∈ uses) → E = fr.x0)
    (hx : execE fr.r (aggREnt fr.r) fr.a fr.A (aggEnt fr.a) s' (aggEnt cur) = .ok (aggEnt cur'))
    (hfit : ∀ n, plainFits ac n s = true → oneFits ac n s' = true)
    (hout : ∀ u, rStep fr.c s u = eStep fr.c s' 0 false u) :
    SimOut fr uc 0 fr.r.lists (l0 :: q) ch (aggEnt cur') E uses (fun next => plainFits ac next s)
      (fun u => rStep fr.c s u) :=
  (sim_E fr hfr us uc ac elists hs s' 0 false (aggREnt fr.r) (l0 :: q) ch (aggEnt fr.a)
    (aggEnt cur) (aggEnt cur') E uses hh hu hsub hfresh hx).mono hfit hout

omit hfr hs in
/-- A list of the aggregate other than the one on the way. -/
theorem agg_other {l0 l : Nat} {q ch : List Nat} {cur : AggVal} {E : Ent} {f0 : Nat}
    {e0 : REntity}
    (hh : Here fr us uc elists 0 fr.r.lists (l0 :: q) ch (aggEnt fr.a) (aggEnt cur) E)
    (hl0 : fr.r.lists[l0]? = some (f0, e0)) (hl : l ≠ l0) (items : List Value) :
    entAt fr.r.lists (aggEnt (fr.r.setList cur l items)) (l0 :: q) ch = some E := by
  cases hfe : fr.r.lists[l]? with
  | none =>
    have : fr.r.setList cur l items = cur := by simp [RAggregate.setList, hfe]
    rw [this]; exact hh.now
  | some p =>
    obtain ⟨f, e⟩ := p
    have hff := lists_apart (hh.kctx.nodup (fun _ => True) fr.A uc) hfe hl0 hl
    rw [agg_setList hfe, entAt_items _ _ (aggEnt cur) l0 q ch f0 e0 hl0
      (setItems_items _ f f0 _ (Ne.symm hff))]
    exact hh.now

omit hfr hs in
theorem rSteps_cons (c : ECtx) (s : RStmt) (rest : List RStmt) (u : List Ty) :
    rStep.rSteps c (s :: rest) u =
      ((rStep c s u).1 ++ (rStep.rSteps c rest (rStep c s u).2.1).1,
       (rStep.rSteps c rest (rStep c s u).2.1).2.1,
       (rStep c s u).2.2 || (rStep.rSteps c rest (rStep c s u).2.1).2.2) := by
  simp [rStep.rSteps]

mutual
/-- **A member of the aggregate's body and its statements in the step.** -/
theorem esim_R : ∀ (s : RStmt) (l0 : Nat) (q ch : List Nat) (cur cur' : AggVal) (E : Ent)
    (uses : List (Nat × LUse)),
    Here fr us uc elists 0 fr.r.lists (l0 :: q) ch (aggEnt fr.a) (aggEnt cur) E →
    rUses uc s = some uses → uses.Sublist us →
    ((∃ j, (j, LUse.each) ∈ uses) → E = fr.x0) →
    execS fr.r fr.a fr.A s cur = .ok cur' →
    SimOut fr uc 0 fr.r.lists (l0 :: q) ch (aggEnt cur') E uses
      (fun next => plainFits ac next s) (fun u => rStep fr.c s u)
  | .move d ss t fill, l0, q, ch, cur, cur', E, uses, hh, hu, hsub, hfresh, hx => by
    have hfields : (aggEnt cur').fields = (aggEnt cur).fields := by
      simp only [execS] at hx
      split at hx
      · simp only [Except.ok.injEq] at hx; subst hx; rfl
      · cases hx
    apply out_same (fr := fr) (uc := uc) _ (fun u => by simp [rStep])
    rw [entAt_fields _ _ (aggEnt cur) _ _ (by simp) hfields]
    exact hh.now
  | .set f v, l0, q, ch, cur, cur', E, uses, hh, hu, hsub, hfresh, hx => by
    obtain ⟨i0, ch', f0, e0, _, _, rfl, hl0, _⟩ := hh.cons
    obtain ⟨hpf, _⟩ := hh.kctx.pfAt (fun _ => True) fr.A uc hl0
    have hne : f ≠ f0 := by intro hf; subst hf; simp [rUses, hpf] at hu
    simp only [execS, Except.ok.injEq] at hx
    subst hx
    apply out_same (fr := fr) (uc := uc) _ (fun u => by simp [rStep])
    rw [entAt_items _ _ (aggEnt cur) l0 q _ f0 e0 hl0 (by
      have : ¬ f = f0 := hne
      simp [aggEnt, Ent.items, List.getD_eq_getElem?_getD, this])]
    exact hh.now
  | .append f p, l0, q, ch, cur, cur', E, uses, hh, hu, hsub, hfresh, hx => by
    obtain ⟨i0, ch', f0, e0, _, _, rfl, hl0, _⟩ := hh.cons
    obtain ⟨hpf, _⟩ := hh.kctx.pfAt (fun _ => True) fr.A uc hl0
    have hne : f ≠ f0 := by intro hf; subst hf; simp [rUses, hpf] at hu
    simp only [execS, Except.ok.injEq] at hx
    subst hx
    apply out_same (fr := fr) (uc := uc) _ (fun u => by simp [rStep])
    rw [entAt_items _ _ (aggEnt cur) l0 q _ f0 e0 hl0 (by
      have : ¬ f = f0 := hne
      simp [aggEnt, Ent.items, List.getD_eq_getElem?_getD, this])]
    exact hh.now
  | .remove f p, l0, q, ch, cur, cur', E, uses, hh, hu, hsub, hfresh, hx => by
    obtain ⟨i0, ch', f0, e0, _, _, rfl, hl0, _⟩ := hh.cons
    obtain ⟨hpf, _⟩ := hh.kctx.pfAt (fun _ => True) fr.A uc hl0
    have hne : f ≠ f0 := by intro hf; subst hf; simp [rUses, hpf] at hu
    simp only [execS] at hx
    apply out_same (fr := fr) (uc := uc) _ (fun u => by simp [rStep])
    split at hx
    · simp only [Except.ok.injEq] at hx
      subst hx
      rw [entAt_items _ _ (aggEnt cur) l0 q _ f0 e0 hl0 (by
        have : ¬ f = f0 := hne
        simp [aggEnt, Ent.items, List.getD_eq_getElem?_getD, this])]
      exact hh.now
    · simp only [Except.ok.injEq] at hx
      subst hx
      exact hh.now
  | .add l p, l0, q, ch, cur, cur', E, uses, hh, hu, hsub, hfresh, hx => by
    obtain ⟨i0, ch', f0, e0, v, w, rfl, hl0, hv, hw, how, hlt, hget, hchild, hbefore⟩ := hh.cons
    simp only [execS] at hx
    split at hx
    · cases hx
    simp only [Except.ok.injEq] at hx
    subst hx
    by_cases hl : l = l0
    · subst hl
      simp only [rUses, hh.kctx.onPath (fun _ => True) fr.A uc l, beq_self_eq_true,
        ↓reduceIte] at hu
      split at hu
      · simp only [Option.some.injEq] at hu
        subst hu
        exact (whole_other (hs.one 0 hlt) (hsub.subset (by simp))
          (how.imp (fun ⟨k, hk, _⟩ => ⟨k, hk⟩) id)).elim
      · cases hu
    · apply out_same (fr := fr) (uc := uc) _ (fun u => by simp [rStep])
      exact agg_other fr us uc elists hh hl0 hl _
  | .drop l k g del rules, l0, q, ch, cur, cur', E, uses, hh, hu, hsub, hfresh, hx => by
    obtain ⟨i0, ch', f0, e0, v, w, rfl, hl0, hv, hw, how, hlt, hget, hchild, hbefore⟩ := hh.cons
    simp only [execS] at hx
    split at hx
    · cases hx
    split at hx
    · simp only [Except.ok.injEq] at hx
      subst hx
      by_cases hl : l = l0
      · subst hl
        simp only [rUses, hh.kctx.onPath (fun _ => True) fr.A uc l, beq_self_eq_true,
          ↓reduceIte, Option.some.injEq] at hu
        subst hu
        exact (whole_other (hs.one 0 hlt) (hsub.subset (by simp))
          (how.imp (fun ⟨k, hk, _⟩ => ⟨k, hk⟩) id)).elim
      · apply out_same (fr := fr) (uc := uc) _ (fun u => by simp [rStep])
        exact agg_other fr us uc elists hh hl0 hl _
    · cases hx
  | .atMove l k d ss t fill, l0, q, ch, cur, cur', E, uses, hh, hu, hsub, hfresh, hx => by
    cases hl : fr.r.lists[l]? with
    | none => simp [execS, RAggregate.entities, hl, findKey, findIdx] at hx
    | some p =>
      obtain ⟨f, e⟩ := p
      have hr := hh.inRange0 l (List.getElem?_eq_some_iff.mp hl).1
      have hp0 := path_ne fr us uc ac elists hs hh.kctx.path
      apply sim_as fr hfr us uc ac elists hs hh _ hsub hfresh (execS_atMove hl hx)
        (fun n _ => by simp [oneFits])
      · intro u
        have h1 : (fr.c.path.length == 1) = (0 + 1 == fr.c.path.length) := by
          simp [Bool.beq_comm]
        simp [rStep, eStep, hp0, h1]
      · rw [← hu]
        have h1 : (0 + 1 == uc.path.length) = (uc.path.length == 1) := by
          simp [Bool.beq_comm]
        simp only [eUses, rUses, hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h1]
  | .atSet l k f0 v, l0, q, ch, cur, cur', E, uses, hh, hu, hsub, hfresh, hx => by
    cases hl : fr.r.lists[l]? with
    | none => simp [execS, RAggregate.entities, hl, findKey, findIdx] at hx
    | some p =>
      obtain ⟨f, e⟩ := p
      have hr := hh.inRange0 l (List.getElem?_eq_some_iff.mp hl).1
      have hp0 := path_ne fr us uc ac elists hs hh.kctx.path
      apply sim_as fr hfr us uc ac elists hs hh _ hsub hfresh (execS_atSet hl hx)
        (fun n h => by simp only [plainFits, Bool.and_eq_true] at h; simp [oneFits, h.2])
      · intro u
        by_cases h1 : fr.c.path[0]? = some l <;> by_cases h2 : fr.c.path.length = 1 <;>
          simp [rStep, eStep, eStep_set, hp0, h1, h2, Bool.beq_comm, Eq.comm (a := 1)]
      · simp only [rUses] at hu
        simp only [eUses, hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split at hu
        · rename_i hon
          rw [if_pos hon]
          split at hu
          · cases hu
          · rename_i hc
            simp only [Option.some.injEq] at hu
            subst hu
            simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not, not_or, not_and, Decidable.not_not] at hc
            simp [eUses, hc.1]
            exact fun h1 => hc.2 h1.symm
        · rename_i hon
          rw [if_neg hon]
          exact hu
  | .atE l k x, l0, q, ch, cur, cur', E, uses, hh, hu, hsub, hfresh, hx => by
    cases hl : fr.r.lists[l]? with
    | none => simp [execS, RAggregate.entities, hl, findKey, findIdx] at hx
    | some p =>
      obtain ⟨f, e⟩ := p
      have hr := hh.inRange0 l (List.getElem?_eq_some_iff.mp hl).1
      have hp0 := path_ne fr us uc ac elists hs hh.kctx.path
      apply sim_as fr hfr us uc ac elists hs hh _ hsub hfresh (execS_atE hl hx)
        (fun n h => by simp only [plainFits, Bool.and_eq_true] at h; simp [oneFits, h.2])
      · intro u
        simp [rStep, eStep, hp0]
      · rw [← hu]
        simp [eUses, rUses, hr]
  | .forEach l body, l0, q, ch, cur, cur', E, uses, hh, hu, hsub, hfresh, hx => by
    cases hl : fr.r.lists[l]? with
    | none =>
      have hx' : cur' = cur := by
        simp only [execS, RAggregate.entities, hl, eachEntity, Except.ok.injEq] at hx
        rw [← hx]; simp [RAggregate.setList, hl]
      subst hx'
      obtain ⟨_, _, _, _, _, _, rfl, hl0, _⟩ := hh.cons
      have hne : l ≠ l0 := by intro h; subst h; rw [hl] at hl0; cases hl0
      apply out_same (fr := fr) (uc := uc) hh.now
      intro u
      have hpget : fr.c.path[0]? = some l0 := by
        have := congrArg (·[0]?) hh.kctx.path
        simp at this
        rw [← hs.path]; simpa using this
      simp [rStep, hpget, Ne.symm hne]
    | some p =>
      obtain ⟨f, e⟩ := p
      have hr := hh.inRange0 l (List.getElem?_eq_some_iff.mp hl).1
      have hp0 := path_ne fr us uc ac elists hs hh.kctx.path
      apply sim_as fr hfr us uc ac elists hs hh _ hsub hfresh (execS_forEach hl hx)
        (fun n h => by simp only [plainFits, Bool.and_eq_true] at h; simp [oneFits, h.2])
      · intro u
        simp [rStep, eStep, hp0]
      · rw [← hu]
        simp [eUses, rUses, hr]
  | .ite cond thn els, l0, q, ch, cur, cur', E, uses, hh, hu, hsub, hfresh, hx => by
    simp only [rUses] at hu
    split at hu
    · cases hu
    split at hu
    · rename_i a b ha hb
      simp only [Option.some.injEq] at hu
      subst hu
      simp only [execS] at hx
      split at hx
      · obtain ⟨E', htgt, hnt, _⟩ := esim_Rs thn l0 q ch cur cur' E a hh ha
          ((List.sublist_append_left a b).trans hsub)
          (fun ⟨j, hj⟩ => hfresh ⟨j, List.mem_append_left _ hj⟩) hx
        refine ⟨E', htgt, fun j h1 h2 h3 => hnt j h1 h2
          (fun y hy => h3 y (List.mem_append_left _ hy)), ?_⟩
        intro next u U0 L lets hfit
        simp [plainFits] at hfit
      · obtain ⟨E', htgt, hnt, _⟩ := esim_Rs els l0 q ch cur cur' E b hh hb
          ((List.sublist_append_right a b).trans hsub)
          (fun ⟨j, hj⟩ => hfresh ⟨j, List.mem_append_right _ hj⟩) hx
        refine ⟨E', htgt, fun j h1 h2 h3 => hnt j h1 h2
          (fun y hy => h3 y (List.mem_append_right _ hy)), ?_⟩
        intro next u U0 L lets hfit
        simp [plainFits] at hfit
    · cases hu
  | .fail _ _, l0, q, ch, cur, cur', E, uses, hh, hu, hsub, hfresh, hx => by
    simp [execS] at hx

theorem esim_Rs : ∀ (body : List RStmt) (l0 : Nat) (q ch : List Nat) (cur cur' : AggVal) (E : Ent)
    (uses : List (Nat × LUse)),
    Here fr us uc elists 0 fr.r.lists (l0 :: q) ch (aggEnt fr.a) (aggEnt cur) E →
    rUsesAll uc body = some uses → uses.Sublist us →
    ((∃ j, (j, LUse.each) ∈ uses) → E = fr.x0) →
    execSs fr.r fr.a fr.A body cur = .ok cur' →
    SimOut fr uc 0 fr.r.lists (l0 :: q) ch (aggEnt cur') E uses
      (fun next => body.all (plainFits ac next)) (fun u => rStep.rSteps fr.c body u)
  | [], l0, q, ch, cur, cur', E, uses, hh, hu, hsub, hfresh, hx => by
    simp only [execSs, Except.ok.injEq] at hx
    subst hx
    exact out_same (fr := fr) (uc := uc) hh.now (fun u => by simp [rStep.rSteps])
  | s :: rest, l0, q, ch, cur, cur', E, uses, hh, hu, hsub, hfresh, hx => by
    simp only [rUsesAll] at hu
    split at hu
    · rename_i a b ha hb
      simp only [Option.some.injEq] at hu
      subst hu
      simp only [execSs] at hx
      split at hx
      · rename_i mid hmid
        obtain ⟨E1, htgt1, hnt1, hstep1⟩ := esim_R s l0 q ch cur mid E a hh ha
          ((List.sublist_append_left a b).trans hsub)
          (fun ⟨j, hj⟩ => hfresh ⟨j, List.mem_append_left _ hj⟩) hmid
        have hfresh1 : (∃ j, (j, LUse.each) ∈ b) → E1 = fr.x0 := by
          intro ⟨j, hj⟩
          have hjr := rUsesAll_range uc rest b hb _ hj
          have hnone := each_alone (hs.one j hjr) hsub hj
          rw [hnt1 j (Nat.zero_le _) hjr hnone]
          exact hfresh ⟨j, List.mem_append_right _ hj⟩
        obtain ⟨E2, htgt2, hnt2, hstep2⟩ := esim_Rs rest l0 q ch mid cur' E1 b
          { hh with now := htgt1 } hb ((List.sublist_append_right a b).trans hsub) hfresh1 hx
        refine ⟨E2, htgt2, ?_, ?_⟩
        · intro j h1 h2 h3
          rw [hnt2 j h1 h2 (fun y hy => h3 y (List.mem_append_right _ hy)),
            hnt1 j h1 h2 (fun y hy => h3 y (List.mem_append_left _ hy))]
        · intro next u U0 L lets hfit hnext hF hinv hU0
          simp only [List.all_cons, Bool.and_eq_true] at hfit
          dsimp only
          rw [rSteps_cons]
          exact SimE.seq hU0 (hstep1 next u U0 L lets hfit.1 hnext hF hinv hU0)
            (fun u => rStep.rSteps fr.c rest u)
            (fun U0' L1 hlen hinv1 => hstep2 next _ U0' L1 lets hfit.2 hnext hF hinv1 hlen)
      · cases hx
    · cases hu
end

end SimR


/-! ## The body: lets and conditions -/

mutual
theorem dUses_range (c : UCtx) : ∀ (s : DStmt) (uses : List (Nat × LUse)),
    dUses c s = some uses → ∀ y, y ∈ uses → y.1 < c.path.length
  | .plain s, uses, h => rUses_range c s uses h
  | .letS _ _, uses, h => by
    simp only [dUses, Option.some.injEq] at h; subst h; simp
  | .ite cond thn els, uses, h => by
    simp only [dUses] at h
    split at h
    · cases h
    · split at h
      · rename_i a b ha hb
        simp only [Option.some.injEq] at h; subst h
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact dUsesAll_range c thn a ha y hy
        · exact dUsesAll_range c els b hb y hy
      · cases h
  | .ifData _ thn els, uses, h => by
    simp only [dUses] at h
    split at h
    · rename_i a b ha hb
      simp only [Option.some.injEq] at h; subst h
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact dUsesAll_range c thn a ha y hy
      · exact dUsesAll_range c els b hb y hy
    · cases h
  | .forEachD l _ body, uses, h => rUses_range c (.forEach l body) uses h

theorem dUsesAll_range (c : UCtx) : ∀ (body : List DStmt) (uses : List (Nat × LUse)),
    dUsesAll c body = some uses → ∀ y, y ∈ uses → y.1 < c.path.length
  | [], uses, h => by simp only [dUsesAll, Option.some.injEq] at h; subst h; simp
  | s :: rest, uses, h => by
    simp only [dUsesAll] at h
    split at h
    · rename_i a b ha hb
      simp only [Option.some.injEq] at h; subst h
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact dUses_range c s a ha y hy
      · exact dUsesAll_range c rest b hb y hy
    · cases h
end

theorem dStep_ite (c : ECtx) (cond : LExpr) (thn els : List DStmt) (u : List Ty) :
    dStep c (.ite cond thn els) u =
      ([.ifS (c.cond cond false u).1 (dSteps c thn (c.cond cond false u).2).1
          (dSteps c els (dSteps c thn (c.cond cond false u).2).2.1).1],
       (dSteps c els (dSteps c thn (c.cond cond false u).2).2.1).2.1,
       (dSteps c thn (c.cond cond false u).2).2.2 ||
         (dSteps c els (dSteps c thn (c.cond cond false u).2).2.1).2.2) := by
  simp [dStep]

theorem dStep_ifData (c : ECtx) (k : Nat) (thn els : List DStmt) (u : List Ty) :
    dStep c (.ifData k thn els) u =
      ([.ifS (.letVal k) (dSteps c thn u).1 (dSteps c els (dSteps c thn u).2.1).1],
       (dSteps c els (dSteps c thn u).2.1).2.1,
       (dSteps c thn u).2.2 || (dSteps c els (dSteps c thn u).2.1).2.2) := by
  simp [dStep]

theorem dSteps_cons (c : ECtx) (s : DStmt) (rest : List DStmt) (u : List Ty) :
    dSteps c (s :: rest) u =
      ((dStep c s u).1 ++ (dSteps c rest (dStep c s u).2.1).1,
       (dSteps c rest (dStep c s u).2.1).2.1,
       (dStep c s u).2.2 || (dSteps c rest (dStep c s u).2.1).2.2) := by
  simp [dSteps]

/-- What a member of the body leaves: the entity on the way after it,
which a member with no use down to it leaves as it was, and the step's
statements for it, from the let slots `lets` before to `lets'` after. -/
def DOut (fr : EFrame) (uc : UCtx) (ls : List (Nat × REntity)) (q ch : List Nat) (Cd' E : Ent)
    (uses : List (Nat × LUse)) (next' : Nat) (lets lets' : List Value)
    (out : List Ty → List SStmt × List Ty × Bool) : Prop :=
  ∃ E', entAt ls Cd' q ch = some E' ∧
    (∀ j, j < uc.path.length → (∀ y, y ∈ uses → y.1 ≠ j) → E' = E) ∧
    ∀ (u : List Ty) (U0 L : List Value),
      (∀ j, j < next' → fr.F.getD j .none = lets'.getD j .none) →
      EInv fr lets E L → U0.length = u.length → SimE fr (out u) u U0 L lets' E'

/-- The values of a `for each` (§7.12.13) and their statements in the
entity's step: the entity stays as it is. -/
theorem esim_lets (fr : EFrame) (hfr : fr.Ok) (l : Nat) (field : Nat) (ent : REntity)
    (hrl : fr.r.lists[l]? = some (field, ent)) (hf : field < fr.a.fields.length) (E : Ent) :
    ∀ (vals : List (Nat × Expr)) (ac : Ctx) (next next' : Nat) (lets lets' L : List Value),
      slotsFit ac vals next = some next' → next' ≤ fr.c.ok →
      workEach fr.call fr.PW (fr.r.entities fr.a l) lets vals = .ok lets' →
      EInv fr lets E L →
      ∃ L', (∀ U, runSs fr.evalI (fr.P0 ++ U) L
          (vals.map fun (k, e) => SStmt.letS k (.listMap (.field (.param 0) (fr.c.aLists.getD l 0)) e))
          = some L') ∧
        EInv fr lets' E L' ∧ ∀ j, fr.c.ok ≤ j → L'[j]? = L[j]?
  | [], _, next, next', lets, lets', L, _, _, hw, hinv => by
    simp only [workEach, Except.ok.injEq] at hw
    subst hw
    exact ⟨L, fun _ => by simp [runSs], hinv, fun _ _ => rfl⟩
  | (k, e) :: rest, ac, next, next', lets, lets', L, h, hok, hw, hinv => by
    simp only [slotsFit] at h
    split at h
    · rename_i hk
      have hm := slotsFit_mono ac rest (k + 1) next' h
      simp only [workEach] at hw
      obtain ⟨xs, hxs, hw⟩ := bind_ok hw
      have hfield : fr.c.aLists.getD l 0 = field := by
        rw [hfr.aLists]
        have hl : l < fr.r.lists.length := by
          cases Nat.lt_or_ge l fr.r.lists.length with
          | inl h' => exact h'
          | inr h' => simp [List.getElem?_eq_none h'] at hrl
        simp [List.getD_eq_getElem?_getD, hl] at hrl ⊢
        rw [hrl]
      have hev : eval fr.call fr.PW lets
          (.listMap (.field (.param 0) (fr.c.aLists.getD l 0)) e) = .ok (.list xs) := by
        rw [hfield]
        rw [entities_of hrl] at hxs
        have hget : fr.a.fields[field]? = some (fr.a.fields.getD field .none) := by
          simp [List.getD_eq_getElem?_getD, hf]
        simp only [eval, hfr.before, hget, bind, Except.bind, pure, Except.pure, hxs]
      have hkL : k < L.length := by have := hinv.len; omega
      obtain ⟨L', hrun, hinv', hsame⟩ := esim_lets fr hfr l field ent hrl hf E rest ac (k + 1)
        next' _ lets' _ h hok hw (hinv.setLet k (.list xs) (by omega))
      refine ⟨L', fun U => ?_, hinv', ?_⟩
      · simp only [List.map_cons]
        rw [runSs_let _ _ _ _ _ _ _ (hfr.value hinv _ _ hev U)]
        exact hrun U
      · intro j hj
        rw [hsame j hj]
        exact (setSlot_in L k _ hkL).2.2 j (by omega)
    · cases h

/-! ## The frame with a loop's values (§7.12.13)

Only the step's context reads the values of the loop it is in; everything
else about the frame stays. -/

/-- The frame inside `for each` with values `vals` over list `l`. -/
def EFrame.withVals (fr : EFrame) (vals : List (Nat × Expr)) (l : Nat) : EFrame :=
  { fr with c := { fr.c with vals := vals, vList := l } }

theorem SOk.withVals {fr : EFrame} {us : List (Nat × LUse)} {uc : UCtx} {ac : Ctx}
    {elists : List (Nat × REntity)} (h : SOk fr us uc ac elists) (vals : List (Nat × Expr))
    (l : Nat) : SOk (fr.withVals vals l) us uc ac elists :=
  ⟨h.path, h.n, h.acn, h.eF, h.eDims, h.aDims, h.clists, h.alists, h.aflen, h.inF, h.one⟩

theorem Here.withVals {fr : EFrame} {us : List (Nat × LUse)} {uc : UCtx}
    {elists : List (Nat × REntity)} {dep : Nat} {ls : List (Nat × REntity)} {q ch : List Nat}
    {Bd Cd E : Ent} (h : Here fr us uc elists dep ls q ch Bd Cd E) (vals : List (Nat × Expr))
    (l : Nat) : Here (fr.withVals vals l) us uc elists dep ls q ch Bd Cd E :=
  ⟨h.kctx, h.hdep, h.lists, h.sel, h.before, h.now⟩

theorem EInv.withVals {fr : EFrame} {lets : List Value} {E : Ent} {L : List Value}
    (h : EInv fr lets E L) (vals : List (Nat × Expr)) (l : Nat) :
    EInv (fr.withVals vals l) lets E L :=
  ⟨h.letsLen, h.sync, h.len, h.ok, h.field, h.tag, h.flen, h.dlen⟩

theorem EInv.ofVals {fr : EFrame} {vals : List (Nat × Expr)} {l : Nat} {lets : List Value}
    {E : Ent} {L : List Value} (h : EInv (fr.withVals vals l) lets E L) : EInv fr lets E L :=
  ⟨h.letsLen, h.sync, h.len, h.ok, h.field, h.tag, h.flen, h.dlen⟩

theorem SimE.ofVals {fr : EFrame} {vals : List (Nat × Expr)} {l : Nat}
    {out : List SStmt × List Ty × Bool} {u : List Ty} {U0 L lets : List Value} {E : Ent}
    (h : SimE (fr.withVals vals l) out u U0 L lets E) : SimE fr out u U0 L lets E := by
  obtain ⟨ks, U1, L', h1, h2, h3, h4, h5⟩ := h
  exact ⟨ks, U1, L', h1, h2, h3, h4.ofVals, h5⟩

section SimD
variable (fr : EFrame) (hfr : fr.Ok) (us : List (Nat × LUse)) (uc : UCtx) (ac : Ctx)
  (elists : List (Nat × REntity)) (hs : SOk fr us uc ac elists)
include hfr hs

mutual
/-- **A member of the action's body and its statements in the step.** -/
theorem esim_D : ∀ (s : DStmt) (next next' : Nat) (lets lets' : List Value) (rs : List RStmt)
    (l0 : Nat) (q ch : List Nat) (cur cur' : AggVal) (E : Ent) (uses : List (Nat × LUse)),
    Here fr us uc elists 0 fr.r.lists (l0 :: q) ch (aggEnt fr.a) (aggEnt cur) E →
    dUses uc s = some uses → uses.Sublist us →
    ((∃ j, (j, LUse.each) ∈ uses) → E = fr.x0) →
    fits ac s next = some next' → lets.length ≤ next → next' ≤ fr.c.ok →
    work fr.call fr.PW fr.r fr.a lets s = .ok (lets', rs) →
    execSs fr.r fr.a fr.A rs cur = .ok cur' →
    DOut fr uc fr.r.lists (l0 :: q) ch (aggEnt cur') E uses next' lets lets'
      (fun u => dStep fr.c s u)
  | .plain s0, next, next', lets, lets', rs, l0, q, ch, cur, cur', E, uses, hh, hu, hsub,
      hfresh, hfit, hlen, hok, hw, hx => by
    simp only [fits] at hfit
    split at hfit
    · rename_i hp
      simp only [Option.some.injEq] at hfit
      subst hfit
      simp only [work, Except.ok.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      rw [execSs_one] at hx
      obtain ⟨E', h1, hnt, hstep⟩ := esim_R fr hfr us uc ac elists hs s0 l0 q ch cur cur' E uses
        hh hu hsub hfresh hx
      exact ⟨E', h1, fun j h2 h3 => hnt j (Nat.zero_le _) h2 h3,
        fun u U0 L hF hinv hU0 => hstep next u U0 L lets hp hok hF hinv hU0⟩
    · cases hfit
  | .letS k e, next, next', lets, lets', rs, l0, q, ch, cur, cur', E, uses, hh, hu, hsub,
      hfresh, hfit, hlen, hok, hw, hx => by
    simp only [fits] at hfit
    split at hfit
    · rename_i hk
      simp only [Option.some.injEq] at hfit
      subst hfit
      simp only [work] at hw
      cases he : eval fr.call fr.PW lets e with
      | error f => simp [he, bind, Except.bind] at hw
      | ok v =>
        simp only [he, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        simp only [execSs, Except.ok.injEq] at hx
        subst hx
        refine ⟨E, hh.now, fun _ _ _ => rfl, ?_⟩
        intro u U0 L _ hinv _
        have hkL : k < L.length := by have := hinv.len; omega
        refine ⟨[], [], setSlot L k v, by simp [dStep], .nil, ?_, hinv.setLet k v (by omega), ?_⟩
        · intro U2
          show runSs fr.evalI _ L [.letS k e] = _
          rw [runSs_let _ _ _ _ _ _ _ (hfr.value hinv e v he _)]
          rfl
        · intro _ j hj
          exact (setSlot_in L k v hkL).2.2 j (by omega)
    · cases hfit
  | .ite cond thn els, next, next', lets, lets', rs, l0, q, ch, cur, cur', E, uses, hh, hu, hsub,
      hfresh, hfit, hlen, hok, hw, hx => by
    simp only [dUses] at hu
    split at hu
    · cases hu
    rename_i hcond
    split at hu
    · rename_i a b ha hb
      simp only [Option.some.injEq] at hu
      subst hu
      have hcok : condOk fr.r.dims.length fr.eDims false cond = true := by
        rw [← hs.aDims, ← hs.eDims]; simpa using hcond
      simp only [fits] at hfit
      split at hfit
      · rename_i n1 h1
        have hn1 := allFit_mono ac els n1 next' hfit
        simp only [work] at hw
        cases hb0 : evalOn fr.r fr.a none cond with
        | true =>
          rw [if_pos hb0] at hw
          cases ht : workAll fr.call fr.PW fr.r fr.a lets thn with
          | error f => simp [ht, bind, Except.bind] at hw
          | ok res =>
            obtain ⟨l1, t⟩ := res
            simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at hw
            obtain ⟨rfl, rfl⟩ := hw
            rw [execSs_one] at hx
            simp only [execS, hb0, ↓reduceIte] at hx
            obtain ⟨E', h1', hnt, hstep⟩ := esim_Ds thn next n1 lets l1 t l0 q ch cur cur' E a hh ha
              ((List.sublist_append_left a b).trans hsub)
              (fun ⟨j, hj⟩ => hfresh ⟨j, List.mem_append_left _ hj⟩) h1 hlen (by omega) ht hx
            refine ⟨E', h1', fun j h2 h3 => hnt j h2 (fun y hy => h3 y (List.mem_append_left _ hy)),
              ?_⟩
            intro u U0 L hF hinv hU0
            obtain ⟨ks0, Ve, hu1, hK0, heval⟩ := cond_evalE fr hfr cond false u U0 L hU0 none hcok
              (fun h => nomatch h) rfl
            simp only [hb0] at heval
            dsimp only
            rw [dStep_ite]
            exact simE_if fr hfr _ u _ ks0 U0 Ve L l1 E' hU0 hu1 hK0 true heval
              (dSteps fr.c thn) (dSteps fr.c els) (dSteps_ext fr.c thn) (dSteps_ext fr.c els)
              (fun _ U0' hlen => hstep _ U0' L (fun j hj => hF j (by omega)) hinv hlen)
              (fun h => nomatch h)
        | false =>
          rw [if_neg (by simp [hb0])] at hw
          cases ht : workAll fr.call fr.PW fr.r fr.a lets els with
          | error f => simp [ht, bind, Except.bind] at hw
          | ok res =>
            obtain ⟨l1, t⟩ := res
            simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at hw
            obtain ⟨rfl, rfl⟩ := hw
            rw [execSs_one] at hx
            simp only [execS, hb0, Bool.false_eq_true, ↓reduceIte] at hx
            have hle : next ≤ n1 := allFit_mono ac thn next n1 h1
            obtain ⟨E', h1', hnt, hstep⟩ := esim_Ds els n1 next' lets l1 t l0 q ch cur cur' E b hh hb
              ((List.sublist_append_right a b).trans hsub)
              (fun ⟨j, hj⟩ => hfresh ⟨j, List.mem_append_right _ hj⟩) hfit
              (by have := allFit_mono ac thn next n1 h1; omega) hok ht hx
            refine ⟨E', h1', fun j h2 h3 => hnt j h2 (fun y hy => h3 y (List.mem_append_right _ hy)),
              ?_⟩
            intro u U0 L hF hinv hU0
            obtain ⟨ks0, Ve, hu1, hK0, heval⟩ := cond_evalE fr hfr cond false u U0 L hU0 none hcok
              (fun h => nomatch h) rfl
            simp only [hb0] at heval
            dsimp only
            rw [dStep_ite]
            exact simE_if fr hfr _ u _ ks0 U0 Ve L l1 E' hU0 hu1 hK0 false heval
              (dSteps fr.c thn) (dSteps fr.c els) (dSteps_ext fr.c thn) (dSteps_ext fr.c els)
              (fun h => nomatch h)
              (fun _ U0' hlen => hstep _ U0' L hF hinv hlen)
      · cases hfit
    · cases hu
  | .ifData k thn els, next, next', lets, lets', rs, l0, q, ch, cur, cur', E, uses, hh, hu, hsub,
      hfresh, hfit, hlen, hok, hw, hx => by
    simp only [dUses] at hu
    split at hu
    · rename_i a b ha hb
      simp only [Option.some.injEq] at hu
      subst hu
      simp only [fits] at hfit
      split at hfit
      · split at hfit
        · rename_i n1 h1
          have hn1 := allFit_mono ac els n1 next' hfit
          have hle : next ≤ n1 := allFit_mono ac thn next n1 h1
          simp only [work] at hw
          split at hw
          · rename_i hkv
            obtain ⟨E', h1', hnt, hstep⟩ := esim_Ds thn next n1 lets lets' rs l0 q ch cur cur' E a
              hh ha ((List.sublist_append_left a b).trans hsub)
              (fun ⟨j, hj⟩ => hfresh ⟨j, List.mem_append_left _ hj⟩) h1 hlen (by omega) hw hx
            refine ⟨E', h1', fun j h2 h3 => hnt j h2 (fun y hy => h3 y (List.mem_append_left _ hy)),
              ?_⟩
            intro u U0 L hF hinv hU0
            have heval : ∀ U2, fr.evalI (fr.P0 ++ (U0 ++ [] ++ U2)) L (.letVal k) =
                some (.bool true) := fun U2 => hfr.letVal _ L k _ (hinv.lets k _ hkv)
            dsimp only
            rw [dStep_ifData]
            exact simE_if fr hfr _ u u [] U0 [] L lets' E' hU0 (by simp) .nil true heval
              (dSteps fr.c thn) (dSteps fr.c els) (dSteps_ext fr.c thn) (dSteps_ext fr.c els)
              (fun _ U0' hlen => hstep _ U0' L (fun j hj => hF j (by omega)) hinv hlen)
              (fun h => nomatch h)
          · rename_i hkv
            obtain ⟨E', h1', hnt, hstep⟩ := esim_Ds els n1 next' lets lets' rs l0 q ch cur cur' E b
              hh hb ((List.sublist_append_right a b).trans hsub)
              (fun ⟨j, hj⟩ => hfresh ⟨j, List.mem_append_right _ hj⟩) hfit
              (by have := allFit_mono ac thn next n1 h1; omega) hok hw hx
            refine ⟨E', h1', fun j h2 h3 => hnt j h2 (fun y hy => h3 y (List.mem_append_right _ hy)),
              ?_⟩
            intro u U0 L hF hinv hU0
            have heval : ∀ U2, fr.evalI (fr.P0 ++ (U0 ++ [] ++ U2)) L (.letVal k) =
                some (.bool false) := fun U2 => hfr.letVal _ L k _ (hinv.lets k _ hkv)
            dsimp only
            rw [dStep_ifData]
            exact simE_if fr hfr _ u u [] U0 [] L lets' E' hU0 (by simp) .nil false heval
              (dSteps fr.c thn) (dSteps fr.c els) (dSteps_ext fr.c thn) (dSteps_ext fr.c els)
              (fun h => nomatch h)
              (fun _ U0' hlen => hstep _ U0' L hF hinv hlen)
          · cases hw
        · cases hfit
      · cases hfit
    · cases hu

  | .forEachD l vals body, next, next', lets, lets', rs, l0, q, ch, cur, cur', E, uses, hh, hu,
      hsub, hfresh, hfit, hlen, hok, hw, hx => by
    simp only [fits] at hfit
    split at hfit
    · rename_i n1 h1
      split at hfit
      · rename_i hp
        simp only [Option.some.injEq] at hfit
        subst hfit
        simp only [work] at hw
        obtain ⟨l1, he, hw⟩ := bind_ok hw
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        rw [execSs_one] at hx
        simp only [dUses] at hu
        obtain ⟨E', h1', hnt, hstep⟩ := esim_R fr hfr us uc ac elists hs (.forEach l body) l0 q ch
          cur cur' E uses hh hu hsub hfresh hx
        refine ⟨E', h1', fun j h2 h3 => hnt j (Nat.zero_le _) h2 h3, ?_⟩
        intro u U0 L hF hinv hU0
        have hp' := hp
        simp only [plainFits, Bool.and_eq_true, decide_eq_true_eq] at hp'
        obtain ⟨⟨hf, hl⟩, _⟩ := hp'
        rw [hs.alists] at hf hl
        simp only [List.length_map] at hl
        have hrl : fr.r.lists[l]? = some ((fr.r.lists[l]).1, (fr.r.lists[l]).2) := by
          simp [List.getElem?_eq_getElem hl]
        have hf' : (fr.r.lists[l]).1 < fr.a.fields.length := by
          rw [← hs.aflen]
          simpa [List.getD_eq_getElem?_getD, hl] using hf
        obtain ⟨L1, hrun, hinv1, hsame⟩ := esim_lets fr hfr l _ _ hrl hf' E vals ac next _ lets l1 L
          h1 hok he hinv
        -- The loop's members read the values just worked out (§7.12.13).
        obtain ⟨_, _, _, hmem⟩ := workEach_spec ac fr.call fr.PW (fr.r.entities fr.a l) vals next _
          lets l1 h1 hlen he
        have hfr' : (fr.withVals vals l).Ok :=
          { agrees := hfr.agrees, pw := hfr.pw, plen := hfr.plen, arg := hfr.arg,
            slot := hfr.slot, atag := hfr.atag, etag := hfr.etag, bool := hfr.bool,
            tvf := hfr.tvf, before := hfr.before, aLists := hfr.aLists, efield := hfr.efield,
            whole := hfr.whole, x0len := hfr.x0len, top := hfr.top, nested := hfr.nested,
            ents := hfr.ents, under := hfr.under, aRoot := hfr.aRoot
            each := by
              intro _ k e hke
              obtain ⟨hk, lk, xs, hlk, hhold, hxs, hslot⟩ := hmem k e (lookup_mem vals k e hke)
              refine ⟨lk, xs, hlk, ?_, hxs, ?_⟩
              · intro i v hi
                have hil : i < lk.length := (List.getElem?_eq_some_iff.mp hi).1
                have hv := hhold i v hi
                show fr.F.getD i .none = v
                rw [hF i (by omega)]
                simp [List.getD_eq_getElem?_getD, hv]
              · show fr.F.getD k .none = .list xs
                rw [hF k hk, hslot] }
        obtain ⟨E'', h1'', _, hstep'⟩ := esim_R (fr.withVals vals l)
          hfr' us uc ac elists (hs.withVals vals l) (.forEach l body) l0 q ch cur cur' E uses
          (hh.withVals vals l) hu hsub hfresh hx
        have hEE : E' = E'' := Option.some.inj (h1'.symm.trans h1'')
        subst hEE
        have := SimE.seq (o1 := (vals.map fun (k, e) =>
            SStmt.letS k (.listMap (.field (.param 0) (fr.c.aLists.getD l 0)) e), u, false)) hU0
          ⟨[], [], L1, by simp, .nil, fun U2 => by simpa using hrun (U0 ++ U2), hinv1,
            fun _ => hsame⟩
          (fun u => rStep { fr.c with vals := vals, vList := l } (.forEach l body) u)
          (fun U0' L2 hl' hinv2 => (hstep' _ u U0' L2 l1 hp hok hF (hinv2.withVals vals l) hl').ofVals)
        simpa [dStep] using this
      · cases hfit
    · cases hfit


theorem esim_Ds : ∀ (ds : List DStmt) (next next' : Nat) (lets lets' : List Value)
    (rs : List RStmt) (l0 : Nat) (q ch : List Nat) (cur cur' : AggVal) (E : Ent)
    (uses : List (Nat × LUse)),
    Here fr us uc elists 0 fr.r.lists (l0 :: q) ch (aggEnt fr.a) (aggEnt cur) E →
    dUsesAll uc ds = some uses → uses.Sublist us →
    ((∃ j, (j, LUse.each) ∈ uses) → E = fr.x0) →
    allFit ac ds next = some next' → lets.length ≤ next → next' ≤ fr.c.ok →
    workAll fr.call fr.PW fr.r fr.a lets ds = .ok (lets', rs) →
    execSs fr.r fr.a fr.A rs cur = .ok cur' →
    DOut fr uc fr.r.lists (l0 :: q) ch (aggEnt cur') E uses next' lets lets'
      (fun u => dSteps fr.c ds u)
  | [], next, next', lets, lets', rs, l0, q, ch, cur, cur', E, uses, hh, hu, hsub, hfresh,
      hfit, hlen, hok, hw, hx => by
    simp only [workAll, Except.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    simp only [execSs, Except.ok.injEq] at hx
    subst hx
    exact ⟨E, hh.now, fun _ _ _ => rfl, fun u U0 L _ hinv _ => SimE.nil hinv⟩
  | s :: rest, next, next', lets, lets', rs, l0, q, ch, cur, cur', E, uses, hh, hu, hsub,
      hfresh, hfit, hlen, hok, hw, hx => by
    simp only [dUsesAll] at hu
    split at hu
    · rename_i a b ha hb
      simp only [Option.some.injEq] at hu
      subst hu
      simp only [allFit] at hfit
      split at hfit
      · rename_i n1 h1
        have hn1 := allFit_mono ac rest n1 next' hfit
        simp only [workAll] at hw
        cases hs1 : work fr.call fr.PW fr.r fr.a lets s with
        | error f => simp [hs1, bind, Except.bind] at hw
        | ok res =>
          obtain ⟨l1, here⟩ := res
          simp only [hs1, bind, Except.bind] at hw
          cases hr : workAll fr.call fr.PW fr.r fr.a l1 rest with
          | error f => simp [hr] at hw
          | ok res2 =>
            obtain ⟨l2, more⟩ := res2
            simp only [hr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
            obtain ⟨rfl, rfl⟩ := hw
            obtain ⟨mid, hx1, hx2⟩ := execSs_append _ _ _ here more cur cur' hx
            obtain ⟨E1, ht1, hnt1, hstep1⟩ := esim_D s next n1 lets l1 here l0 q ch cur mid E a hh
              ha ((List.sublist_append_left a b).trans hsub)
              (fun ⟨j, hj⟩ => hfresh ⟨j, List.mem_append_left _ hj⟩) h1 hlen (by omega) hs1 hx1
            have hfresh1 : (∃ j, (j, LUse.each) ∈ b) → E1 = fr.x0 := by
              intro ⟨j, hj⟩
              have hjr := dUsesAll_range uc rest b hb _ hj
              have hnone := each_alone (hs.one j hjr) hsub hj
              rw [hnt1 j hjr hnone]
              exact hfresh ⟨j, List.mem_append_right _ hj⟩
            obtain ⟨E2, ht2, hnt2, hstep2⟩ := esim_Ds rest n1 next' l1 l2 more l0 q ch mid cur' E1
              b { hh with now := ht1 } hb ((List.sublist_append_right a b).trans hsub) hfresh1
              hfit (work_len ac fr.call fr.PW fr.r fr.a s next n1 lets l1 here h1 hlen hs1) hok hr hx2
            refine ⟨E2, ht2, ?_, ?_⟩
            · intro j h2 h3
              rw [hnt2 j h2 (fun y hy => h3 y (List.mem_append_right _ hy)),
                hnt1 j h2 (fun y hy => h3 y (List.mem_append_left _ hy))]
            · intro u U0 L hF hinv hU0
              dsimp only
              rw [dSteps_cons]
              exact SimE.seq hU0
                (hstep1 u U0 L (fun j hj => by
                  rw [hF j (by omega)]
                  exact workAll_frame ac fr.call fr.PW fr.r fr.a rest n1 next' l1 l2 more
                    hfit hr j hj) hinv hU0)
                (fun u => dSteps fr.c rest u)
                (fun U0' L1 hlen hinv1 => hstep2 _ U0' L1 hF hinv1 hlen)
      · cases hfit
    · cases hu
end

end SimD

end Entia.Verify
