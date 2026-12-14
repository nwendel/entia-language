import Entia.Core.VerifyAction

/-!
# Entity steps: a valid step means the invariant holds (SPEC.md §7.45.7, V2d)

`Entia.Verify.entityStep` states, per change action and per owned list on
the way down from the aggregate (`path`), a step about one entity of that
list. This file proves that a valid step means what §7.45.2 promises:
every entity of that list after the action, as `Entia.Run.execD` runs it,
keeps the invariants of its entity (`entity_sound`), for an action whose
body `Entia.Verify.pathFits` covers (the audit checks it of every action).

The proof has two halves. `Kept` (this part): every entity of the list
after the action is one that was there before, one inside an argument,
or one the action reached by identity or `for each` on every list on the
way (`SelFrom`). The second half shows that the step follows such an
entity exactly.
-/

namespace Entia.Verify
open Entia.Core Entia.Run

/-- The aggregate read as an entity: its fields and dimensions. -/
def aggEnt (a : AggVal) : Ent := { fields := a.fields, dims := a.dims }

/-- The entity at `chain` (a position per list, from 0) down `path` inside
`x`, whose owned lists are `lists`. -/
def entAt : List (Nat × REntity) → Ent → List Nat → List Nat → Option Ent
  | _, x, [], [] => some x
  | lists, x, l :: p, i :: ch =>
    match lists[l]? with
    | some (f, e) =>
      match (x.items f)[i]? with
      | some v => entAt e.lists v.toEnt p ch
      | none => none
    | none => none
  | _, _, [], _ :: _ => none
  | _, _, _ :: _, [] => none

/-- The action reached the entity at `chain` on every list down `path`
from depth `dep`, `b` being what holds the first list before the action:
by one identity that names it, or by `for each`. -/
def SelFrom (us : List (Nat × LUse)) (args : List Value) :
    Nat → List (Nat × REntity) → Ent → List Nat → List Nat → Prop
  | _, _, _, [], [] => True
  | dep, ls, b, l :: q, i :: ch => ∃ f e v, ls[l]? = some (f, e) ∧ (b.items f)[i]? = some v ∧
      ((∃ k, (dep, LUse.key k) ∈ us ∧ findKey e (b.items f) (Run.arg args k) = some i) ∨
        (dep, LUse.each) ∈ us) ∧
      SelFrom us args (dep + 1) e.lists v.toEnt q ch
  | _, _, _, [], _ :: _ => False
  | _, _, _, _ :: _, [] => False

/-- The entities down `q` inside an argument added to a list on the way
keep `G`. -/
def ArgsG (G : Ent → Prop) (args : List Value) (n : Nat) : List (Nat × REntity) → List Nat → Prop
  | _, [] => True
  | ls, l :: q => ∀ f e, ls[l]? = some (f, e) →
      (∀ k, k < n → ∀ ch x, entAt e.lists (Run.arg args k).toEnt q ch = some x → G x) ∧
      ArgsG G args n e.lists q

/-! ## Lemmas on `entAt` -/

theorem entAt_cons (ls : List (Nat × REntity)) (x : Ent) (l : Nat) (q : List Nat) (i : Nat)
    (ch : List Nat) (f : Nat) (e : REntity) (h : ls[l]? = some (f, e)) :
    entAt ls x (l :: q) (i :: ch) =
      match (x.items f)[i]? with
      | some v => entAt e.lists v.toEnt q ch
      | none => none := by
  simp [entAt, h]

theorem entAt_items (ls : List (Nat × REntity)) (x y : Ent) (l : Nat) (q ch : List Nat)
    (f : Nat) (e : REntity) (h : ls[l]? = some (f, e)) (hxy : x.items f = y.items f) :
    entAt ls x (l :: q) ch = entAt ls y (l :: q) ch := by
  cases ch with
  | nil => simp [entAt]
  | cons i ch => rw [entAt_cons _ _ _ _ _ _ f e h, entAt_cons _ _ _ _ _ _ f e h, hxy]

/-- Below an entity, only its fields count. -/
theorem entAt_fields (ls : List (Nat × REntity)) (x y : Ent) (q ch : List Nat)
    (hq : q ≠ []) (hxy : x.fields = y.fields) : entAt ls x q ch = entAt ls y q ch := by
  cases q with
  | nil => exact absurd rfl hq
  | cons l q =>
    cases hl : ls[l]? with
    | none => cases ch <;> simp [entAt, hl]
    | some p =>
      obtain ⟨f, e⟩ := p
      exact entAt_items ls x y l q ch f e hl (by simp [Ent.items, hxy])

theorem nodup_map_inj {α β : Type} (g : α → β) : ∀ (xs : List α), (xs.map g).Nodup →
    ∀ (i j : Nat) (x y : α), xs[i]? = some x → xs[j]? = some y → g x = g y → i = j
  | [], _, i, j, x, y, h, _, _ => by simp at h
  | z :: zs, hnd, i, j, x, y, hx, hy, hg => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    obtain ⟨hz, hnd⟩ := hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        simp only [List.getElem?_cons_succ] at hy
        subst hx
        exact absurd ⟨y, List.mem_of_getElem? hy, hg.symm⟩ hz
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
        simp only [List.getElem?_cons_succ] at hx
        subst hy
        exact absurd ⟨x, List.mem_of_getElem? hx, hg⟩ hz
      | succ j =>
        simp only [List.getElem?_cons_succ] at hx hy
        rw [nodup_map_inj g zs hnd i j x y hx hy hg]

/-- The fields of two owned lists of a list of distinct fields differ. -/
theorem lists_apart {ls : List (Nat × REntity)} (hnd : (ls.map (·.1)).Nodup) {l l' f f' : Nat}
    {e e' : REntity} (h : ls[l]? = some (f, e)) (h' : ls[l']? = some (f', e')) (hne : l ≠ l') :
    f ≠ f' := fun hff => hne (nodup_map_inj (·.1) ls hnd l l' _ _ h h' (by simp [hff]))

theorem setItems_items (x : Ent) (f g : Nat) (items : List Value) (hg : g ≠ f) :
    (x.setItems f items).items g = x.items g := by
  have : ¬ f = g := fun h => hg h.symm
  simp [Ent.setItems, Ent.items, List.getD_eq_getElem?_getD, this]

theorem setItems_same (x : Ent) (f : Nat) (items : List Value) (hf : f < x.fields.length) :
    (x.setItems f items).items f = items := by
  simp [Ent.setItems, Ent.items, List.getD_eq_getElem?_getD, hf, Value.items]


theorem setItems_items_eq (x : Ent) (f : Nat) (items : List Value) :
    (x.setItems f items).items f = if f < x.fields.length then items else x.items f := by
  split
  · rename_i h; exact setItems_same x f items h
  · rename_i h
    have : x.fields.set f (.list items) = x.fields := List.set_eq_of_length_le (by omega)
    simp [Ent.setItems, Ent.items, this]

theorem toEnt_toValue' (e : Ent) : e.toValue.toEnt = e := rfl

theorem list_lookup {ls : List (Nat × REntity)} {l f : Nat} {e : REntity}
    (h : ls[l]? = some (f, e)) : ls.getD l (0, {}) = (f, e) := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getElem?_append_last {α : Type} (xs : List α) (y : α) (i : Nat) (z : α)
    (h : (xs ++ [y])[i]? = some z) : xs[i]? = some z ∨ (i = xs.length ∧ z = y) := by
  by_cases hi : i < xs.length
  · left; rw [List.getElem?_append_left hi] at h; exact h
  · right
    rw [List.getElem?_append_right (by omega)] at h
    have : i - xs.length = 0 := by
      cases hh : i - xs.length with
      | zero => rfl
      | succ m => rw [hh] at h; simp at h
    rw [this] at h
    simp at h
    exact ⟨by omega, h.symm⟩

theorem getElem?_eraseIdx_of {α : Type} (xs : List α) (k i : Nat) (z : α)
    (h : (xs.eraseIdx k)[i]? = some z) : xs[i]? = some z ∨ xs[i + 1]? = some z := by
  rw [List.getElem?_eraseIdx] at h
  split at h
  · left; exact h
  · right; exact h

theorem getElem?_set_of {α : Type} (xs : List α) (k i : Nat) (w z : α)
    (h : (xs.set k w)[i]? = some z) : (i ≠ k ∧ xs[i]? = some z) ∨ (i = k ∧ z = w ∧ k < xs.length) := by
  rw [List.getElem?_set] at h
  by_cases hik : k = i
  · subst hik
    right
    by_cases hl : k < xs.length
    · simp [hl] at h
      exact ⟨rfl, h.symm, hl⟩
    · simp [hl] at h
  · left
    simp [hik] at h
    exact ⟨fun e => hik e.symm, h⟩

theorem eachIn_get (run : Ent → Except Failure Ent) :
    ∀ (vs out : List Value), eachIn run vs = .ok out → ∀ (j : Nat) (w : Value), out[j]? = some w →
      ∃ v e, vs[j]? = some v ∧ run v.toEnt = .ok e ∧ w = e.toValue
  | [], out, h, j, w, hw => by
    simp only [eachIn, Except.ok.injEq] at h
    subst h; simp at hw
  | v :: rest, out, h, j, w, hw => by
    simp only [eachIn] at h
    split at h
    · cases h
    · rename_i e he
      split at h
      · cases h
      · rename_i done hdone
        simp only [Except.ok.injEq] at h
        subst h
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hw
          exact ⟨v, e, rfl, he, hw.symm⟩
        | succ j =>
          simp only [List.getElem?_cons_succ] at hw ⊢
          exact eachIn_get run rest done hdone j w hw

theorem eachEntity_eq (r : RAggregate) (ent : REntity) (a : AggVal) (args : List Value)
    (body : List EStmt) : ∀ vs, eachEntity r ent a args body vs =
      eachIn (fun v => execEs r ent a args v body v) vs
  | [] => rfl
  | v :: rest => by
    simp only [eachEntity, eachIn, eachEntity_eq r ent a args body rest]

theorem findKey_lt (e : REntity) (items : List Value) (key : Value) (i : Nat)
    (h : findKey e items key = some i) : i < items.length := findIdx_lt _ items i h

/-! ## Every entity after the action is kept, added or reached -/

section Kept
variable (G : Ent → Prop) (us : List (Nat × LUse)) (r : RAggregate) (a : AggVal)
  (args : List Value) (uc : UCtx)

/-- What `Kept` says of `A` at depth `dep`, `b` being what it was before the
action: an entity down `q` is good, or one the action reached. -/
def KeptAt (dep : Nat) (ls : List (Nat × REntity)) (b A : Ent) (q : List Nat) : Prop :=
  ∀ ch x, entAt ls A q ch = some x → G x ∨ SelFrom us args dep ls b q ch

/-- What holds at depth `dep` of the way, below `b` before the action. -/
structure KCtx (dep : Nat) (ls : List (Nat × REntity)) (q : List Nat) (b : Ent) : Prop where
  path : uc.path.drop dep = q
  pf : uc.pf.drop dep = pathFields ls q
  counts : uc.counts.drop dep = pathCounts ls q
  apart : listsApart ls q = true
  argsG : ArgsG G args uc.n ls q
  before : ∀ ch x, entAt ls b q ch = some x → G x

theorem KCtx.child {dep : Nat} {ls : List (Nat × REntity)} {l : Nat} {q : List Nat} {b : Ent}
    (h : KCtx G args uc dep ls (l :: q) b) {f : Nat} {e : REntity} (hl : ls[l]? = some (f, e))
    {i : Nat} {v : Value} (hv : (b.items f)[i]? = some v) :
    KCtx G args uc (dep + 1) e.lists q v.toEnt where
  path := by rw [← List.drop_drop, h.path]; rfl
  pf := by rw [← List.drop_drop, h.pf]; simp [pathFields, hl]
  counts := by rw [← List.drop_drop, h.counts]; simp [pathCounts, hl]
  apart := by
    have := h.apart
    simp only [listsApart, hl, Bool.and_eq_true] at this
    exact this.2
  argsG := (h.argsG f e hl).2
  before := by
    intro ch x hx
    apply h.before (i :: ch) x
    rw [entAt_cons _ _ _ _ _ _ f e hl, hv]
    exact hx

theorem KCtx.onPath {dep : Nat} {ls : List (Nat × REntity)} {l0 : Nat} {q : List Nat} {b : Ent}
    (h : KCtx G args uc dep ls (l0 :: q) b) (l : Nat) : onPath uc.path dep l = (l == l0) := by
  have hp := h.path
  have hlt : dep < uc.path.length := by
    have := congrArg List.length hp; simp at this; omega
  have hget : uc.path[dep]? = some l0 := by
    have := congrArg (·[0]?) hp
    simpa [List.getElem?_drop] using this
  have he : uc.path[dep] = l0 := by
    rw [List.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
  by_cases hl : l = l0
  · subst hl; simp [Verify.onPath, hlt, he]
  · have : ¬ l0 = l := fun e => hl e.symm
    have h1 : (l0 == l) = false := by simpa using this
    have h2 : (l == l0) = false := by simpa using hl
    simp [Verify.onPath, hlt, he, h1, h2]

theorem KCtx.pfAt {dep : Nat} {ls : List (Nat × REntity)} {l0 : Nat} {q : List Nat} {b : Ent}
    (h : KCtx G args uc dep ls (l0 :: q) b) {f : Nat} {e : REntity} (hl : ls[l0]? = some (f, e)) :
    uc.pf[dep]? = some f ∧ dep < uc.path.length := by
  have hp := h.pf
  have hlt : dep < uc.path.length := by
    have := congrArg List.length h.path; simp at this; omega
  have := congrArg (·[0]?) hp
  simp [List.getElem?_drop, pathFields, hl] at this
  exact ⟨this, hlt⟩

theorem KCtx.inRange {dep : Nat} {ls : List (Nat × REntity)} {l0 : Nat} {q : List Nat} {b : Ent}
    (h : KCtx G args uc dep ls (l0 :: q) b) (l : Nat) (hr : uc.inRange dep l = true) :
    l < ls.length := by
  have hlt : dep < uc.path.length := by
    have := congrArg List.length h.path; simp at this; omega
  have hc := congrArg (·[0]?) h.counts
  simp [List.getElem?_drop, pathCounts] at hc
  simp [UCtx.inRange, List.getD_eq_getElem?_getD, hc] at hr
  exact hr.resolve_left (by omega)

theorem KCtx.nodup {dep : Nat} {ls : List (Nat × REntity)} {l0 : Nat} {q : List Nat} {b : Ent}
    (h : KCtx G args uc dep ls (l0 :: q) b) : (ls.map (·.1)).Nodup := by
  have := h.apart
  simp only [listsApart, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

/-- An entity whose list on the way kept its items keeps what it had. -/
theorem kept_items {dep : Nat} {ls : List (Nat × REntity)} {b A' : Ent} {l0 : Nat}
    {q : List Nat} {f0 : Nat} {e0 : REntity} (hl0 : ls[l0]? = some (f0, e0))
    (h : ∀ (j : Nat) (w : Value), (A'.items f0)[j]? = some w → ∀ ch x, entAt e0.lists w.toEnt q ch = some x →
      G x ∨ SelFrom us args dep ls b (l0 :: q) (j :: ch)) :
    KeptAt G us args dep ls b A' (l0 :: q) := by
  intro ch x hx
  cases ch with
  | nil => simp [entAt] at hx
  | cons j ch =>
    rw [entAt_cons _ _ _ _ _ _ f0 e0 hl0] at hx
    split at hx
    · rename_i w hw
      exact h j w hw ch x hx
    · cases hx

theorem kept_of {dep : Nat} {ls : List (Nat × REntity)} {b A : Ent} {l0 : Nat}
    {q : List Nat} {f0 : Nat} {e0 : REntity} (hl0 : ls[l0]? = some (f0, e0))
    (hA : KeptAt G us args dep ls b A (l0 :: q)) :
    ∀ (j : Nat) (w : Value), (A.items f0)[j]? = some w → ∀ ch x, entAt e0.lists w.toEnt q ch = some x →
      G x ∨ SelFrom us args dep ls b (l0 :: q) (j :: ch) := by
  intro j w hw ch x hx
  apply hA (j :: ch) x
  rw [entAt_cons _ _ _ _ _ _ f0 e0 hl0, hw]
  exact hx

theorem kept_same {dep : Nat} {ls : List (Nat × REntity)} {b A A' : Ent} {l0 : Nat}
    {q : List Nat} {f0 : Nat} {e0 : REntity} (hl0 : ls[l0]? = some (f0, e0))
    (hsame : A'.items f0 = A.items f0) (hA : KeptAt G us args dep ls b A (l0 :: q)) :
    KeptAt G us args dep ls b A' (l0 :: q) :=
  kept_items G us args hl0 fun j w hw => kept_of G us args hl0 hA j w (hsame ▸ hw)

/-- Items from the list before the action, or arguments. -/
theorem kept_fresh {dep : Nat} {ls : List (Nat × REntity)} {b A' : Ent} {l0 : Nat}
    {q : List Nat} {f0 : Nat} {e0 : REntity} (hk : KCtx G args uc dep ls (l0 :: q) b)
    (hl0 : ls[l0]? = some (f0, e0))
    (h : ∀ (j : Nat) (w : Value), (A'.items f0)[j]? = some w →
      (∃ j' : Nat, (b.items f0)[j']? = some w) ∨ (∃ k, k < uc.n ∧ w = Run.arg args k)) :
    KeptAt G us args dep ls b A' (l0 :: q) := by
  apply kept_items G us args hl0
  intro j w hw ch x hx
  left
  rcases h j w hw with ⟨j', hj'⟩ | ⟨k, hk', rfl⟩
  · apply hk.before (j' :: ch) x
    rw [entAt_cons _ _ _ _ _ _ f0 e0 hl0, hj']
    exact hx
  · exact (hk.argsG f0 e0 hl0).1 k hk' ch x hx

theorem sel_up {dep : Nat} {ls : List (Nat × REntity)} {b : Ent} {l0 i : Nat} {q ch : List Nat}
    {f0 : Nat} {e0 : REntity} {v : Value} (hl0 : ls[l0]? = some (f0, e0))
    (hv : (b.items f0)[i]? = some v)
    (how : (∃ k, (dep, LUse.key k) ∈ us ∧ findKey e0 (b.items f0) (Run.arg args k) = some i) ∨
      (dep, LUse.each) ∈ us)
    (h : SelFrom us args (dep + 1) e0.lists v.toEnt q ch) :
    SelFrom us args dep ls b (l0 :: q) (i :: ch) := ⟨f0, e0, v, hl0, hv, how, h⟩

theorem sel_down {dep : Nat} {ls : List (Nat × REntity)} {b : Ent} {l0 i : Nat} {q ch : List Nat}
    {f0 : Nat} {e0 : REntity} {v : Value} (hl0 : ls[l0]? = some (f0, e0))
    (hv : (b.items f0)[i]? = some v) (h : SelFrom us args dep ls b (l0 :: q) (i :: ch)) :
    SelFrom us args (dep + 1) e0.lists v.toEnt q ch := by
  obtain ⟨f, e, v', hl, hv', _, hs⟩ := h
  rw [hl0] at hl
  simp only [Option.some.injEq, Prod.mk.injEq] at hl
  obtain ⟨rfl, rfl⟩ := hl
  rw [hv] at hv'
  cases hv'
  exact hs

/-- At the end of the way every entity counts as reached. -/
theorem kept_end (dep : Nat) (ls : List (Nat × REntity)) (b A : Ent) :
    KeptAt G us args dep ls b A [] := by
  intro ch x hx
  cases ch with
  | nil => right; trivial
  | cons _ _ => simp [entAt] at hx

theorem kept_none {dep : Nat} {ls : List (Nat × REntity)} {b A : Ent} {l0 : Nat} {q : List Nat}
    (hl0 : ls[l0]? = none) : KeptAt G us args dep ls b A (l0 :: q) := by
  intro ch x hx
  cases ch with
  | nil => simp [entAt] at hx
  | cons _ _ => simp [entAt, hl0] at hx

/-- A list on the way set to new items: what the new items give, or the
field is not there and nothing changes. -/
theorem kept_set {dep : Nat} {ls : List (Nat × REntity)} {b A : Ent} {l0 : Nat}
    {q : List Nat} {f0 : Nat} {e0 : REntity} (hl0 : ls[l0]? = some (f0, e0))
    (hA : KeptAt G us args dep ls b A (l0 :: q)) {items : List Value}
    (h : f0 < A.fields.length → KeptAt G us args dep ls b (A.setItems f0 items) (l0 :: q)) :
    KeptAt G us args dep ls b (A.setItems f0 items) (l0 :: q) := by
  by_cases hf : f0 < A.fields.length
  · exact h hf
  · apply kept_same G us args hl0 _ hA
    rw [setItems_items_eq, if_neg hf]

theorem ent_list {ent : REntity} {l f : Nat} {e : REntity} (h : ent.lists[l]? = some (f, e)) :
    ent.list l = (f, e) := by
  simp [REntity.list, List.getD_eq_getElem?_getD, h]

/-- A list other than the one on the way is in another field. -/
theorem other_list {dep : Nat} {ls : List (Nat × REntity)} {b : Ent} {l0 l : Nat} {q : List Nat}
    {f0 : Nat} {e0 : REntity} (hk : KCtx G args uc dep ls (l0 :: q) b)
    (hl0 : ls[l0]? = some (f0, e0)) (hr : uc.inRange dep l = true) (hne : l ≠ l0) :
    ∃ f e, ls[l]? = some (f, e) ∧ ls.getD l (0, {}) = (f, e) ∧ f ≠ f0 := by
  have hlt := hk.inRange G args uc l hr
  obtain ⟨⟨f, e⟩, hfe⟩ : ∃ p, ls[l]? = some p := ⟨ls[l], by simp [hlt]⟩
  exact ⟨f, e, hfe, list_lookup hfe, lists_apart (hk.nodup G args uc) hfe hl0 hne⟩

theorem uses_cons {x : Nat × LUse} {o : Option (List (Nat × LUse))} {u : List (Nat × LUse)}
    (h : o.map (x :: ·) = some u) (hus : ∀ y, y ∈ u → y ∈ us) :
    x ∈ us ∧ ∃ u', o = some u' ∧ ∀ y, y ∈ u' → y ∈ us := by
  cases o with
  | none => simp at h
  | some u' =>
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨hus x (by simp), u', rfl, fun y hy => hus y (by simp [hy])⟩

mutual
/-- **A member of `for each` or by identity, at depth `dep` of the way.** -/
theorem kept_E : ∀ (s : EStmt) (dep : Nat) (each : Bool) (ent : REntity) (q : List Nat)
    (b A A' : Ent) (u : List (Nat × LUse)),
    KCtx G args uc dep ent.lists q b → eUses uc s dep each = some u → (∀ y, y ∈ u → y ∈ us) →
    KeptAt G us args dep ent.lists b A q → execE r ent a args b s A = .ok A' →
    KeptAt G us args dep ent.lists b A' q
  | .move d ss t fill, dep, each, ent, q, b, A, A', u, hk, hu, hus, hA, hx => by
    cases q with
    | nil => exact kept_end G us args _ _ _ _
    | cons l0 q =>
      cases hl0 : ent.lists[l0]? with
      | none => exact kept_none G us args hl0
      | some p0 =>
        obtain ⟨f0, e0⟩ := p0
        simp only [execE] at hx
        split at hx <;> (simp only [Except.ok.injEq] at hx; subst hx)
        · exact kept_same G us args (A := A) hl0 rfl hA
        · exact hA
  | .set f v, dep, each, ent, q, b, A, A', u, hk, hu, hus, hA, hx => by
    cases q with
    | nil => exact kept_end G us args _ _ _ _
    | cons l0 q =>
      cases hl0 : ent.lists[l0]? with
      | none => exact kept_none G us args hl0
      | some p0 =>
        obtain ⟨f0, e0⟩ := p0
        obtain ⟨hpf, hlt⟩ := hk.pfAt G args uc hl0
        have hne : f ≠ f0 := by
          intro hf; subst hf
          simp [eUses, hlt, hpf] at hu
        simp only [execE, Except.ok.injEq] at hx
        subst hx
        apply kept_same G us args hl0 _ hA
        have : ¬ f = f0 := hne
        simp [Ent.items, List.getD_eq_getElem?_getD, this]
  | .setEach f _l v, dep, each, ent, q, b, A, A', u, hk, hu, hus, hA, hx => by
    cases q with
    | nil => exact kept_end G us args _ _ _ _
    | cons l0 q =>
      cases hl0 : ent.lists[l0]? with
      | none => exact kept_none G us args hl0
      | some p0 =>
        obtain ⟨f0, e0⟩ := p0
        obtain ⟨hpf, hlt⟩ := hk.pfAt G args uc hl0
        have hne : f ≠ f0 := by
          intro hf; subst hf
          simp [eUses, hlt, hpf] at hu
        simp only [execE, Except.ok.injEq] at hx
        subst hx
        apply kept_same G us args hl0 _ hA
        have : ¬ f = f0 := hne
        simp [Ent.items, List.getD_eq_getElem?_getD, this]
  | .ite cond thn els, dep, each, ent, q, b, A, A', u, hk, hu, hus, hA, hx => by
    simp only [eUses] at hu
    split at hu
    · cases hu
    · split at hu
      · rename_i u1 u2 h1 h2
        simp only [Option.some.injEq] at hu
        subst hu
        simp only [execE] at hx
        split at hx
        · exact kept_Es thn dep each ent q b A A' u1 hk h1 (fun y hy => hus y (by simp [hy])) hA hx
        · exact kept_Es els dep each ent q b A A' u2 hk h2 (fun y hy => hus y (by simp [hy])) hA hx
      · cases hu
  | .fail _ _, dep, each, ent, q, b, A, A', u, hk, hu, hus, hA, hx => by
    simp [execE] at hx
  | .add l p, dep, each, ent, q, b, A, A', u, hk, hu, hus, hA, hx => by
    cases q with
    | nil => exact kept_end G us args _ _ _ _
    | cons l0 q =>
      cases hl0 : ent.lists[l0]? with
      | none => exact kept_none G us args hl0
      | some p0 =>
        obtain ⟨f0, e0⟩ := p0
        simp only [eUses] at hu
        split at hu
        · cases hu
        · rename_i hr
          simp only [Bool.not_eq_true', Bool.not_eq_false] at hr
          simp only [execE] at hx
          split at hx
          · cases hx
          · simp only [Except.ok.injEq] at hx
            subst hx
            by_cases hl : l = l0
            · subst hl
              simp only [hk.onPath G args uc l, beq_self_eq_true, ↓reduceIte] at hu
              split at hu
              · rename_i hp
                rw [ent_list hl0]
                apply kept_set G us args hl0 hA
                intro hf
                apply kept_fresh G us args uc hk hl0
                intro j w hw
                rw [setItems_same _ _ _ hf] at hw
                rcases getElem?_append_last _ _ _ _ hw with h1 | ⟨_, rfl⟩
                · exact .inl ⟨j, h1⟩
                · exact .inr ⟨p, hp, rfl⟩
              · cases hu
            · obtain ⟨f, e, hfe, hget, hff⟩ := other_list G args uc hk hl0 hr hl
              apply kept_same G us args hl0 _ hA
              simp only [REntity.list, hget]
              exact setItems_items A f f0 _ (Ne.symm hff)
  | .drop l k g del rules, dep, each, ent, q, b, A, A', u, hk, hu, hus, hA, hx => by
    cases q with
    | nil => exact kept_end G us args _ _ _ _
    | cons l0 q =>
      cases hl0 : ent.lists[l0]? with
      | none => exact kept_none G us args hl0
      | some p0 =>
        obtain ⟨f0, e0⟩ := p0
        simp only [eUses] at hu
        split at hu
        · cases hu
        · rename_i hr
          simp only [Bool.not_eq_true', Bool.not_eq_false] at hr
          simp only [execE] at hx
          split at hx
          · cases hx
          · rename_i i hi
            split at hx
            · simp only [Except.ok.injEq] at hx
              subst hx
              by_cases hl : l = l0
              · subst hl
                rw [ent_list hl0]
                apply kept_set G us args hl0 hA
                intro hf
                apply kept_fresh G us args uc hk hl0
                intro j w hw
                rw [setItems_same _ _ _ hf] at hw
                rcases getElem?_eraseIdx_of _ _ _ _ hw with h1 | h1
                · exact .inl ⟨j, h1⟩
                · exact .inl ⟨j + 1, h1⟩
              · obtain ⟨f, e, hfe, hget, hff⟩ := other_list G args uc hk hl0 hr hl
                apply kept_same G us args hl0 _ hA
                simp only [REntity.list, hget]
                exact setItems_items A f f0 _ (Ne.symm hff)
            · cases hx
  | .atMove l k d ss t fill, dep, each, ent, q, b, A, A', u, hk, hu, hus, hA, hx => by
    cases q with
    | nil => exact kept_end G us args _ _ _ _
    | cons l0 q =>
      cases hl0 : ent.lists[l0]? with
      | none => exact kept_none G us args hl0
      | some p0 =>
        obtain ⟨f0, e0⟩ := p0
        simp only [eUses] at hu
        split at hu
        · cases hu
        · rename_i hr
          simp only [Bool.not_eq_true', Bool.not_eq_false] at hr
          simp only [execE] at hx
          split at hx
          · cases hx
          · rename_i i hi
            split at hx
            · simp only [Except.ok.injEq] at hx
              subst hx
              by_cases hl : l = l0
              · subst hl
                simp only [hk.onPath G args uc l, beq_self_eq_true, ↓reduceIte] at hu
                split at hu
                · cases hu
                simp only [Option.some.injEq] at hu
                subst hu
                have hkey : (dep, LUse.key k) ∈ us := hus _ (by simp)
                rw [ent_list hl0] at hi ⊢
                have hib := findKey_lt _ _ _ _ hi
                apply kept_set G us args hl0 hA
                intro hf
                apply kept_items G us args hl0
                intro j w hw ch x hx
                rw [setItems_same _ _ _ hf] at hw
                rcases getElem?_set_of _ _ _ _ _ hw with ⟨_, hj⟩ | ⟨rfl, rfl, hin⟩
                · exact kept_of G us args hl0 hA j w hj ch x hx
                · cases q with
                  | nil =>
                    cases ch with
                    | nil =>
                      right
                      exact sel_up us args hl0 (List.getElem?_eq_getElem hib)
                        (.inl ⟨k, hkey, hi⟩) trivial
                    | cons _ _ => simp [entAt] at hx
                  | cons l1 q1 =>
                    have hnow := List.getElem?_eq_getElem hin
                    apply kept_of G us args hl0 hA j _ hnow ch x
                    rw [← hx]
                    apply entAt_fields _ _ _ _ _ (by simp)
                    simp only at hin
                    simp [Ent.toValue, Value.toEnt, List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem hin]
              · obtain ⟨f, e, hfe, hget, hff⟩ := other_list G args uc hk hl0 hr hl
                apply kept_same G us args hl0 _ hA
                simp only [REntity.list, hget]
                exact setItems_items A f f0 _ (Ne.symm hff)
            · cases hx
  | .byKey l k c, dep, each, ent, q, b, A, A', u, hk, hu, hus, hA, hx => by
    cases q with
    | nil => exact kept_end G us args _ _ _ _
    | cons l0 q =>
      cases hl0 : ent.lists[l0]? with
      | none => exact kept_none G us args hl0
      | some p0 =>
        obtain ⟨f0, e0⟩ := p0
        simp only [eUses] at hu
        split at hu
        · cases hu
        · rename_i hr
          simp only [Bool.not_eq_true', Bool.not_eq_false] at hr
          simp only [execE] at hx
          split at hx
          · cases hx
          · rename_i i hi
            split at hx
            · cases hx
            · rename_i e' he'
              simp only [Except.ok.injEq] at hx
              subst hx
              by_cases hl : l = l0
              · subst hl
                simp only [hk.onPath G args uc l, beq_self_eq_true, ↓reduceIte] at hu
                obtain ⟨hkey, u', hc, hus'⟩ := uses_cons us hu hus
                rw [ent_list hl0] at hi he' ⊢
                have hib := findKey_lt _ _ _ _ hi
                have hv := List.getElem?_eq_getElem hib
                apply kept_set G us args hl0 hA
                intro hf
                apply kept_items G us args hl0
                intro j w hw ch x hx
                rw [setItems_same _ _ _ hf] at hw
                rcases getElem?_set_of _ _ _ _ _ hw with ⟨_, hj⟩ | ⟨rfl, rfl, hin⟩
                · exact kept_of G us args hl0 hA j w hj ch x hx
                · have hnow := List.getElem?_eq_getElem hin
                  simp only [List.getD_eq_getElem?_getD, hv, hnow, Option.getD_some] at he'
                  have hAi : KeptAt G us args (dep + 1) e0.lists (b.items f0)[j].toEnt
                      (A.items f0)[j].toEnt q := by
                    intro ch' x' hx'
                    rcases kept_of G us args hl0 hA j _ hnow ch' x' hx' with hg | hs
                    · exact .inl hg
                    · exact .inr (sel_down us args hl0 hv hs)
                  rcases kept_E c (dep + 1) false e0 q _ _ e' u' (hk.child G args uc hl0 hv) hc hus'
                    hAi he' ch x hx with hg | hs
                  · exact .inl hg
                  · exact .inr (sel_up us args hl0 hv (.inl ⟨k, hkey, hi⟩) hs)
              · obtain ⟨f, e, hfe, hget, hff⟩ := other_list G args uc hk hl0 hr hl
                apply kept_same G us args hl0 _ hA
                simp only [REntity.list, hget]
                exact setItems_items A f f0 _ (Ne.symm hff)
  | .forEach l body, dep, each, ent, q, b, A, A', u, hk, hu, hus, hA, hx => by
    cases q with
    | nil => exact kept_end G us args _ _ _ _
    | cons l0 q =>
      cases hl0 : ent.lists[l0]? with
      | none => exact kept_none G us args hl0
      | some p0 =>
        obtain ⟨f0, e0⟩ := p0
        simp only [eUses] at hu
        split at hu
        · cases hu
        · rename_i hr
          simp only [Bool.not_eq_true', Bool.not_eq_false] at hr
          simp only [execE] at hx
          split at hx
          · cases hx
          · rename_i items hitems
            simp only [Except.ok.injEq] at hx
            subst hx
            by_cases hl : l = l0
            · subst hl
              simp only [hk.onPath G args uc l, beq_self_eq_true, ↓reduceIte] at hu
              obtain ⟨heach, u', hc, hus'⟩ := uses_cons us hu hus
              rw [ent_list hl0] at hitems ⊢
              apply kept_set G us args hl0 hA
              intro hf
              apply kept_items G us args hl0
              intro j w hw ch x hx
              rw [setItems_same _ _ _ hf] at hw
              obtain ⟨v, e', hv, hrun, rfl⟩ := eachIn_get _ _ _ hitems j w hw
              have hk' := hk.child G args uc hl0 hv
              rcases kept_Es body (dep + 1) true e0 q v.toEnt v.toEnt e' u' hk' hc hus'
                (fun ch' x' hx' => .inl (hk'.before ch' x' hx')) hrun ch x hx with hg | hs
              · exact .inl hg
              · exact .inr (sel_up us args hl0 hv (.inr heach) hs)
            · obtain ⟨f, e, hfe, hget, hff⟩ := other_list G args uc hk hl0 hr hl
              apply kept_same G us args hl0 _ hA
              simp only [REntity.list, hget]
              exact setItems_items A f f0 _ (Ne.symm hff)

theorem kept_Es : ∀ (body : List EStmt) (dep : Nat) (each : Bool) (ent : REntity)
    (q : List Nat) (b A A' : Ent) (u : List (Nat × LUse)),
    KCtx G args uc dep ent.lists q b → eUsesAll uc body dep each = some u →
    (∀ y, y ∈ u → y ∈ us) →
    KeptAt G us args dep ent.lists b A q → execEs r ent a args b body A = .ok A' →
    KeptAt G us args dep ent.lists b A' q
  | [], dep, each, ent, q, b, A, A', u, hk, hu, hus, hA, hx => by
    simp only [execEs, Except.ok.injEq] at hx
    subst hx; exact hA
  | s :: rest, dep, each, ent, q, b, A, A', u, hk, hu, hus, hA, hx => by
    simp only [eUsesAll] at hu
    split at hu
    · rename_i u1 u2 h1 h2
      simp only [Option.some.injEq] at hu
      subst hu
      simp only [execEs] at hx
      split at hx
      · rename_i mid hmid
        have := kept_E s dep each ent q b A mid u1 hk h1 (fun y hy => hus y (by simp [hy])) hA hmid
        exact kept_Es rest dep each ent q b mid A' u2 hk h2 (fun y hy => hus y (by simp [hy])) this hx
      · cases hx
    · cases hu
end

theorem kept_fields_eq {dep : Nat} {ls : List (Nat × REntity)} {b A A' : Ent} {q : List Nat}
    (h : A'.fields = A.fields) (hA : KeptAt G us args dep ls b A q) :
    KeptAt G us args dep ls b A' q := by
  cases q with
  | nil => exact kept_end G us args _ _ _ _
  | cons l q =>
    intro ch x hx
    rw [entAt_fields ls A' A _ ch (by simp) h] at hx
    exact hA ch x hx

theorem agg_entities {r : RAggregate} {l f : Nat} {e : REntity} (h : r.lists[l]? = some (f, e))
    (cur : AggVal) : r.entities cur l = (aggEnt cur).items f := by
  simp [RAggregate.entities, h, aggEnt, Ent.items]

theorem agg_setList {r : RAggregate} {l f : Nat} {e : REntity} (h : r.lists[l]? = some (f, e))
    (cur : AggVal) (items : List Value) :
    aggEnt (r.setList cur l items) = (aggEnt cur).setItems f items := by
  simp [RAggregate.setList, h, aggEnt, Ent.setItems]

theorem agg_entity {r : RAggregate} {l f : Nat} {e : REntity} (h : r.lists[l]? = some (f, e)) :
    r.entity l = e := by
  simp [RAggregate.entity, List.getD_eq_getElem?_getD, h]

/-- A list of the aggregate other than the one on the way. -/
theorem kept_other_list {ls_q : List Nat} {l0 l : Nat} {f0 : Nat} {e0 : REntity}
    (hk : KCtx G args uc 0 r.lists (l0 :: ls_q) (aggEnt a)) (hl0 : r.lists[l0]? = some (f0, e0))
    (hl : l ≠ l0) {cur : AggVal}
    (hA : KeptAt G us args 0 r.lists (aggEnt a) (aggEnt cur) (l0 :: ls_q)) (items : List Value) :
    KeptAt G us args 0 r.lists (aggEnt a) (aggEnt (r.setList cur l items)) (l0 :: ls_q) := by
  cases hfe : r.lists[l]? with
  | none =>
    have : r.setList cur l items = cur := by simp [RAggregate.setList, hfe]
    rw [this]; exact hA
  | some p =>
    obtain ⟨f, e⟩ := p
    have hff := lists_apart (hk.nodup G args uc) hfe hl0 hl
    apply kept_same G us args hl0 _ hA
    rw [agg_setList hfe]
    exact setItems_items _ f f0 _ (Ne.symm hff)

/-- The aggregate's fields other than the list on the way. -/
theorem kept_field {q : List Nat} {l0 : Nat} {f0 : Nat} {e0 : REntity}
    (hl0 : r.lists[l0]? = some (f0, e0)) {cur cur' : AggVal} (f : Nat) (hne : f ≠ f0)
    (hfields : ∃ x, cur'.fields = cur.fields.set f x)
    (hA : KeptAt G us args 0 r.lists (aggEnt a) (aggEnt cur) (l0 :: q)) :
    KeptAt G us args 0 r.lists (aggEnt a) (aggEnt cur') (l0 :: q) := by
  obtain ⟨x, hx⟩ := hfields
  apply kept_same G us args hl0 _ hA
  have : ¬ f = f0 := hne
  simp [aggEnt, Ent.items, hx, List.getD_eq_getElem?_getD, this]

mutual
/-- **A member of the aggregate's body.** -/
theorem kept_R : ∀ (s : RStmt) (q : List Nat) (cur cur' : AggVal) (u : List (Nat × LUse)),
    KCtx G args uc 0 r.lists q (aggEnt a) → rUses uc s = some u → (∀ y, y ∈ u → y ∈ us) →
    KeptAt G us args 0 r.lists (aggEnt a) (aggEnt cur) q → execS r a args s cur = .ok cur' →
    KeptAt G us args 0 r.lists (aggEnt a) (aggEnt cur') q
  | .move d ss t fill, q, cur, cur', u, hk, hu, hus, hA, hx => by
    simp only [execS] at hx
    split at hx
    · simp only [Except.ok.injEq] at hx
      subst hx
      exact kept_fields_eq G us args (A := aggEnt cur) rfl hA
    · cases hx
  | .set f v, q, cur, cur', u, hk, hu, hus, hA, hx => by
    cases q with
    | nil => exact kept_end G us args _ _ _ _
    | cons l0 q =>
      cases hl0 : r.lists[l0]? with
      | none => exact kept_none G us args hl0
      | some p0 =>
        obtain ⟨f0, e0⟩ := p0
        obtain ⟨hpf, _⟩ := hk.pfAt G args uc hl0
        have hne : f ≠ f0 := by intro hf; subst hf; simp [rUses, hpf] at hu
        simp only [execS, Except.ok.injEq] at hx
        subst hx
        exact kept_field G us r a args hl0 f hne ⟨_, rfl⟩ hA
  | .append f p, q, cur, cur', u, hk, hu, hus, hA, hx => by
    cases q with
    | nil => exact kept_end G us args _ _ _ _
    | cons l0 q =>
      cases hl0 : r.lists[l0]? with
      | none => exact kept_none G us args hl0
      | some p0 =>
        obtain ⟨f0, e0⟩ := p0
        obtain ⟨hpf, _⟩ := hk.pfAt G args uc hl0
        have hne : f ≠ f0 := by intro hf; subst hf; simp [rUses, hpf] at hu
        simp only [execS, Except.ok.injEq] at hx
        subst hx
        exact kept_field G us r a args hl0 f hne ⟨_, rfl⟩ hA
  | .remove f p, q, cur, cur', u, hk, hu, hus, hA, hx => by
    cases q with
    | nil => exact kept_end G us args _ _ _ _
    | cons l0 q =>
      cases hl0 : r.lists[l0]? with
      | none => exact kept_none G us args hl0
      | some p0 =>
        obtain ⟨f0, e0⟩ := p0
        obtain ⟨hpf, _⟩ := hk.pfAt G args uc hl0
        have hne : f ≠ f0 := by intro hf; subst hf; simp [rUses, hpf] at hu
        simp only [execS] at hx
        split at hx
        · simp only [Except.ok.injEq] at hx
          subst hx
          exact kept_field G us r a args hl0 f hne ⟨_, rfl⟩ hA
        · simp only [Except.ok.injEq] at hx
          subst hx
          exact hA
  | .add l p, q, cur, cur', u, hk, hu, hus, hA, hx => by
    cases q with
    | nil => exact kept_end G us args _ _ _ _
    | cons l0 q =>
      cases hl0 : r.lists[l0]? with
      | none => exact kept_none G us args hl0
      | some p0 =>
        obtain ⟨f0, e0⟩ := p0
        simp only [execS] at hx
        split at hx
        · cases hx
        · simp only [Except.ok.injEq] at hx
          subst hx
          by_cases hl : l = l0
          · subst hl
            simp only [rUses, hk.onPath G args uc l, beq_self_eq_true, ↓reduceIte] at hu
            split at hu
            · rename_i hp
              rw [agg_setList hl0, agg_entities hl0]
              apply kept_set G us args hl0 hA
              intro hf
              apply kept_fresh G us args uc hk hl0
              intro j w hw
              rw [setItems_same _ _ _ hf] at hw
              rcases getElem?_append_last _ _ _ _ hw with h1 | ⟨_, rfl⟩
              · exact .inl ⟨j, h1⟩
              · exact .inr ⟨p, hp, rfl⟩
            · cases hu
          · exact kept_other_list G us r a args uc hk hl0 hl hA _
  | .drop l k g del rules, q, cur, cur', u, hk, hu, hus, hA, hx => by
    cases q with
    | nil => exact kept_end G us args _ _ _ _
    | cons l0 q =>
      cases hl0 : r.lists[l0]? with
      | none => exact kept_none G us args hl0
      | some p0 =>
        obtain ⟨f0, e0⟩ := p0
        simp only [execS] at hx
        split at hx
        · cases hx
        · split at hx
          · simp only [Except.ok.injEq] at hx
            subst hx
            by_cases hl : l = l0
            · subst hl
              rw [agg_setList hl0, agg_entities hl0]
              apply kept_set G us args hl0 hA
              intro hf
              apply kept_fresh G us args uc hk hl0
              intro j w hw
              rw [setItems_same _ _ _ hf] at hw
              rcases getElem?_eraseIdx_of _ _ _ _ hw with h1 | h1
              · exact .inl ⟨j, h1⟩
              · exact .inl ⟨j + 1, h1⟩
            · exact kept_other_list G us r a args uc hk hl0 hl hA _
          · cases hx
  | .atMove l k d ss t fill, q, cur, cur', u, hk, hu, hus, hA, hx => by
    cases q with
    | nil => exact kept_end G us args _ _ _ _
    | cons l0 q =>
      cases hl0 : r.lists[l0]? with
      | none => exact kept_none G us args hl0
      | some p0 =>
        obtain ⟨f0, e0⟩ := p0
        simp only [execS] at hx
        split at hx
        · cases hx
        · rename_i i hi
          split at hx
          · simp only [Except.ok.injEq] at hx
            subst hx
            by_cases hl : l = l0
            · subst hl
              simp only [rUses, hk.onPath G args uc l, beq_self_eq_true, ↓reduceIte] at hu
              split at hu
              · cases hu
              simp only [Option.some.injEq] at hu
              subst hu
              have hkey : (0, LUse.key k) ∈ us := hus _ (by simp)
              rw [agg_entity hl0, agg_entities hl0] at hi
              rw [agg_setList hl0, agg_entities hl0, agg_entity hl0]
              have hib := findKey_lt _ _ _ _ hi
              apply kept_set G us args hl0 hA
              intro hf
              apply kept_items G us args hl0
              intro j w hw ch x hx
              rw [setItems_same _ _ _ hf] at hw
              rcases getElem?_set_of _ _ _ _ _ hw with ⟨_, hj⟩ | ⟨rfl, rfl, hin⟩
              · exact kept_of G us args hl0 hA j w hj ch x hx
              · cases q with
                | nil =>
                  cases ch with
                  | nil =>
                    right
                    exact sel_up us args hl0 (List.getElem?_eq_getElem hib)
                      (.inl ⟨k, hkey, hi⟩) trivial
                  | cons _ _ => simp [entAt] at hx
                | cons l1 q1 =>
                  have hnow := List.getElem?_eq_getElem hin
                  apply kept_of G us args hl0 hA j _ hnow ch x
                  rw [← hx]
                  apply entAt_fields _ _ _ _ _ (by simp)
                  simp [Ent.toValue, Value.toEnt, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem hin]
            · exact kept_other_list G us r a args uc hk hl0 hl hA _
          · cases hx
  | .atSet l k f v, q, cur, cur', u, hk, hu, hus, hA, hx => by
    cases q with
    | nil => exact kept_end G us args _ _ _ _
    | cons l0 q =>
      cases hl0 : r.lists[l0]? with
      | none => exact kept_none G us args hl0
      | some p0 =>
        obtain ⟨f0, e0⟩ := p0
        simp only [execS] at hx
        split at hx
        · cases hx
        · rename_i i hi
          simp only [Except.ok.injEq] at hx
          subst hx
          by_cases hl : l = l0
          · subst hl
            simp only [rUses, hk.onPath G args uc l, beq_self_eq_true, ↓reduceIte] at hu
            split at hu
            · cases hu
            · rename_i hpf1
              simp only [Option.some.injEq] at hu
              subst hu
              have hkey : (0, LUse.key k) ∈ us := hus _ (by simp)
              rw [agg_entity hl0, agg_entities hl0] at hi
              rw [agg_setList hl0, agg_entities hl0]
              have hib := findKey_lt _ _ _ _ hi
              have hv := List.getElem?_eq_getElem hib
              apply kept_set G us args hl0 hA
              intro hf
              apply kept_items G us args hl0
              intro j w hw ch x hx
              rw [setItems_same _ _ _ hf] at hw
              rcases getElem?_set_of _ _ _ _ _ hw with ⟨_, hj⟩ | ⟨rfl, rfl, hin⟩
              · exact kept_of G us args hl0 hA j w hj ch x hx
              · cases q with
                | nil =>
                  cases ch with
                  | nil =>
                    right
                    exact sel_up us args hl0 hv (.inl ⟨k, hkey, hi⟩) trivial
                  | cons _ _ => simp [entAt] at hx
                | cons l1 q1 =>
                  have hnow := List.getElem?_eq_getElem hin
                  apply kept_of G us args hl0 hA j _ hnow ch x
                  rw [← hx]
                  have hk1 := hk.child G args uc hl0 hv
                  cases hl1 : e0.lists[l1]? with
                  | none => cases ch <;> simp [entAt, hl1]
                  | some p1 =>
                    obtain ⟨f1, e1⟩ := p1
                    obtain ⟨hpf1', _⟩ := hk1.pfAt G args uc hl1
                    have hff : ¬ f = f1 := by
                      intro hff; subst hff; simp [hpf1'] at hpf1
                    apply entAt_items _ _ _ _ _ _ f1 e1 hl1
                    simp only [List.getD_eq_getElem?_getD, hnow, Option.getD_some]
                    simp [Ent.items, Ent.toValue, Value.toEnt, hff]
          · exact kept_other_list G us r a args uc hk hl0 hl hA _
  | .forEach l body, q, cur, cur', u, hk, hu, hus, hA, hx => by
    cases q with
    | nil => exact kept_end G us args _ _ _ _
    | cons l0 q =>
      cases hl0 : r.lists[l0]? with
      | none => exact kept_none G us args hl0
      | some p0 =>
        obtain ⟨f0, e0⟩ := p0
        simp only [execS] at hx
        split at hx
        · cases hx
        · rename_i items hitems
          simp only [Except.ok.injEq] at hx
          subst hx
          by_cases hl : l = l0
          · subst hl
            simp only [rUses, hk.onPath G args uc l, beq_self_eq_true, ↓reduceIte] at hu
            obtain ⟨heach, u', hc, hus'⟩ := uses_cons us hu hus
            rw [eachEntity_eq, agg_entity hl0, agg_entities hl0] at hitems
            rw [agg_setList hl0]
            apply kept_set G us args hl0 hA
            intro hf
            apply kept_items G us args hl0
            intro j w hw ch x hx
            rw [setItems_same _ _ _ hf] at hw
            obtain ⟨v, e', hv, hrun, rfl⟩ := eachIn_get _ _ _ hitems j w hw
            have hk' := hk.child G args uc hl0 hv
            rcases kept_Es G us r a args uc body 1 true e0 q v.toEnt v.toEnt e' u' hk' hc hus'
              (fun ch' x' hx' => .inl (hk'.before ch' x' hx')) hrun ch x hx with hg | hs
            · exact .inl hg
            · exact .inr (sel_up us args hl0 hv (.inr heach) hs)
          · exact kept_other_list G us r a args uc hk hl0 hl hA _
  | .atE l k c, q, cur, cur', u, hk, hu, hus, hA, hx => by
    cases q with
    | nil => exact kept_end G us args _ _ _ _
    | cons l0 q =>
      cases hl0 : r.lists[l0]? with
      | none => exact kept_none G us args hl0
      | some p0 =>
        obtain ⟨f0, e0⟩ := p0
        simp only [execS] at hx
        split at hx
        · cases hx
        · rename_i i hi
          split at hx
          · cases hx
          · rename_i e' he'
            simp only [Except.ok.injEq] at hx
            subst hx
            by_cases hl : l = l0
            · subst hl
              simp only [rUses, hk.onPath G args uc l, beq_self_eq_true, ↓reduceIte] at hu
              obtain ⟨hkey, u', hc, hus'⟩ := uses_cons us hu hus
              rw [agg_entity hl0, agg_entities hl0] at hi he'
              rw [agg_entities hl0] at he'
              rw [agg_setList hl0, agg_entities hl0]
              have hib := findKey_lt _ _ _ _ hi
              have hv := List.getElem?_eq_getElem hib
              apply kept_set G us args hl0 hA
              intro hf
              apply kept_items G us args hl0
              intro j w hw ch x hx
              rw [setItems_same _ _ _ hf] at hw
              rcases getElem?_set_of _ _ _ _ _ hw with ⟨_, hj⟩ | ⟨rfl, rfl, hin⟩
              · exact kept_of G us args hl0 hA j w hj ch x hx
              · have hnow := List.getElem?_eq_getElem hin
                simp only [List.getD_eq_getElem?_getD, hv, hnow, Option.getD_some] at he'
                have hAi : KeptAt G us args 1 e0.lists ((aggEnt a).items f0)[j].toEnt
                    ((aggEnt cur).items f0)[j].toEnt q := by
                  intro ch' x' hx'
                  rcases kept_of G us args hl0 hA j _ hnow ch' x' hx' with hg | hs
                  · exact .inl hg
                  · exact .inr (sel_down us args hl0 hv hs)
                rcases kept_E G us r a args uc c 1 false e0 q _ _ e' u'
                  (hk.child G args uc hl0 hv) hc hus' hAi he' ch x hx with hg | hs
                · exact .inl hg
                · exact .inr (sel_up us args hl0 hv (.inl ⟨k, hkey, hi⟩) hs)
            · exact kept_other_list G us r a args uc hk hl0 hl hA _
  | .ite cond thn els, q, cur, cur', u, hk, hu, hus, hA, hx => by
    simp only [rUses] at hu
    split at hu
    · cases hu
    · split at hu
      · rename_i u1 u2 h1 h2
        simp only [Option.some.injEq] at hu
        subst hu
        simp only [execS] at hx
        split at hx
        · exact kept_Rs thn q cur cur' u1 hk h1 (fun y hy => hus y (by simp [hy])) hA hx
        · exact kept_Rs els q cur cur' u2 hk h2 (fun y hy => hus y (by simp [hy])) hA hx
      · cases hu
  | .fail _ _, q, cur, cur', u, hk, hu, hus, hA, hx => by
    simp [execS] at hx

theorem kept_Rs : ∀ (body : List RStmt) (q : List Nat) (cur cur' : AggVal)
    (u : List (Nat × LUse)),
    KCtx G args uc 0 r.lists q (aggEnt a) → rUsesAll uc body = some u → (∀ y, y ∈ u → y ∈ us) →
    KeptAt G us args 0 r.lists (aggEnt a) (aggEnt cur) q → execSs r a args body cur = .ok cur' →
    KeptAt G us args 0 r.lists (aggEnt a) (aggEnt cur') q
  | [], q, cur, cur', u, hk, hu, hus, hA, hx => by
    simp only [execSs, Except.ok.injEq] at hx
    subst hx; exact hA
  | s :: rest, q, cur, cur', u, hk, hu, hus, hA, hx => by
    simp only [rUsesAll] at hu
    split at hu
    · rename_i u1 u2 h1 h2
      simp only [Option.some.injEq] at hu
      subst hu
      simp only [execSs] at hx
      split at hx
      · rename_i mid hmid
        have := kept_R s q cur mid u1 hk h1 (fun y hy => hus y (by simp [hy])) hA hmid
        exact kept_Rs rest q mid cur' u2 hk h2 (fun y hy => hus y (by simp [hy])) this hx
      · cases hx
    · cases hu
end

theorem rUsesAll_append (c : UCtx) : ∀ (xs ys : List RStmt) (u v : List (Nat × LUse)),
    rUsesAll c xs = some u → rUsesAll c ys = some v → rUsesAll c (xs ++ ys) = some (u ++ v)
  | [], ys, u, v, hx, hy => by
    simp only [rUsesAll, Option.some.injEq] at hx
    subst hx; simpa using hy
  | x :: xs, ys, u, v, hx, hy => by
    simp only [rUsesAll] at hx
    split at hx
    · rename_i a b ha hb
      simp only [Option.some.injEq] at hx
      subst hx
      simp only [List.cons_append, rUsesAll, ha, rUsesAll_append c xs ys b v hb hy,
        List.append_assoc]
    · cases hx

mutual
/-- The members a body's conditions choose use the lists as the body may. -/
theorem work_uses (c : UCtx) (call : Nat → List Value → Except Failure Value)
    (P : List Value) : ∀ (s : DStmt) (lets lets' : List Value) (rs : List RStmt)
    (u : List (Nat × LUse)), work call P r a lets s = .ok (lets', rs) → dUses c s = some u →
    ∃ u', rUsesAll c rs = some u' ∧ ∀ y, y ∈ u' → y ∈ u
  | .plain s, lets, lets', rs, u, hw, hu => by
    simp only [work, Except.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨_, rfl⟩ := hw
    simp only [dUses] at hu
    exact ⟨u, by simp [rUsesAll, hu], fun y hy => hy⟩
  | .letS k e, lets, lets', rs, u, hw, hu => by
    simp only [work] at hw
    cases he : eval call P lets e with
    | error f => simp [he, bind, Except.bind] at hw
    | ok v =>
      simp only [he, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
      obtain ⟨_, rfl⟩ := hw
      exact ⟨[], rfl, fun y hy => by simp at hy⟩
  | .ite cond thn els, lets, lets', rs, u, hw, hu => by
    simp only [dUses] at hu
    split at hu
    · cases hu
    · rename_i hc
      split at hu
      · rename_i u1 u2 h1 h2
        simp only [Option.some.injEq] at hu
        subst hu
        simp only [work] at hw
        split at hw
        · cases ht : workAll call P r a lets thn with
          | error f => simp [ht, bind, Except.bind] at hw
          | ok res =>
            obtain ⟨l1, t⟩ := res
            simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at hw
            obtain ⟨_, rfl⟩ := hw
            obtain ⟨u', hu', hsub⟩ := workAll_uses c call P thn lets l1 t u1 ht h1
            refine ⟨u' ++ [], ?_, fun y hy => by simp at hy; simp [hsub y hy]⟩
            simp [rUsesAll, rUses, hc, hu']
        · cases ht : workAll call P r a lets els with
          | error f => simp [ht, bind, Except.bind] at hw
          | ok res =>
            obtain ⟨l1, t⟩ := res
            simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at hw
            obtain ⟨_, rfl⟩ := hw
            obtain ⟨u', hu', hsub⟩ := workAll_uses c call P els lets l1 t u2 ht h2
            refine ⟨[] ++ u', ?_, fun y hy => by simp at hy; simp [hsub y hy]⟩
            simp [rUsesAll, rUses, hc, hu']
      · cases hu
  | .ifData k thn els, lets, lets', rs, u, hw, hu => by
    simp only [dUses] at hu
    split at hu
    · rename_i u1 u2 h1 h2
      simp only [Option.some.injEq] at hu
      subst hu
      simp only [work] at hw
      split at hw
      · obtain ⟨u', hu', hsub⟩ := workAll_uses c call P thn lets lets' rs u1 hw h1
        exact ⟨u', hu', fun y hy => by simp [hsub y hy]⟩
      · obtain ⟨u', hu', hsub⟩ := workAll_uses c call P els lets lets' rs u2 hw h2
        exact ⟨u', hu', fun y hy => by simp [hsub y hy]⟩
      · cases hw
    · cases hu
  | .forEachD l vals body, lets, lets', rs, u, hw, hu => by
    simp only [dUses] at hu
    simp only [work] at hw
    cases he : workEach call P (r.entities a l) lets vals with
    | error f => simp [he, bind, Except.bind] at hw
    | ok l1 =>
      simp only [he, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
      obtain ⟨_, rfl⟩ := hw
      exact ⟨u, by simp [rUsesAll, hu], fun y hy => hy⟩

theorem workAll_uses (c : UCtx) (call : Nat → List Value → Except Failure Value)
    (P : List Value) : ∀ (ds : List DStmt) (lets lets' : List Value) (rs : List RStmt)
    (u : List (Nat × LUse)), workAll call P r a lets ds = .ok (lets', rs) →
    dUsesAll c ds = some u → ∃ u', rUsesAll c rs = some u' ∧ ∀ y, y ∈ u' → y ∈ u
  | [], lets, lets', rs, u, hw, hu => by
    simp only [workAll, Except.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨_, rfl⟩ := hw
    exact ⟨[], rfl, fun y hy => by simp at hy⟩
  | s :: rest, lets, lets', rs, u, hw, hu => by
    simp only [dUsesAll] at hu
    split at hu
    · rename_i u1 u2 h1 h2
      simp only [Option.some.injEq] at hu
      subst hu
      simp only [workAll] at hw
      cases hs : work call P r a lets s with
      | error f => simp [hs, bind, Except.bind] at hw
      | ok res =>
        obtain ⟨l1, here⟩ := res
        simp only [hs, bind, Except.bind] at hw
        cases hr : workAll call P r a l1 rest with
        | error f => simp [hr] at hw
        | ok res2 =>
          obtain ⟨l2, more⟩ := res2
          simp only [hr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
          obtain ⟨_, rfl⟩ := hw
          obtain ⟨v1, hv1, hs1⟩ := work_uses c call P s lets l1 here u1 hs h1
          obtain ⟨v2, hv2, hs2⟩ := workAll_uses c call P rest l1 l2 more u2 hr h2
          refine ⟨v1 ++ v2, rUsesAll_append c _ _ _ _ hv1 hv2, ?_⟩
          intro y hy
          simp only [List.mem_append] at hy ⊢
          rcases hy with hy | hy
          · exact .inl (hs1 y hy)
          · exact .inr (hs2 y hy)
    · cases hu
end

/-- **Every entity of the list at `path` after the action is good, or one the
action reached on every list of the way.** -/
theorem kept_action (call : Nat → List Value → Except Failure Value) (P : List Value)
    (body : List DStmt) (lets : List Value) (rs : List RStmt) (a' : AggVal)
    (hw : workAll call P r a [] body = .ok (lets, rs))
    (hu : dUsesAll uc body = some us)
    (hk : KCtx G args uc 0 r.lists uc.path (aggEnt a))
    (hx : execSs r a args rs a = .ok a') :
    KeptAt G us args 0 r.lists (aggEnt a) (aggEnt a') uc.path := by
  obtain ⟨u', hu', hsub⟩ := workAll_uses r a uc call P body [] lets rs us hw hu
  exact kept_Rs G us r a args uc rs uc.path a a' u' hk hu' hsub
    (fun ch x hx => .inl (hk.before ch x hx)) hx

end Kept

end Entia.Verify
