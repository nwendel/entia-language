import Entia.Core.StateBags

/-!
# Running a body on abstract states (SPEC.md §7.14.7)

`aLet` runs one `let` of a body on an abstract state: a new value of the
root (a field set, a move, a change of an owned list), an entity of an
owned list coming into focus, or a value of anything else. Each is one of
the changes proved right in `StateBags.lean`. A change of an owned list it
does not know is refused (`none`), never skipped.
-/

namespace Entia.States
open Entia.Core Entia.Run

/-- A value that stays what it is when the root changes. -/
def AVal.Fixed : AVal → Bool
  | .root | .pos _ => false
  | _ => true

theorem HoldAll.fixed {R R' : Real} {ps : List AVal} {params : List Value}
    (h : HoldAll R ps params) (hm : R'.made = R.made) (hf : ps.all AVal.Fixed = true) :
    HoldAll R' ps params := by
  intro k v hv
  have := h k v hv
  rw [List.getD_eq_getElem?_getD] at this ⊢
  cases hk : ps[k]? with
  | none => trivial
  | some a =>
    have hfa := List.all_eq_true.mp hf a (List.mem_of_getElem? hk)
    rw [hk] at this
    cases a <;> simp_all [AVal.Holds, AVal.Fixed]

theorem nodup_get {S : List Nat} (h : S.Nodup) {i j x : Nat} (hi : S[i]? = some x)
    (hj : S[j]? = some x) : i = j := by
  obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.mp hj
  have hp := List.pairwise_iff_getElem.mp h
  rcases Nat.lt_trichotomy i j with hlt | heq | hlt
  · exact absurd (e1.trans e2.symm) (hp i j h1 h2 hlt)
  · exact heq
  · exact absurd (e2.trans e1.symm) (hp j i h2 h1 hlt)

/-- What typing gives of the root: its owned lists are fields it has, each
once. -/
structure Has (S : Shape) (R : Real) : Prop where
  nodup : S.lists.Nodup
  field : ∀ f ∈ S.lists, f < R.root.toEnt.fields.length

def Abs.setSlot (σ : Abs) (k : Nat) (a : AVal) : Abs := 
  { σ with slots := setAVal σ.slots k a, types := setType σ.types k none }

/-- Every entity of list `l` that may be the one looked for: the ones in
focus, and one of each bag, which comes into focus. -/
def Abs.picks (σ : Abs) (l k : Nat) : List Abs :=
  ((List.range σ.foci.length).filterMap fun j =>
    match σ.foci[j]? with
    | some (some x) => if x.list = l then some (σ.setSlot k (.pos j)) else none
    | _ => none) ++
  [false, true].flatMap fun d =>
    ((σ.lists.getD l {}).bag d).flatMap fun t =>
      (((σ.lists.getD l {}).bag d).take t).map fun b =>
        (σ.enter l d t b).setSlot k (.pos σ.fresh)

/-- Every focus before `n` on list `l` but `j` goes back to its bag. -/
def Abs.aloneTo (σ : Abs) (l j : Nat) : Nat → Abs
  | 0 => σ
  | n + 1 =>
    let σ' := σ.aloneTo l j n
    match σ'.foci[n]? with
    | some (some x) => if x.list = l ∧ n ≠ j then σ'.leave n x x.done else σ'
    | _ => σ'

/-- Every focus on list `l` but `j` goes back to its bag. -/
def Abs.alone (σ : Abs) (l j : Nat) : Abs := σ.aloneTo l j σ.foci.length

/-- The root with fields set: no owned list, or one change of one. -/
def aWith (S : Shape) (σ : Abs) (ps : List AVal) (fs : List (Nat × Expr)) :
    Option (List Abs) :=
  let K := σ.known S
  if fs.all fun x => (S.lists.idxOf? x.1).isNone then some [σ.touch σ.states]
  else match fs with
  | [(f, .listUpdate (.field r f') p item)] =>
    if f = f' ∧ aEval K ps σ.slots r = .root then
      match S.lists.idxOf? f, aEval K ps σ.slots p with
      | some l, .pos j =>
        match σ.foci[j]? with
        | some (some x) =>
          if x.list = l then
            (K.of (aEval K (.ent x.states :: ps) σ.slots item)).map fun t => [σ.update j x t]
          else none
        | _ => none
      | _, _ => none
    else none
  | [(f, .append (.field r f') item)] =>
    if f = f' ∧ aEval K ps σ.slots r = .root then
      match S.lists.idxOf? f with
      | some l =>
        if l ∈ σ.looped then none
        else match K.of (aEval K ps σ.slots item) with
        | some t => some [σ.append l t]
        | none =>
          match S.starts[l]? with
          | some (n, tags) =>
            if madeType K ps σ.slots item = some (.entityRef n) then
              some (tags.map fun t => σ.append l t)
            else none
          | none => none
      | none => none
    else none
  | [(f, .listRemoveAt (.field r f') p)] =>
    if f = f' ∧ aEval K ps σ.slots r = .root then
      match S.lists.idxOf? f, aEval K ps σ.slots p with
      | some l, .pos j =>
        match (σ.alone l j).foci[j]? with
        | some (some x) =>
          if x.list = l ∧ l ∉ σ.looped then some [(σ.alone l j).drop j] else none
        | _ => none
      | _, _ => none
    else none
  | _ => none

/-- The root becomes one made outside, in slot `k`: every one it may be, of
those in `states` when these are known. -/
def Abs.born (S : Shape) (σ : Abs) (k : Nat) (states : Option (List Nat)) : List Abs :=
  (S.born.filter fun x => states.all (· == x.1)).map fun x =>
    { σ with
      states := x.1
      lists := x.2.map fun b => { rest := b }
      foci := []
      slots := setAVal (σ.slots.map fun
        | .root | .pos _ => .any
        | a => a) k .root
      types := setType σ.types k none }

/-- `let slot k = e` for an `e` that changes nothing in the root; in slot 0,
where the root is kept, `e` may make another one. -/
def aPlain (S : Shape) (σ : Abs) (ps : List AVal) (k : Nat) (e : Expr) : Option (List Abs) :=
  let K := σ.known S (S.lets k)
  if k = 0 ∧ ¬S.born.isEmpty ∧ madeType K ps σ.slots e = some (.entityRef S.name) then
    if σ.looped.isEmpty then some (σ.born S k (K.of (aEval K ps σ.slots e))) else none
  else some [σ.setSlot k (aVal K ps σ.slots e)]

/-- `let slot k = e` on an abstract state: every state it may give, or
`none` where the checker does not follow what `e` does to the root. -/
def aLet (S : Shape) (σ : Abs) (ps : List AVal) (k : Nat) (e : Expr) : Option (List Abs) :=
  let K := σ.known S
  let plain := aPlain S σ ps k e
  match e with
  | .listFind (.field r f) _ _ =>
    if aEval K ps σ.slots r = .root then
      match S.lists.idxOf? f with
      | some l => some (σ.setSlot k (.int (-1)) :: σ.picks l k)
      | none => plain
    else plain
  | .entityMove r d t _ =>
    if aEval K ps σ.slots r = .root then
      some [(σ.touch (σ.states.set d t)).setSlot k .root]
    else plain
  | .entityWith r fs =>
    if aEval K ps σ.slots r = .root then
      (aWith S σ ps fs).map (·.map fun σ' => σ'.setSlot k .root)
    else plain
  | _ => plain

/-! ## Proof -/

/-- Whether the loop over its list is done with an entity. -/
def Abs.doneOf (σ : Abs) : Mark → Bool
  | .rest => false
  | .done => true
  | .focus j => match σ.foci[j]? with
    | some (some x) => x.done
    | _ => false

/-- Per entity of list `l`, in order: whether the loop is done with it. -/
def Abs.flags (σ : Abs) (Z : Nat → Marked) (l : Nat) : List Bool :=
  (Z l).map fun z => σ.doneOf z.2

/-- The lists being walked have the same entities, as far as the loop is
concerned: as many, and it is done with the same ones. -/
structure Keeps (S : Shape) (σ : Abs) (Z : Nat → Marked) (σ' : Abs) (Z' : Nat → Marked) :
    Prop where
  looped : σ'.looped = σ.looped
  flags : ∀ l ∈ σ.looped, l < S.lists.length → σ'.flags Z' l = σ.flags Z l

theorem Keeps.refl {S : Shape} {σ : Abs} {Z : Nat → Marked} : Keeps S σ Z σ Z :=
  ⟨rfl, fun _ _ _ => rfl⟩

theorem Keeps.trans {S : Shape} {σ σ' σ'' : Abs} {Z Z' Z'' : Nat → Marked}
    (h : Keeps S σ Z σ' Z') (h' : Keeps S σ' Z' σ'' Z'') : Keeps S σ Z σ'' Z'' :=
  ⟨h'.looped.trans h.looped, fun l hl hs =>
    (h'.flags l (h.looped ▸ hl) hs).trans (h.flags l hl hs)⟩

/-- Slots play no part in it. -/
theorem Keeps.of_foci {S : Shape} {σ σ' : Abs} {Z : Nat → Marked}
    (hf : σ'.foci = σ.foci) (hl : σ'.looped = σ.looped) : Keeps S σ Z σ' Z :=
  ⟨hl, fun l _ _ => by
    refine List.map_congr_left fun z _ => ?_
    cases z.2 <;> simp [Abs.doneOf, hf]⟩

theorem flags_get (σ : Abs) (Z : Nat → Marked) (l i : Nat) :
    (σ.flags Z l)[i]? = ((Z l)[i]?).map fun z => σ.doneOf z.2 := by simp [Abs.flags]

/-- Another focus is not concerned. -/
theorem doneOf_other {σ σ' : Abs} {j : Nat} {y : Option Focus} (hj : j ≤ σ.foci.length)
    (hf : σ'.foci = setFocus σ.foci j y) {m : Mark} (hm : m ≠ .focus j) :
    σ'.doneOf m = σ.doneOf m := by
  cases m with
  | rest => rfl
  | done => rfl
  | focus j' =>
    have : j' ≠ j := fun h => hm (by rw [h])
    simp only [Abs.doneOf, hf, setFocus_get hj, this, _root_.if_false]

/-- What a real run holds where the abstract state `σ'` stands for it, after
a line that began in `σ`. -/
def Stands (S : Shape) (ps : List AVal) (params : List Value) (σ : Abs) (Z : Nat → Marked)
    (σ' : Abs) (lets : List Value) : Prop :=
  ∃ R' Z', Rel S σ' R' Z' lets ∧ Has S R' ∧ HoldAll R' ps params ∧ Keeps S σ Z σ' Z'

section
variable {call : Nat → List Value → Except Failure Value} {S : Shape} [Reads S call] {σ : Abs} {R : Real}
  {Z : Nat → Marked} {ps : List AVal} {params lets : List Value}

theorem madeType_sound (h : Rel S σ R Z lets) (hp : HoldAll R ps params) (hg : S.params params)
    {exp : Option Ty} {e : Expr} {t : Ty} {v : Value}
    (ht : madeType (σ.known S exp) ps σ.slots e = some t)
    (he : eval call params lets e = .ok v) : S.made t v := by
  unfold madeType at ht
  split at ht
  · rename_i ho
    exact Reads.eval h.made hp h.slots hg h.types ho (Reads.typed hg h.types ht he) he
  · cases ht

theorem aVal_sound (h : Rel S σ R Z lets) (hp : HoldAll R ps params) (hg : S.params params)
    {exp : Option Ty} {e : Expr} {v : Value} (he : eval call params lets e = .ok v) :
    (aVal (σ.known S exp) ps σ.slots e).Holds R v := by
  have hv := aEval_sound (h.knownAt exp) Reads.ok e ps σ.slots hp h.slots he
  unfold aVal
  split
  · split
    · rename_i t ht
      show R.made t v
      rw [h.made]; exact madeType_sound h hp hg ht he
    · trivial
  · rename_i states hs
    rw [hs] at hv
    split
    · rename_i name ht
      refine ⟨hv, ?_⟩
      rw [h.made]; exact madeType_sound h hp hg ht he
    · exact hv
  · exact hv

include call in
/-- **The root may become any entity made outside it.** -/
theorem Rel.newborn (h : Rel S σ R Z lets) (hhas : Has S R) (hfix : ps.all AVal.Fixed = true)
    (hp : HoldAll R ps params) {k : Nat} {v : Value} {states : Option (List Nat)}
    (hm : S.made (.entityRef S.name) v) (hl : σ.looped = [])
    (hs : ∀ t, states = some t → InStates t v) :
    ∃ σ' ∈ σ.born S k states, Stands S ps params σ Z σ' (Run.setSlot lets k v) := by
  obtain ⟨x, hx, hb⟩ := Reads.born (call := call) hm
  refine ⟨_, List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, ?_⟩, rfl⟩,
    { R with root := v }, fun l => restMarked (v.toEnt.fields.getD (S.lists.getD l 0) .none).items,
    ?_, ⟨hhas.nodup, hb.field⟩, hp.fixed rfl hfix, rfl, fun l hl' => by rw [hl] at hl'; cases hl'⟩
  · cases states with
    | none => rfl
    | some t =>
      obtain ⟨_, _, _, rfl, h1⟩ := hs t rfl
      obtain ⟨_, _, _, h2, h3⟩ := hb.root
      cases h2
      simp [← h1, ← h3]
  · have hget : ∀ {l f : Nat}, S.lists[l]? = some f → S.lists.getD l 0 = f := fun h => by
      simp [List.getD_eq_getElem?_getD, h]
    constructor
    · exact hb.root
    · exact h.made
    · simpa using hb.size
    · intro l f hf
      rw [hget hf]
      refine ⟨by simp [restMarked, Real.field], fun i w t m hw hz => ?_⟩
      simp only [Real.field] at hw
      simp only [restMarked, List.getElem?_map, hw, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hz
      obtain ⟨_, n, fs, ds, rfl, _⟩ := hb.items f (List.mem_of_getElem? hf) w (List.mem_of_getElem? hw)
      exact ⟨n, fs, ds, rfl, hz.1⟩
    · intro l a ha d
      simp only [List.getElem?_map] at ha
      obtain ⟨b, hbl, rfl⟩ := Option.map_eq_some_iff.mp ha
      obtain ⟨f, hf⟩ : ∃ f, S.lists[l]? = some f := by
        refine ⟨_, List.getElem?_eq_getElem ?_⟩
        rw [← hb.size]; exact (List.getElem?_eq_some_iff.mp hbl).1
      rw [hget hf]
      cases d with
      | false => exact hb.bags l f b hf hbl
      | true => intro t; simp [AList.bag, bagMark, count_restMarked]
    · intro j y hy; simp at hy
    · intro l i t j _ hz
      simp only [restMarked, List.getElem?_map] at hz
      obtain ⟨w, _, hw⟩ := Option.map_eq_some_iff.mp hz
      simp at hw
    · refine HoldAll.set (fun j u hu => ?_) (by simpa using h.short) rfl
      have := h.slots j u hu
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at this ⊢
      revert this
      cases σ.slots[j]? with
      | none => exact fun _ => trivial
      | some a => cases a <;> first | exact fun _ => trivial | exact id
    · simp only [setAVal_length, setSlot_length, List.length_map]
      have := h.short
      omega
    · intro j t ht
      rw [setType_getD] at ht
      split at ht
      · cases ht
      · rename_i hj
        obtain ⟨w, hw, hwt⟩ := h.types j t ht
        exact ⟨w, setSlot_other hj hw, hwt⟩

/-- A field of the root is read as it is. -/
theorem Rel.readField (h : Rel S σ R Z lets) (hp : HoldAll R ps params) {r : Expr} {f : Nat}
    {x : Value} (hr : aEval (σ.known S) ps σ.slots r = .root)
    (hx : eval call params lets (.field r f) = .ok x) : x = R.field f := by
  simp only [eval] at hx
  obtain ⟨y, hy, hx⟩ := bind_ok hx
  have := aEval_sound h.known Reads.ok r ps σ.slots hp h.slots hy
  rw [hr] at this
  obtain ⟨n, fs, ds, hroot, _⟩ := h.root
  rw [show y = R.root from this, hroot] at hx
  simp only [Real.field, hroot]
  simp only [Except.ok.injEq, pure, Except.pure] at hx
  exact hx.symm

/-- One entity is followed another way, or is in other states: only what
its mark says of the loop counts. -/
theorem Rel.keeps (_ : Rel S σ R Z lets) {σ' : Abs} {l i j : Nat} {t t' : List Nat} {m m' : Mark}
    {y : Option Focus} (hj : j ≤ σ.foci.length) (hf : σ'.foci = setFocus σ.foci j y)
    (hl : σ'.looped = σ.looped) (hz : (Z l)[i]? = some (t, m))
    (honly : ∀ (k n : Nat) (s : List Nat), k < S.lists.length → (Z k)[n]? = some (s, .focus j) →
      k = l ∧ n = i)
    (hsame : σ'.doneOf m' = σ.doneOf m) : Keeps S σ Z σ' (setMarked Z l ((Z l).set i (t', m'))) := by
  refine ⟨hl, fun k _ hk => List.ext_getElem? fun n => ?_⟩
  rw [flags_get, flags_get]
  have other : ∀ z, (Z k)[n]? = some z → ¬ (k = l ∧ n = i) → σ'.doneOf z.2 = σ.doneOf z.2 :=
    fun z hzn hne => doneOf_other hj hf fun hm => hne (honly k n z.1 hk (by rw [hzn, ← hm]))
  by_cases hkl : k = l
  · subst hkl
    simp only [setMarked, _root_.if_true, List.getElem?_set]
    by_cases hn : i = n
    · subst hn
      have := (List.getElem?_eq_some_iff.mp hz).1
      rw [hz]
      simp [this, hsame]
    · simp only [hn, _root_.if_false]
      cases hzn : (Z k)[n]? with
      | none => rfl
      | some z => simp [other z hzn fun h => hn h.2.symm]
  · simp only [setMarked, hkl, _root_.if_false]
    cases hzn : (Z k)[n]? with
    | none => rfl
    | some z => simp [other z hzn fun h => hkl h.1]

/-- A focus in use is at one place. -/
theorem Rel.onlyAt (h : Rel S σ R Z lets) {j i : Nat} {x : Focus}
    (hx : σ.foci[j]? = some (some x)) (hat : R.at_ j = i) (k n : Nat) (s : List Nat)
    (hk : k < S.lists.length) (hz : (Z k)[n]? = some (s, .focus j)) : k = x.list ∧ n = i := by
  obtain ⟨⟨d, h1⟩, h2⟩ := h.only k n s j hk hz
  rw [hx] at h1; cases h1
  rw [hat] at h2
  exact ⟨rfl, (Int.ofNat.inj h2).symm⟩

theorem setFocus_doneOf {foci : List (Option Focus)} {σ : Abs} {j : Nat} {x : Focus}
    (hj : j ≤ foci.length) (hf : σ.foci = setFocus foci j (some x)) :
    σ.doneOf (.focus j) = x.done := by
  simp only [Abs.doneOf, hf, setFocus_get hj, _root_.if_true]

theorem bagMark_doneOf (σ : Abs) (d : Bool) : σ.doneOf (bagMark d) = d := by cases d <;> rfl

theorem Rel.keepsEnter (h : Rel S σ R Z lets) {l i : Nat} {t : List Nat} {d : Bool} {b : Bag}
    (hz : (Z l)[i]? = some (t, bagMark d)) :
    Keeps S σ Z (σ.enter l d t b) (setMarked Z l ((Z l).set i (t, .focus σ.fresh))) := by
  refine h.keeps σ.fresh_le rfl rfl hz (fun k n s hk hz' => ?_) ?_
  · obtain ⟨⟨d, h1⟩, _⟩ := h.only k n s _ hk hz'
    exact absurd h1 (σ.fresh_free _)
  · rw [setFocus_doneOf (foci := σ.foci) σ.fresh_le rfl, bagMark_doneOf]

theorem Rel.keepsUpdate (h : Rel S σ R Z lets) {j i : Nat} {x : Focus} {t : List Nat}
    (hx : σ.foci[j]? = some (some x)) (hat : R.at_ j = i) :
    Keeps S σ Z (σ.update j x t) (setMarked Z x.list ((Z x.list).set i (t, .focus j))) := by
  obtain ⟨_, i', hi', hz⟩ := h.focus j x hx
  have : i' = i := by rw [hat] at hi'; exact (Int.ofNat.inj hi').symm
  subst this
  have hj : j ≤ σ.foci.length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp hx).1
  refine h.keeps hj rfl rfl hz (h.onlyAt hx hat) ?_
  rw [setFocus_doneOf (foci := σ.foci) hj rfl]
  simp [Abs.doneOf, hx]

theorem Rel.keepsLeave (h : Rel S σ R Z lets) {j i : Nat} {x : Focus}
    (hx : σ.foci[j]? = some (some x)) (hat : R.at_ j = i) :
    Keeps S σ Z (σ.leave j x x.done)
      (setMarked Z x.list ((Z x.list).set i (x.states, bagMark x.done))) := by
  obtain ⟨_, i', hi', hz⟩ := h.focus j x hx
  have : i' = i := by rw [hat] at hi'; exact (Int.ofNat.inj hi').symm
  subst this
  have hj : j ≤ σ.foci.length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp hx).1
  refine h.keeps hj rfl rfl hz (h.onlyAt hx hat) ?_
  rw [bagMark_doneOf]
  simp [Abs.doneOf, hx]

/-- A list that is not walked gets longer or shorter. -/
theorem keepsList {σ' : Abs} {l : Nat} {zs : Marked} (hno : l ∉ σ.looped)
    (hl : σ'.looped = σ.looped)
    (hother : ∀ (k n : Nat) (z : List Nat × Mark), k < S.lists.length → k ≠ l → (Z k)[n]? = some z →
      σ'.doneOf z.2 = σ.doneOf z.2) : Keeps S σ Z σ' (setMarked Z l zs) := by
  refine ⟨hl, fun k hk hks => ?_⟩
  have hkl : k ≠ l := fun h => hno (h ▸ hk)
  simp only [Abs.flags, setMarked, hkl, _root_.if_false]
  refine List.map_congr_left fun z hz => ?_
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hz
  exact hother k n z hks hkl hn

/-- The value of one line of a body, not the root's. -/
theorem aPlain_sound (h : Rel S σ R Z lets) (hhas : Has S R) (hp : HoldAll R ps params)
    (hg : S.params params) (hfix : ps.all AVal.Fixed = true) {k : Nat} {e : Expr} {v : Value}
    {out : List Abs} (he : eval call params lets e = .ok v) (ha : aPlain S σ ps k e = some out) :
    ∃ σ' ∈ out, Stands S ps params σ Z σ' (Run.setSlot lets k v) := by
  unfold aPlain at ha
  dsimp only at ha
  split at ha
  · rename_i hc
    obtain ⟨rfl, hS, ht⟩ := hc
    split at ha
    case isFalse => cases ha
    rename_i hl
    cases ha
    refine h.newborn (call := call) hhas hfix hp (madeType_sound h hp hg ht he)
      (by simpa using hl) fun t ht => ?_
    exact Known.of_holds (h.knownAt _) (aEval_sound (h.knownAt _) Reads.ok e ps σ.slots hp h.slots he) ht
  · cases ha
    exact ⟨_, List.mem_singleton_self _, R, Z, h.set (aVal_sound h hp hg he), hhas, hp,
      .of_foci rfl rfl⟩

theorem setList_field {n : Name} {fields : List Value} {dims : List (Nat × List Value)}
    {f f' : Nat} {w : Value} (hf : f < fields.length) (R : Real) :
    ({ R with root := .entity n (fields.set f w) dims } : Real).field f' =
      if f' = f then w else fields.getD f' .none := by
  simp only [Real.field, Value.toEnt, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : f' = f
  · subst h; simp [hf]
  · simp [h, Ne.symm h]

/-- The root after a field is set, as a value. -/
theorem Rel.withFields (h : Rel S σ R Z lets) (hp : HoldAll R ps params) {r : Expr}
    {fs : List (Nat × Expr)} {v : Value} (hr : aEval (σ.known S) ps σ.slots r = .root)
    (he : eval call params lets (.entityWith r fs) = .ok v) :
    ∃ n fields dims cs, R.root = .entity n fields dims ∧ tagsOf dims = σ.states ∧
      evalFields call params lets fs = .ok cs ∧ InStates σ.states v ∧
      v.toEnt.fields = replaceFields fields cs := by
  simp only [eval] at he
  obtain ⟨x, hx, he⟩ := bind_ok he
  obtain ⟨cs, hcs, he⟩ := bind_ok he
  cases he
  have := aEval_sound h.known Reads.ok r ps σ.slots hp h.slots hx
  rw [hr] at this
  obtain ⟨n, fields, dims, hroot, hd⟩ := h.root
  rw [show x = R.root from this, hroot]
  exact ⟨n, fields, dims, cs, rfl, hd, hcs, ⟨_, _, dims, rfl, hd⟩, rfl⟩

theorem replaceFields_length : ∀ (cs : List (Nat × Value)) (fields : List Value),
    (replaceFields fields cs).length = fields.length
  | [], _ => rfl
  | (i, v) :: cs, fields => by simp [replaceFields, replaceFields_length cs]

theorem replaceFields_other {f : Nat} : ∀ (cs : List (Nat × Value)) (fields : List Value),
    (∀ c ∈ cs, c.1 ≠ f) → (replaceFields fields cs).getD f .none = fields.getD f .none
  | [], _, _ => rfl
  | (i, v) :: cs, fields, h => by
    rw [replaceFields, replaceFields_other cs _ fun c hc => h c (List.mem_cons_of_mem _ hc)]
    have := h (i, v) List.mem_cons_self
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_ne this]

theorem evalFields_keys : ∀ {fs : List (Nat × Expr)} {cs : List (Nat × Value)},
    evalFields call params lets fs = .ok cs → ∀ c ∈ cs, ∃ x ∈ fs, x.1 = c.1
  | [], cs, h => by simp [evalFields] at h; subst h; simp
  | (i, e) :: fs, cs, h => by
    simp only [evalFields] at h
    obtain ⟨v, _, h⟩ := bind_ok h
    obtain ⟨cs', hcs', h⟩ := bind_ok h
    cases h
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨(i, e), by simp, rfl⟩
    · obtain ⟨x, hx, h⟩ := evalFields_keys hcs' c hc
      exact ⟨x, by simp [hx], h⟩

/-- One field set to a value worked out. -/
theorem evalFields_one {f : Nat} {e : Expr} {cs : List (Nat × Value)}
    (h : evalFields call params lets [(f, e)] = .ok cs) :
    ∃ w, eval call params lets e = .ok w ∧ cs = [(f, w)] := by
  simp only [evalFields] at h
  obtain ⟨v, hv, h⟩ := bind_ok h
  cases h
  exact ⟨v, hv, rfl⟩

/-- `alone` changes how the entities are followed, never the entities. -/
theorem Rel.aloneTo (h : Rel S σ R Z lets) (l j : Nat) : ∀ n,
    (∃ Z', Rel S (σ.aloneTo l j n) R Z' lets ∧ Keeps S σ Z (σ.aloneTo l j n) Z') ∧ (σ.aloneTo l j n).states = σ.states ∧
      (σ.aloneTo l j n).foci.length = σ.foci.length ∧
      ∀ (i : Nat) (x : Focus), i < n → (σ.aloneTo l j n).foci[i]? = some (some x) →
        x.list = l → i = j
  | 0 => ⟨⟨Z, h, .refl⟩, rfl, rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨⟨Z', h', hk'⟩, hs, hlen, honly⟩ := Rel.aloneTo h l j n
    unfold Abs.aloneTo
    have keep : ∀ (_ : ∀ x, (σ.aloneTo l j n).foci[n]? = some (some x) → x.list = l → n = j),
        ∀ (i : Nat) (x : Focus), i < n + 1 → (σ.aloneTo l j n).foci[i]? = some (some x) →
          x.list = l → i = j := fun hn i x hi hx hxl => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact honly i x hi hx hxl
      · exact hn x hx hxl
    dsimp only
    split
    · rename_i x hx
      split
      · rename_i hc
        obtain ⟨_, i, hat, _⟩ := h'.focus n x hx
        have hnl : n < (σ.aloneTo l j n).foci.length := (List.getElem?_eq_some_iff.mp hx).1
        refine ⟨⟨_, h'.leave hx hat x.done, hk'.trans (h'.keepsLeave hx hat)⟩, hs, ?_, fun i y hi hy hyl => ?_⟩
        · simp only [Abs.leave, setFocus, hnl, _root_.if_true, List.length_set]; exact hlen
        · simp only [Abs.leave] at hy
          rw [setFocus_get (Nat.le_of_lt hnl)] at hy
          split at hy
          · cases hy
          · exact honly i y (by omega) hy hyl
      · rename_i hc
        refine ⟨⟨Z', h', hk'⟩, hs, hlen, keep fun y hy hyl => ?_⟩
        rw [hx] at hy; cases hy
        exact Classical.byContradiction fun hne => hc ⟨hyl, hne⟩
    · rename_i hno
      exact ⟨⟨Z', h', hk'⟩, hs, hlen, keep fun y hy _ => absurd hy (hno y)⟩

/-- **A change of the root is followed**: what `aWith` gives stands for the
root with the fields set. -/
theorem Rel.aWith (h : Rel S σ R Z lets) (hhas : Has S R) (hp : HoldAll R ps params)
    (hg : S.params params) {r : Expr} {fs : List (Nat × Expr)} {v : Value} {out : List Abs}
    (hr : aEval (σ.known S) ps σ.slots r = .root)
    (he : eval call params lets (.entityWith r fs) = .ok v) (ha : aWith S σ ps fs = some out) :
    ∃ σ' ∈ out, ∃ Z', Rel S σ' { R with root := v } Z' lets ∧ Has S { R with root := v } ∧ Keeps S σ Z σ' Z' := by
  obtain ⟨n, fields, dims, cs, hroot, hd, hcs, hv, hvf⟩ := h.withFields hp hr he
  have hhas' : Has S { R with root := v } :=
    ⟨hhas.nodup, fun f hf => by
      have := hhas.field f hf
      simp only [hvf, replaceFields_length]; simpa [hroot, Value.toEnt] using this⟩
  have hfield : ∀ f, ({ R with root := v } : Real).field f = (replaceFields fields cs).getD f .none :=
    fun f => by simp [Real.field, hvf]
  have hold : ∀ f, R.field f = fields.getD f .none := fun f => by
    simp [Real.field, hroot, Value.toEnt]
  -- Setting field `f`, which is owned list `l`, leaves the other lists.
  have hset : ∀ {f l : Nat} {w : Value}, S.lists[l]? = some f → cs = [(f, w)] →
      ({ R with root := v } : Real).field f = w ∧
        ∀ (k f' : Nat), S.lists[k]? = some f' → k ≠ l →
          ({ R with root := v } : Real).field f' = R.field f' := by
    intro f l w hf hc
    have hlt : f < fields.length := by
      simpa [hroot, Value.toEnt] using hhas.field f (List.mem_of_getElem? hf)
    refine ⟨?_, fun k f' hk hkl => ?_⟩
    · rw [hfield, hc]; simp [replaceFields, List.getD_eq_getElem?_getD, hlt]
    · rw [hfield, hold, hc]
      refine replaceFields_other _ _ fun c hc => ?_
      simp at hc; subst hc
      intro heq
      simp only at heq
      subst heq
      exact hkl (nodup_get hhas.nodup hk hf)
  unfold States.aWith at ha
  dsimp only at ha
  split at ha
  · -- No owned list is set.
    rename_i hall
    cases ha
    refine ⟨_, List.mem_singleton_self _, Z, h.touch hv fun k f hk => ?_, hhas', .of_foci rfl rfl⟩
    rw [hfield, hold]
    refine replaceFields_other _ _ fun c hc heq => ?_
    obtain ⟨x, hx, hxc⟩ := evalFields_keys hcs c hc
    have := List.all_eq_true.mp hall x hx
    rw [hxc, heq] at this
    have hmem := List.mem_of_getElem? hk
    simp [List.idxOf?] at this
    exact this f hmem rfl
  · split at ha
    · -- The entity at a position changes.
      rename_i f r' f' p item _
      split at ha
      case isFalse => cases ha
      rename_i hc
      obtain ⟨rfl, hr'⟩ := hc
      split at ha
      case h_2 => cases ha
      rename_i l j hl hj
      split at ha
      case h_2 => cases ha
      rename_i x hx
      split at ha
      case isFalse => cases ha
      rename_i hxl
      subst hxl
      simp only [Option.map_eq_some_iff] at ha
      obtain ⟨t, ht, rfl⟩ := ha
      obtain ⟨w, hw, rfl⟩ := evalFields_one hcs
      have hf := idxOf?_get hl
      obtain ⟨hnew, hsame⟩ := hset hf rfl
      obtain ⟨_, i, hat, hz⟩ := h.focus j x hx
      rw [eval] at hw
      obtain ⟨y, hy, hw⟩ := bind_ok hw
      have hyf := h.readField hp hr' hy
      subst hyf
      obtain ⟨q, hq, hw⟩ := bind_ok hw
      have hq' := aEval_sound h.known Reads.ok p ps σ.slots hp h.slots hq
      rw [hj] at hq'
      rw [show q = .int (R.at_ j) from hq', hat] at hw
      -- The entity there is in the states of the focus.
      have hok := h.list _ _ hf
      have hi : i < (R.field f).items.length := by
        rw [hok.length]; exact (List.getElem?_eq_some_iff.mp hz).1
      dsimp only at hw
      rw [if_pos (Int.natCast_nonneg i), Int.toNat_natCast, List.getElem?_eq_getElem hi] at hw
      obtain ⟨u, hu, hw⟩ := bind_ok hw
      cases hw
      have hin := hok.states i _ _ _ (List.getElem?_eq_getElem hi) hz
      have hu' := aEval_sound h.known Reads.ok item (.ent x.states :: ps) σ.slots
        (HoldAll.cons hin hp) h.slots hu
      exact ⟨_, List.mem_singleton_self _, _, h.update hx hat hf hv (Known.of_holds h.known hu' ht)
        (by rw [hnew]; simp [Value.items]) hsame, hhas', h.keepsUpdate hx hat⟩
    · -- An entity is appended.
      rename_i f r' f' item _
      split at ha
      case isFalse => cases ha
      rename_i hc
      obtain ⟨rfl, hr'⟩ := hc
      split at ha
      case h_2 => cases ha
      rename_i l hl
      split at ha
      case isTrue => cases ha
      rename_i hno
      obtain ⟨w, hw, rfl⟩ := evalFields_one hcs
      have hf := idxOf?_get hl
      obtain ⟨hnew, hsame⟩ := hset hf rfl
      simp only [eval] at hw
      obtain ⟨y, hy, hw⟩ := bind_ok hw
      have hyf := h.readField hp hr' (by simpa only [eval] using hy)
      subst hyf
      obtain ⟨u, hu, hw⟩ := bind_ok hw
      cases hw
      have go : ∀ t, InStates t u → ∃ Z', Rel S (σ.append l t) { R with root := v } Z' lets ∧
          Has S { R with root := v } ∧ Keeps S σ Z (σ.append l t) Z' := fun t ht =>
        ⟨_, h.append hf hv ht (by rw [hnew]; simp [Value.items]) hsame, hhas',
          keepsList hno rfl fun _ _ z _ _ _ => by cases z.2 <;> rfl⟩
      split at ha
      · rename_i t ht
        cases ha
        exact ⟨_, List.mem_singleton_self _, go t (Known.of_holds h.known
          (aEval_sound h.known Reads.ok item ps σ.slots hp h.slots hu) ht)⟩
      · split at ha
        case h_2 => cases ha
        rename_i n' tags hs
        split at ha
        case isFalse => cases ha
        rename_i ht
        cases ha
        obtain ⟨t, htm, hin⟩ := Reads.starts (call := call) hs (madeType_sound h hp hg ht hu)
        exact ⟨_, List.mem_map_of_mem htm, go t hin⟩
    · -- An entity leaves the list.
      rename_i f r' f' p _
      split at ha
      case isFalse => cases ha
      rename_i hc
      obtain ⟨rfl, hr'⟩ := hc
      split at ha
      case h_2 => cases ha
      rename_i l j hl hj
      split at ha
      case h_2 => cases ha
      rename_i x hx
      split at ha
      case isFalse => cases ha
      rename_i hc
      obtain ⟨hxl, hno⟩ := hc
      subst hxl
      cases ha
      obtain ⟨w, hw, rfl⟩ := evalFields_one hcs
      have hf := idxOf?_get hl
      obtain ⟨hnew, hsame⟩ := hset hf rfl
      simp only [eval] at hw
      obtain ⟨y, hy, hw⟩ := bind_ok hw
      have hyf := h.readField hp hr' (by simpa only [eval] using hy)
      subst hyf
      obtain ⟨q, hq, hw⟩ := bind_ok hw
      have hq' := aEval_sound h.known Reads.ok p ps σ.slots hp h.slots hq
      rw [hj] at hq'
      obtain ⟨⟨Z', h', hk'⟩, hs, hlen, honly⟩ := h.aloneTo x.list j σ.foci.length
      obtain ⟨_, i, hat, hz⟩ := h'.focus j x hx
      rw [show q = .int (R.at_ j) from hq', hat] at hw
      cases hw
      refine ⟨_, List.mem_singleton_self _, _, h'.drop hx hat hf (fun j' x' hx' hxl => ?_) (by rw [hs]; exact hv)
        (by rw [hnew]; simp [Value.items]) hsame, hhas', hk'.trans (keepsList
          (by rw [hk'.looped]; exact hno) rfl fun k n z hk hkl hz' => ?_)⟩
      case refine_2 =>
        refine doneOf_other (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hx).1) rfl fun hm => ?_
        exact hkl (h'.onlyAt hx hat k n z.1 hk (by rw [hz', ← hm])).1
      exact honly j' x' (by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hx').1) hx' hxl
    · cases ha

theorem findIdx_some {α : Type} (p : α → Bool) : ∀ {xs : List α} {i : Nat},
    findIdx p xs = some i → i < xs.length
  | [], _, h => by simp [findIdx] at h
  | x :: xs, i, h => by
    unfold findIdx at h
    split at h
    · cases h; simp
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      have := findIdx_some p hj
      simp; omega

/-- **Any entity of a list may be the one looked for**, and `picks` has a
state for it. -/
theorem Rel.picks (h : Rel S σ R Z lets) (hhas : Has S R)
    (hfix : ps.all AVal.Fixed = true) (hp : HoldAll R ps params) {l f i k : Nat}
    (hf : S.lists[l]? = some f) (hi : i < (R.field f).items.length) :
    ∃ σ' ∈ σ.picks l k, Stands S ps params σ Z σ' (Run.setSlot lets k (.int i)) := by
  have hl : l < S.lists.length := (List.getElem?_eq_some_iff.mp hf).1
  have hi' : i < (Z l).length := by rw [← (h.list l f hf).length]; exact hi
  obtain ⟨⟨t, m⟩, hz⟩ : ∃ z, (Z l)[i]? = some z := ⟨_, List.getElem?_eq_getElem hi'⟩
  have bag : ∀ d, m = bagMark d →
      ∃ σ' ∈ σ.picks l k, Stands S ps params σ Z σ' (Run.setSlot lets k (.int i)) := by
    rintro d rfl
    obtain ⟨b, hb, hrel⟩ := h.enter hl hz
    have ha := List.getElem?_eq_getElem (show l < σ.lists.length by rw [h.size]; exact hl)
    have hg : σ.lists.getD l {} = σ.lists[l]'(by rw [h.size]; exact hl) := by
      simp [List.getD_eq_getElem?_getD, ha]
    refine ⟨(σ.enter l d t b).setSlot k (.pos σ.fresh), ?_, _, _, hrel.set (by simp [AVal.Holds]),
      ⟨hhas.nodup, hhas.field⟩, hp.fixed rfl hfix, (h.keepsEnter (b := b) hz).trans (.of_foci rfl rfl)⟩
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨d, by cases d <;> simp, ?_⟩)
    refine List.mem_flatMap.mpr ⟨t, ?_, List.mem_map.mpr ⟨b, hb, rfl⟩⟩
    rw [hg]
    exact ((h.bags l _ ha d).mem t).mpr (List.mem_of_getElem? hz)
  cases m with
  | rest => exact bag false rfl
  | done => exact bag true rfl
  | focus j =>
    obtain ⟨⟨d, hj⟩, hat⟩ := h.only l i t j hl hz
    refine ⟨σ.setSlot k (.pos j), List.mem_append_left _ (List.mem_filterMap.mpr ⟨j, ?_, ?_⟩),
      R, Z, h.set (by simp [AVal.Holds, hat]), hhas, hp, .of_foci rfl rfl⟩
    · exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp hj).1
    · simp [hj]

/-- **One line is followed**: where the abstract state stands for the real
one before `let slot k = e`, one of those `aLet` gives does after it. -/
theorem aLet_sound (h : Rel S σ R Z lets) (hhas : Has S R) (hp : HoldAll R ps params)
    (hg : S.params params)
    (hfix : ps.all AVal.Fixed = true) {k : Nat}
    {e : Expr} {v : Value} {out : List Abs} (he : eval call params lets e = .ok v)
    (ha : aLet S σ ps k e = some out) :
    ∃ σ' ∈ out, Stands S ps params σ Z σ' (Run.setSlot lets k v) := by
  have plain := @aPlain_sound call S _ σ R Z ps params lets h hhas hp hg hfix k _ v out he
  unfold aLet at ha
  dsimp only at ha
  split at ha
  · rename_i r f fld key
    split at ha
    case isFalse => exact plain ha
    rename_i hr
    split at ha
    case h_2 => exact plain ha
    rename_i l hl
    cases ha
    rw [eval] at he
    obtain ⟨y, hy, he⟩ := bind_ok he
    have := h.readField hp hr hy
    subst this
    obtain ⟨q, _, he⟩ := bind_ok he
    cases he
    split
    · rename_i i hi
      obtain ⟨σ', hm, hs⟩ := h.picks hhas hfix hp (k := k) (idxOf?_get hl) (findIdx_some _ hi)
      exact ⟨σ', List.mem_cons_of_mem _ hm, hs⟩
    · exact ⟨_, List.mem_cons_self, R, Z, h.set (by simp [AVal.Holds]), hhas, hp, .of_foci rfl rfl⟩
  · rename_i r d t fields
    split at ha
    case isFalse => exact plain ha
    rename_i hr
    cases ha
    simp only [eval] at he
    obtain ⟨x, hx, he⟩ := bind_ok he
    obtain ⟨held, _, he⟩ := bind_ok he
    cases he
    have := aEval_sound h.known Reads.ok r ps σ.slots hp h.slots hx
    rw [hr] at this
    obtain ⟨n, fs, ds, hroot, hd⟩ := h.root
    rw [show x = R.root from this, hroot]
    refine ⟨_, List.mem_singleton_self _, _, _, (h.touch (states := σ.states.set d t)
      (v := (Value.entity n fs (ds.set d (t, held)))) ⟨n, fs, _, rfl, ?_⟩ fun k f hk => ?_).set ?_,
      ⟨hhas.nodup, fun f hf => ?_⟩, hp.fixed rfl hfix, .of_foci rfl rfl⟩
    · simp [← hd, tagsOf, List.map_set]
    · simp [Real.field, hroot, Value.toEnt]
    · rfl
    · have := hhas.field f hf
      simpa [hroot, Value.toEnt] using this
  · rename_i r fs
    split at ha
    case isFalse => exact plain ha
    rename_i hr
    simp only [Option.map_eq_some_iff] at ha
    obtain ⟨σs, hσ, rfl⟩ := ha
    obtain ⟨σ', hm, Z', hrel, hhas', hk⟩ := h.aWith hhas hp hg hr he hσ
    exact ⟨_, List.mem_map_of_mem hm, _, Z', hrel.set rfl, hhas', hp.fixed rfl hfix, hk.trans (.of_foci rfl rfl)⟩
  · exact plain ha

end
end Entia.States
