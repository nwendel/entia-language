import Entia.Core.StateRuns

/-!
# Loops and whole bodies on abstract states (SPEC.md §7.14.7)

`aBlock` runs a body on an abstract state and gives every way it may end.
A loop is run until no round gives a state that was not seen; a loop over
an owned list, `0` to its last position, takes each entity once: the ones
it is done with are marked, and only where none is left does the body go
on. `aBlock_sound`: a real run ends in one of those ways.
-/

namespace Entia.States
open Entia.Core Entia.Run

/-- The ways a body may end: the state then, and the value returned, or
none where its end is reached. -/
abbrev Ends := List (Abs × Option AVal)

/-- What `f` gives for every one, together. -/
def collect {α β : Type} (f : α → Option (List β)) : List α → Option (List β)
  | [] => some []
  | x :: xs =>
    match f x, collect f xs with
    | some ys, some zs => some (ys ++ zs)
    | _, _ => none

/-- The loop is done with the entity in focus `j`. -/
def Abs.mark (σ : Abs) (j : Nat) (x : Focus) : Abs :=
  { σ with foci := setFocus σ.foci j (some { x with done := true }) }

/-- The next round of the loop over list `l`: any entity it is not done
with, its position in slot `k`. -/
def Abs.nexts (σ : Abs) (l k : Nat) : List Abs :=
  ((List.range σ.foci.length).filterMap fun j =>
    match σ.foci[j]? with
    | some (some x) =>
      if x.list = l ∧ x.done = false then some ((σ.mark j x).setSlot k (.pos j)) else none
    | _ => none) ++
  (σ.lists.getD l {}).rest.flatMap fun t =>
    ((σ.lists.getD l {}).rest.take t).map fun b =>
      ((σ.enter l false t b).mark σ.fresh ⟨l, t, false⟩).setSlot k (.pos σ.fresh)

/-- Every focus before `n` that no slot names goes back to its bag. -/
def Abs.tidyTo (σ : Abs) : Nat → Abs
  | 0 => σ
  | n + 1 =>
    match (σ.tidyTo n).foci[n]? with
    | some (some x) => if (σ.tidyTo n).slots.contains (.pos n) then σ.tidyTo n
        else (σ.tidyTo n).leave n x x.done
    | _ => σ.tidyTo n

/-- The end of a round: the slots of the loop's body mean nothing now. -/
def Abs.tidy (σ : Abs) (k : Nat) : Abs :=
  let σ' := { σ with slots := σ.slots.take k, types := σ.types.take k }
  σ'.tidyTo σ'.foci.length

/-- How a loop walks. -/
inductive Walk where
  /-- Over integers that are no positions of an owned list. -/
  | free
  /-- Over an owned list that a loop around it walks: any entity. -/
  | any (l : Nat)
  /-- Over an owned list: each entity once. -/
  | once (l : Nat)
  deriving Repr, DecidableEq

/-- No loop is done with any entity of list `l`. -/
def Abs.unwalked (σ : Abs) (l : Nat) : Bool :=
  (σ.lists.getD l {}).done.isEmpty && σ.foci.all fun
    | some x => x.list != l || !x.done
    | none => true

def walkOf (S : Shape) (σ : Abs) (ps : List AVal) (a b : Expr) : Walk :=
  match a, b with
  | .int 0, .arith .sub false (.count (.field r f)) (.int 1) =>
    if aEval (σ.known S) ps σ.slots r = .root then
      match S.lists.idxOf? f with
      | some l => if l ∈ σ.looped then .any l else if σ.unwalked l then .once l else .free
      | none => .free
    else .free
  | _, _ => .free

def Walk.enter (σ : Abs) : Walk → Abs
  | .once l => { σ with looped := l :: σ.looped }
  | _ => σ

def Walk.starts (k : Nat) (σ : Abs) : Walk → List Abs
  | .free => [σ.setSlot k (.made .int)]
  | .any l => σ.picks l k
  | .once l => σ.nexts l k

/-- The loop over list `l` has ended: it is done with none. -/
def Abs.reset (σ : Abs) (l : Nat) (looped : List Nat) : Abs :=
  { σ with
    lists := σ.lists.set l { rest := (σ.lists.getD l {}).done, done := [] }
    foci := σ.foci.map fun
      | some x => some (if x.list = l then { x with done := false } else x)
      | none => none
    looped }

/-- The state after a loop, if it may end where it is: a loop over a list
does where no entity is left. -/
def Walk.leave (looped : List Nat) (σ : Abs) : Walk → Option Abs
  | .once l =>
    if (σ.lists.getD l {}).rest.isEmpty && σ.foci.all fun
        | some x => x.list != l || x.done
        | none => true
    then some (σ.reset l looped) else none
  | _ => some σ

/-- Every state the rounds give, from the ones in the second argument on,
with what a round gives from each. -/
def close (round : Abs → Option Ends) : Nat → List Abs → List (Abs × Ends) →
    Option (List (Abs × Ends))
  | _, [], seen => some seen
  | 0, _ :: _, _ => none
  | n + 1, σ :: todo, seen =>
    if seen.any (·.1 = σ) then close round n todo seen
    else match round σ with
      | some outs =>
        close round n
          ((outs.filterMap fun o => if o.2.isNone then some o.1 else none) ++ todo)
          ((σ, outs) :: seen)
      | none => none

/-- Every way a body may end from an abstract state, or `none` where the
checker cannot follow it. -/
def aBlock (fuel : Nat) (S : Shape) (ps : List AVal) : Block → Abs → Option Ends
  | .done, σ => some [(σ, none)]
  | .ret e, σ => some [(σ, some (aEval (σ.known S) ps σ.slots e))]
  | .letS k e rest, σ =>
    match aLet S σ ps k e with
    | some σs => collect (fun σ' => aBlock fuel S ps rest (σ'.typeSlot k ((σ.known S (S.lets k)).infer e))) σs
    | none => none
  | .check _ _ rules rest, σ =>
    if rules.any fun c => aEval (σ.known S) ps σ.slots c.1 = .bool false then some []
    else aBlock fuel S ps rest σ
  | .ifS c thn els rest, σ =>
    let v := aEval (σ.known S) ps σ.slots c
    match (if v = .bool false then some [] else aBlock fuel S ps thn σ),
        (if v = .bool true then some [] else aBlock fuel S ps els σ) with
    | some xs, some ys =>
      collect (fun
        | (σ', none) => aBlock fuel S ps rest σ'
        | (σ', some a) => some [(σ', some a)]) (xs ++ ys)
    | _, _ => none
  | .loop k a b body rest, σ =>
    let walk := walkOf S σ ps a b
    let round := fun σ' => (collect (fun σ => aBlock fuel S ps body (σ.typeSlot k (some .int)))
        (walk.starts k σ')).map
      (·.map fun o => if o.2.isNone then (o.1.tidy k, none) else o)
    match close round fuel [walk.enter σ] [] with
    | some seen =>
      match collect (aBlock fuel S ps rest) (seen.filterMap fun p => walk.leave σ.looped p.1) with
      | some ends => some (seen.flatMap (·.2.filter (·.2.isSome)) ++ ends)
      | none => none
    | none => none
  -- What a command does is not in the body of an action.
  | _, _ => none

/-! ## Proof -/

theorem collect_mem {α β : Type} {f : α → Option (List β)} : ∀ {xs : List α} {out : List β},
    collect f xs = some out → ∀ x ∈ xs, ∃ ys, f x = some ys ∧ ∀ y ∈ ys, y ∈ out
  | [], _, _, _, h => by simp at h
  | x :: xs, out, h, z, hz => by
    simp only [collect] at h
    split at h
    case h_2 => cases h
    rename_i ys zs hy hzs
    cases h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨ys, hy, fun y h => List.mem_append_left _ h⟩
    · obtain ⟨ws, hw, hin⟩ := collect_mem hzs z hz
      exact ⟨ws, hw, fun y h => List.mem_append_right _ (hin y h)⟩

/-- `close` gives a set no round leaves. -/
theorem close_closed {round : Abs → Option Ends} : ∀ {n : Nat} {todo : List Abs}
    {seen W : List (Abs × Ends)}, close round n todo seen = some W →
    (∀ p ∈ seen, round p.1 = some p.2 ∧ ∀ σ, (σ, none) ∈ p.2 →
      (∃ q ∈ seen, q.1 = σ) ∨ σ ∈ todo) →
    (∀ p ∈ seen, p ∈ W) ∧ (∀ σ ∈ todo, ∃ q ∈ W, q.1 = σ) ∧
      ∀ p ∈ W, round p.1 = some p.2 ∧ ∀ σ, (σ, none) ∈ p.2 → ∃ q ∈ W, q.1 = σ
  | n, [], seen, W, h, hs => by
    have : seen = W := by cases n <;> simpa [close] using h
    subst this
    exact ⟨fun _ h => h, by simp, fun p hp => ⟨(hs p hp).1, fun σ hσ => by
      simpa using (hs p hp).2 σ hσ⟩⟩
  | 0, _ :: _, _, _, h, _ => by simp [close] at h
  | n + 1, σ :: todo, seen, W, h, hs => by
    simp only [close] at h
    split at h
    · rename_i hin
      obtain ⟨q, hq, hqσ⟩ := List.any_eq_true.mp hin
      have hqσ : q.1 = σ := by simpa using hqσ
      obtain ⟨h1, h2, h3⟩ := close_closed h fun p hp => ⟨(hs p hp).1, fun σ' hσ' => by
        rcases (hs p hp).2 σ' hσ' with h | h
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl ⟨q, hq, hqσ⟩
          · exact Or.inr h⟩
      refine ⟨h1, fun σ' hσ' => ?_, h3⟩
      rcases List.mem_cons.mp hσ' with rfl | hσ'
      · exact ⟨q, h1 q hq, hqσ⟩
      · exact h2 σ' hσ'
    · split at h
      case h_2 => cases h
      rename_i outs hout
      obtain ⟨h1, h2, h3⟩ := close_closed h fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · refine ⟨hout, fun σ' hσ' => Or.inr (List.mem_append_left _ ?_)⟩
          exact List.mem_filterMap.mpr ⟨_, hσ', by simp⟩
        · refine ⟨(hs p hp).1, fun σ' hσ' => ?_⟩
          rcases (hs p hp).2 σ' hσ' with ⟨q, hq, h⟩ | h
          · exact Or.inl ⟨q, List.mem_cons_of_mem _ hq, h⟩
          · rcases List.mem_cons.mp h with rfl | h
            · exact Or.inl ⟨_, List.mem_cons_self, rfl⟩
            · exact Or.inr (List.mem_append_right _ h)
      refine ⟨fun p hp => h1 p (List.mem_cons_of_mem _ hp), fun σ' hσ' => ?_, h3⟩
      rcases List.mem_cons.mp hσ' with rfl | hσ'
      · exact ⟨_, h1 _ List.mem_cons_self, rfl⟩
      · exact h2 σ' (List.mem_append_right _ hσ')

section
variable {call : Nat → List Value → Except Failure Value} {S : Shape} [Reads S call] {σ : Abs} {R : Real}
  {Z : Nat → Marked} {ps : List AVal} {params lets : List Value}

theorem Rel.mark (h : Rel S σ R Z lets) {j : Nat} {x : Focus}
    (hx : σ.foci[j]? = some (some x)) : Rel S (σ.mark j x) R Z lets := by
  have hj : j ≤ σ.foci.length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp hx).1
  exact { h with
    focus := fun j' x' hx' => by
      simp only [Abs.mark, setFocus_get hj] at hx'
      split at hx'
      · rename_i heq; subst heq
        cases hx'
        exact h.focus j' x hx
      · exact h.focus j' x' hx'
    only := fun l i t j' hl hz => by
      obtain ⟨⟨d, h1⟩, h2⟩ := h.only l i t j' hl hz
      refine ⟨?_, h2⟩
      simp only [Abs.mark, setFocus_get hj]
      by_cases heq : j' = j
      · subst heq
        rw [hx] at h1; cases h1
        exact ⟨true, by simp⟩
      · exact ⟨d, by simp [heq, h1]⟩ }

/-- Marking one entity sets its flag, and no other. -/
theorem Rel.mark_flags (h : Rel S σ R Z lets) {j i : Nat} {x : Focus}
    (hx : σ.foci[j]? = some (some x)) (hat : R.at_ j = i) {k : Nat} (hk : k < S.lists.length) :
    (σ.mark j x).flags Z k = if k = x.list then (σ.flags Z k).set i true else σ.flags Z k := by
  have hj : j ≤ σ.foci.length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨_, i', hi', hz⟩ := h.focus j x hx
  have : i' = i := by rw [hat] at hi'; exact (Int.ofNat.inj hi').symm
  subst this
  have other : ∀ n z, (Z k)[n]? = some z → ¬ (k = x.list ∧ n = i') →
      (σ.mark j x).doneOf z.2 = σ.doneOf z.2 := fun n z hzn hne =>
    doneOf_other hj rfl fun hm => hne (h.onlyAt hx hat k n z.1 hk (by rw [hzn, ← hm]))
  refine List.ext_getElem? fun n => ?_
  split
  · rename_i hkl
    subst hkl
    rw [List.getElem?_set]
    split
    · rename_i hn; subst hn
      have := (List.getElem?_eq_some_iff.mp hz).1
      rw [flags_get, hz]
      simp only [Option.map_some, setFocus_doneOf (σ := σ.mark j x) (foci := σ.foci) hj rfl]
      simp [Abs.flags, this]
    · rename_i hn
      rw [flags_get, flags_get]
      cases hzn : (Z x.list)[n]? with
      | none => rfl
      | some z => simp [other n z hzn fun h => hn h.2.symm]
  · rename_i hkl
    rw [flags_get, flags_get]
    cases hzn : (Z k)[n]? with
    | none => rfl
    | some z => simp [other n z hzn fun h => hkl h.1]

theorem flags_length (h : Rel S σ R Z lets) {l f : Nat} (hf : S.lists[l]? = some f) :
    (σ.flags Z l).length = (R.field f).items.length := by
  rw [(h.list l f hf).length]; simp [Abs.flags]

/-- **The next round is followed**: the entity at a position the loop is
not done with is one `nexts` takes, and the loop is done with it then. -/
theorem Rel.nexts (h : Rel S σ R Z lets) (hhas : Has S R) (hfix : ps.all AVal.Fixed = true)
    (hp : HoldAll R ps params) {l i k : Nat} (hl : l < S.lists.length)
    (hi : (σ.flags Z l)[i]? = some false) :
    ∃ σ' ∈ σ.nexts l k, ∃ R' Z', Rel S σ' R' Z' (Run.setSlot lets k (.int i)) ∧ Has S R' ∧
      HoldAll R' ps params ∧ σ'.looped = σ.looped ∧
      ∀ n < S.lists.length, σ'.flags Z' n = if n = l then (σ.flags Z n).set i true else σ.flags Z n := by
  rw [flags_get] at hi
  obtain ⟨⟨t, m⟩, hz, hm⟩ := Option.map_eq_some_iff.mp hi
  have slot : ∀ (σ' : Abs) (Z' : Nat → Marked) (a : AVal) n,
      (σ'.setSlot k a).flags Z' n = σ'.flags Z' n := fun σ' Z' a n =>
    List.map_congr_left fun z _ => by cases z.2 <;> rfl
  cases m with
  | done => cases hm
  | rest =>
    have ha := List.getElem?_eq_getElem (show l < σ.lists.length by rw [h.size]; exact hl)
    have hg : σ.lists.getD l {} = σ.lists[l]'(by rw [h.size]; exact hl) := by
      simp [List.getD_eq_getElem?_getD, ha]
    obtain ⟨b, hb, hrel⟩ := h.enter (d := false) hl hz
    have hx : (σ.enter l false t b).foci[σ.fresh]? = some (some ⟨l, t, false⟩) := by
      simp [Abs.enter, setFocus_get σ.fresh_le]
    refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ?_, List.mem_map.mpr
      ⟨b, hb, rfl⟩⟩), _, _, (hrel.mark hx).set (by simp [AVal.Holds]), ⟨hhas.nodup, hhas.field⟩,
      hp.fixed rfl hfix, rfl, fun n hn => ?_⟩
    · rw [hg]
      exact ((h.bags l _ ha false).mem t).mpr (List.mem_of_getElem? hz)
    · rw [slot, hrel.mark_flags hx (i := i) (by simp) hn]
      have : (σ.enter l false t b).flags
          (setMarked Z l ((Z l).set i (t, .focus σ.fresh))) n = σ.flags Z n := by
        have := (Rel.keepsEnter (σ := { σ with looped := List.range S.lists.length })
          (b := b) { h with } (d := false) hz).flags n (List.mem_range.mpr hn) hn
        refine Eq.trans (List.map_congr_left fun z _ => ?_) (this.trans
          (List.map_congr_left fun z _ => ?_)) <;> cases z.2 <;> rfl
      rw [this]
  | focus j =>
    obtain ⟨⟨d, hj⟩, hat⟩ := h.only l i t j hl hz
    have hd : d = false := by simpa [Abs.doneOf, hj] using hm
    subst hd
    refine ⟨_, List.mem_append_left _ (List.mem_filterMap.mpr ⟨j, List.mem_range.mpr
      (List.getElem?_eq_some_iff.mp hj).1, by rw [hj]; simp; rfl⟩), R, Z,
      (h.mark hj).set (a := .pos j) (by simp [AVal.Holds, hat]), hhas, hp, rfl, fun n hn => ?_⟩
    exact (slot (σ.mark j ⟨l, t, false⟩) Z (.pos j) n).trans (h.mark_flags hj hat hn)

/-- Going back to the bags changes nothing of the real run. -/
theorem Rel.tidyTo (h : Rel S σ R Z lets) : ∀ n,
    ∃ Z', Rel S (σ.tidyTo n) R Z' lets ∧ Keeps S σ Z (σ.tidyTo n) Z'
  | 0 => ⟨Z, h, .refl⟩
  | n + 1 => by
    obtain ⟨Z', h', hk⟩ := h.tidyTo n
    unfold Abs.tidyTo
    split
    · rename_i x hx
      split
      · exact ⟨Z', h', hk⟩
      · obtain ⟨_, i, hat, _⟩ := h'.focus n x hx
        exact ⟨_, h'.leave hx hat x.done, hk.trans (h'.keepsLeave hx hat)⟩
    · exact ⟨Z', h', hk⟩

theorem Rel.tidy (h : Rel S σ R Z lets) (k : Nat) :
    ∃ Z', Rel S (σ.tidy k) R Z' lets ∧ Keeps S σ Z (σ.tidy k) Z' := by
  have h' : Rel S { σ with slots := σ.slots.take k, types := σ.types.take k } R Z lets :=
    { h with
      slots := fun n v hv => by
        have := h.slots n v hv
        rw [List.getD_eq_getElem?_getD, List.getElem?_take]
        split
        · rwa [← List.getD_eq_getElem?_getD]
        · trivial
      short := by have := h.short; simp; omega
      types := fun n t ht => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_take] at ht
        split at ht
        · exact h.types n t (by rwa [List.getD_eq_getElem?_getD])
        · cases ht }
  obtain ⟨Z', h1, h2⟩ := h'.tidyTo σ.foci.length
  exact ⟨Z', h1, Keeps.trans (Z' := Z) (σ' := { σ with slots := σ.slots.take k, types := σ.types.take k }) (.of_foci rfl rfl) h2⟩

/-- The loop over a list has ended: each entity is as it was, and no loop is
done with it. -/
theorem Rel.reset (h : Rel S σ R Z lets) {l : Nat} (hl : l < S.lists.length)
    (hrest : (σ.lists.getD l {}).rest = []) (looped : List Nat) :
    ∃ Z', Rel S (σ.reset l looped) R Z' lets ∧
      ∀ n < S.lists.length, n ≠ l → (σ.reset l looped).flags Z' n = σ.flags Z n := by
  have hl' : l < σ.lists.length := by rw [h.size]; exact hl
  have ha := List.getElem?_eq_getElem hl'
  have hg : σ.lists.getD l {} = σ.lists[l] := by simp [List.getD_eq_getElem?_getD, ha]
  let un : List Nat × Mark → List Nat × Mark := fun z =>
    (z.1, if z.2 = .done then .rest else z.2)
  have hnorest : ∀ t, (t, Mark.rest) ∉ Z l := fun t ht => by
    have := ((h.bags l _ ha false).mem t).mpr ht
    rw [← hg] at this
    rw [show (σ.lists.getD l {}).bag false = (σ.lists.getD l {}).rest from rfl, hrest] at this
    cases this
  have hfoci : ∀ (j : Nat) (x : Focus), (σ.reset l looped).foci[j]? = some (some x) →
      ∃ d, σ.foci[j]? = some (some { x with done := d }) := by
    intro j x hx
    simp only [Abs.reset, List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    cases y with
    | none => cases hx
    | some y =>
      refine ⟨y.done, ?_⟩
      rw [hy]
      simp only [Option.some.injEq] at hx ⊢
      subst hx
      split <;> rfl
  have hget : ∀ (i : Nat) (t : List Nat) (j : Nat),
      ((Z l).map un)[i]? = some (t, Mark.focus j) ↔ (Z l)[i]? = some (t, Mark.focus j) := by
    intro i t j
    rw [List.getElem?_map]
    cases (Z l)[i]? with
    | none => simp
    | some z =>
      obtain ⟨s, m⟩ := z
      cases m <;> simp [un]
  refine ⟨setMarked Z l ((Z l).map un), ?_, fun n hn hnl => ?_⟩
  · constructor
    · exact h.root
    · exact h.made
    · simpa [Abs.reset] using h.size
    · intro k f hk
      simp only [setMarked]
      split
      · rename_i heq; subst heq
        have hok := h.list k f hk
        refine ⟨by simpa using hok.length, fun i w t m hw hz => ?_⟩
        rw [List.getElem?_map] at hz
        obtain ⟨⟨s, m'⟩, hz', heq⟩ := Option.map_eq_some_iff.mp hz
        cases heq
        exact hok.states i w s m' hw hz'
      · exact h.list k f hk
    · intro k a hk d
      simp only [Abs.reset, List.getElem?_set] at hk
      simp only [setMarked]
      split at hk
      · rename_i heq; subst heq
        simp only [Option.some.injEq] at hk
        subst hk
        rw [_root_.if_pos rfl]
        intro t
        cases d with
        | false =>
          have := h.bags l _ ha true t
          rw [← hg] at this
          simp only [AList.bag, bagMark] at this ⊢
          rw [this]
          congr 1
          rw [List.count_eq_countP, List.count_eq_countP, List.countP_map]
          refine List.countP_congr fun z hz => ?_
          obtain ⟨s, m⟩ := z
          cases m with
          | rest => exact absurd hz (hnorest s)
          | done => simp [un]
          | focus j => simp [un]
        | true =>
          simp only [AList.bag, bagMark, List.count_nil]
          rw [List.count_eq_zero.mpr]
          · rfl
          · intro hm
            obtain ⟨⟨s, m⟩, _, heq⟩ := List.mem_map.mp hm
            cases m <;> simp [un] at heq
      · rename_i hne
        rw [_root_.if_neg (Ne.symm hne)]
        exact h.bags k a hk d
    · intro j x hx
      obtain ⟨d, hd⟩ := hfoci j x hx
      obtain ⟨h1, i, h2, h3⟩ := h.focus j _ hd
      refine ⟨h1, i, h2, ?_⟩
      simp only [setMarked]
      split
      · rename_i heq
        have h3 : (Z x.list)[i]? = some (x.states, .focus j) := h3
        rw [heq] at h3
        exact (hget i _ j).mpr h3
      · exact h3
    · intro k i t j hk hz
      have hz' : (Z k)[i]? = some (t, .focus j) := by
        simp only [setMarked] at hz
        split at hz
        · rename_i heq; subst heq; exact (hget i t j).mp hz
        · exact hz
      obtain ⟨⟨d, h1⟩, h2⟩ := h.only k i t j hk hz'
      refine ⟨?_, h2⟩
      simp only [Abs.reset, List.getElem?_map, h1, Option.map_some, Option.some.injEq]
      by_cases hkl : k = l
      · exact ⟨false, by simp [hkl]⟩
      · exact ⟨d, by simp [hkl]⟩
    · exact h.slots
    · exact h.short
    · exact h.types
  · simp only [Abs.flags, setMarked, hnl, _root_.if_false]
    refine List.map_congr_left fun z hz => ?_
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hz
    obtain ⟨t, m⟩ := z
    cases m with
    | rest => rfl
    | done => rfl
    | focus j =>
      obtain ⟨⟨d, h1⟩, _⟩ := h.only n i t j hn hi
      simp [Abs.doneOf, Abs.reset, h1, hnl]

/-- What a real run ends with, one of the abstract ends stands for: it goes
on in a state, or it returned a value. -/
def EndsAs (S : Shape) (ps : List AVal) (params : List Value) (σ : Abs) (Z : Nat → Marked)
    (outs : Ends) : Flow → Prop
  | .next lets' => ∃ σ', (σ', none) ∈ outs ∧ Stands S ps params σ Z σ' lets'
  | .returned v => ∃ σ' a, (σ', some a) ∈ outs ∧
      ∃ R' Z' lets', Rel S σ' R' Z' lets' ∧ Has S R' ∧ a.Holds R' v

theorem EndsAs.mono {outs outs' : Ends} {flow : Flow} (hsub : ∀ o ∈ outs, o ∈ outs')
    (h : EndsAs S ps params σ Z outs flow) : EndsAs S ps params σ Z outs' flow := by
  cases flow with
  | next => obtain ⟨σ', hm, h⟩ := h; exact ⟨σ', hsub _ hm, h⟩
  | returned => obtain ⟨σ', a, hm, h⟩ := h; exact ⟨σ', a, hsub _ hm, h⟩

/-- What follows a line that ended in `σ'`. -/
theorem EndsAs.after {σ' : Abs} {Z' : Nat → Marked} {outs : Ends} {flow : Flow}
    (hk : Keeps S σ Z σ' Z') (h : EndsAs S ps params σ' Z' outs flow) :
    EndsAs S ps params σ Z outs flow := by
  cases flow with
  | next =>
    obtain ⟨σ'', hm, R'', Z'', h1, h2, h3, h4⟩ := h
    exact ⟨σ'', hm, R'', Z'', h1, h2, h3, hk.trans h4⟩
  | returned => exact h

/-- How far a loop is: `m` rounds are left, the next one is round `i`. -/
def Walk.At (S : Shape) (σ : Abs) (Z : Nat → Marked) (m i : Nat) : Walk → Prop
  | .free => True
  | .any l => l ∈ σ.looped ∧ l < S.lists.length ∧ i + m = (σ.flags Z l).length
  | .once l => l ∈ σ.looped ∧ l < S.lists.length ∧
      σ.flags Z l = List.replicate i true ++ List.replicate m false

theorem Walk.At.keeps {σ' : Abs} {Z' : Nat → Marked} {m i : Nat} {w : Walk}
    (h : w.At S σ Z m i) (hk : Keeps S σ Z σ' Z') : w.At S σ' Z' m i := by
  cases w with
  | free => trivial
  | any l => exact ⟨hk.looped ▸ h.1, h.2.1, by rw [hk.flags l h.1 h.2.1]; exact h.2.2⟩
  | once l => exact ⟨hk.looped ▸ h.1, h.2.1, by rw [hk.flags l h.1 h.2.1]; exact h.2.2⟩

/-- The lists `L` the loops around walk are as they were; `L'` are those and
the loop's own. -/
def Around (S : Shape) (L L' : List Nat) (σ₀ : Abs) (Z₀ : Nat → Marked) (σ : Abs) (Z : Nat → Marked) :
    Prop :=
  ((∀ l ∈ L, l ∈ σ.looped) ∧ σ.looped = L') ∧ ∀ l ∈ L, l < S.lists.length → σ.flags Z l = σ₀.flags Z₀ l

theorem Around.keeps {L L' : List Nat} {σ₀ σ' : Abs} {Z₀ Z' : Nat → Marked}
    (h : Around S L L' σ₀ Z₀ σ Z) (hk : Keeps S σ Z σ' Z') : Around S L L' σ₀ Z₀ σ' Z' :=
  ⟨⟨fun l hl => hk.looped ▸ h.1.1 l hl, hk.looped.trans h.1.2⟩,
    fun l hl hs => (hk.flags l (h.1.1 l hl) hs).trans (h.2 l hl hs)⟩

theorem replicate_step : ∀ (i m : Nat),
    (List.replicate i true ++ List.replicate (m + 1) false).set i true =
      List.replicate (i + 1) true ++ List.replicate m false
  | 0, m => by simp [List.replicate_succ]
  | i + 1, m => by
    have := replicate_step i m
    rw [List.replicate_succ, List.cons_append, List.set_cons_succ, this]
    rfl

include call in
/-- **A round begins as one of `starts`.** -/
theorem Walk.starts_sound (h : Rel S σ R Z lets) (hhas : Has S R)
    (hfix : ps.all AVal.Fixed = true) (hp : HoldAll R ps params) {w : Walk} {k m i : Nat}
    (hat : w.At S σ Z (m + 1) i) {L L' : List Nat} {σ₀ : Abs} {Z₀ : Nat → Marked}
    (hL : ∀ l, w = .once l → l ∉ L) (hs : Around S L L' σ₀ Z₀ σ Z) (x : Int)
    (hx : w ≠ .free → x = i) :
    ∃ σ' ∈ w.starts k σ, ∃ R' Z', Rel S σ' R' Z' (Run.setSlot lets k (.int x)) ∧ Has S R' ∧
      HoldAll R' ps params ∧ w.At S σ' Z' m (i + 1) ∧ Around S L L' σ₀ Z₀ σ' Z' := by
  cases w with
  | free =>
    exact ⟨_, List.mem_singleton_self _, R, Z,
      h.set (by show R.made _ _; rw [h.made]; exact (Reads.int (call := call) x).1), hhas, hp, trivial,
      hs.keeps (.of_foci rfl rfl)⟩
  | any l =>
    rw [hx (by simp)]
    obtain ⟨hl, hlS, hlen⟩ := hat
    have hf := List.getElem?_eq_getElem hlS
    obtain ⟨σ', hm, R', Z', h1, h2, h3, h4⟩ := h.picks hhas hfix hp (k := k) (i := i) hf
      (by rw [← flags_length h hf, ← hlen]; omega)
    exact ⟨σ', hm, R', Z', h1, h2, h3, ⟨h4.looped ▸ hl, hlS, by rw [h4.flags l hl hlS]; omega⟩,
      hs.keeps h4⟩
  | once l =>
    rw [hx (by simp)]
    obtain ⟨hl, hlS, hflags⟩ := hat
    obtain ⟨σ', hm, R', Z', h1, h2, h3, h4, h5⟩ := h.nexts hhas hfix hp (k := k) (i := i) hlS
      (by rw [hflags, List.getElem?_append_right (by simp)]; simp)
    refine ⟨σ', hm, R', Z', h1, h2, h3, ⟨h4 ▸ hl, hlS, ?_⟩,
      ⟨fun l' hl' => h4 ▸ hs.1.1 l' hl', h4.trans hs.1.2⟩,
      fun l' hl' hs' => ?_⟩
    · rw [h5 l hlS, _root_.if_pos rfl, hflags]
      exact replicate_step i m
    · have : l' ≠ l := fun h => hL l rfl (h ▸ hl')
      rw [h5 l' hs', _root_.if_neg this]
      exact hs.2 l' hl' hs'

/-- **The rounds of a loop stay in a set no round leaves**: the state after
the last one is in it, or a round returned as one of its ends. -/
theorem iterate_sound {w : Walk} {k : Nat} {body : Block} {fuel : Nat} {L L' : List Nat}
    {σ₀ : Abs} {Z₀ : Nat → Marked} {W : List (Abs × Ends)}
    (hfix : ps.all AVal.Fixed = true) (hL : ∀ l, w = .once l → l ∉ L)
    (hbody : ∀ {σ : Abs} {R : Real} {Z : Nat → Marked} {lets : List Value} {outs : Ends}
      {flow : Flow}, Rel S σ R Z lets → Has S R → HoldAll R ps params →
      evalBlock call params lets body = .ok flow → aBlock fuel S ps body σ = some outs →
      EndsAs S ps params σ Z outs flow)
    (hW : ∀ p ∈ W, (collect (fun σ => aBlock fuel S ps body (σ.typeSlot k (some .int)))
        (w.starts k p.1)).map
        (·.map fun o => if o.2.isNone then (o.1.tidy k, none) else o) = some p.2 ∧
      ∀ σ, (σ, none) ∈ p.2 → ∃ q ∈ W, q.1 = σ) :
    ∀ (m i : Nat) (x : Int) (p : Abs × Ends) (R : Real) (Z : Nat → Marked) (lets : List Value)
      (flow : Flow), p ∈ W → Rel S p.1 R Z lets → Has S R → HoldAll R ps params →
      w.At S p.1 Z m i → Around S L L' σ₀ Z₀ p.1 Z → (w ≠ .free → x = i) →
      iterate (fun lets i => evalBlock call params (Run.setSlot lets k (.int i)) body) m x lets
        = .ok flow →
      match flow with
      | .next lets' => ∃ q ∈ W, ∃ R' Z', Rel S q.1 R' Z' lets' ∧ Has S R' ∧
          HoldAll R' ps params ∧ w.At S q.1 Z' 0 (i + m) ∧ Around S L L' σ₀ Z₀ q.1 Z'
      | .returned v => ∃ q ∈ W, ∃ σ' a, (σ', some a) ∈ q.2 ∧
          ∃ R' Z' lets', Rel S σ' R' Z' lets' ∧ Has S R' ∧ a.Holds R' v
  | 0, i, x, p, R, Z, lets, flow, hpW, h, hhas, hp, hat, hs, hx, hit => by
    simp only [iterate] at hit
    cases hit
    exact ⟨p, hpW, R, Z, h, hhas, hp, hat, hs⟩
  | m + 1, i, x, p, R, Z, lets, flow, hpW, h, hhas, hp, hat, hs, hx, hit => by
    simp only [iterate] at hit
    obtain ⟨fl, hfl, hit⟩ := bind_ok hit
    obtain ⟨hround, hclosed⟩ := hW p hpW
    obtain ⟨outs, houts, hp2⟩ := Option.map_eq_some_iff.mp hround
    obtain ⟨σ1, hm1, R1, Z1, h1, hhas1, hp1, hat1, hs1⟩ :=
      Walk.starts_sound (call := call) h hhas hfix hp (k := k) hat hL hs x hx
    obtain ⟨ys, hys, hin⟩ := collect_mem houts σ1 hm1
    have hend := (hbody (h1.typeSlot (t := some .int) fun u hu => by
      cases hu; exact (Reads.int (call := call) x).2) hhas1 hp1 hfl hys).after
      (.of_foci rfl rfl : Keeps S σ1 Z1 (σ1.typeSlot k (some .int)) Z1)
    cases fl with
    | returned v =>
      cases hit
      obtain ⟨σ', a, hm, hrest⟩ := hend
      refine ⟨p, hpW, σ', a, ?_, hrest⟩
      rw [← hp2]
      exact List.mem_map.mpr ⟨_, hin _ hm, by simp⟩
    | next lets2 =>
      obtain ⟨σ2, hm, R2, Z2, h2, hhas2, hp2', hk2⟩ := hend
      obtain ⟨Z3, h3, hk3⟩ := h2.tidy k
      have hmem : (σ2.tidy k, none) ∈ p.2 := by
        rw [← hp2]
        exact List.mem_map.mpr ⟨_, hin _ hm, by simp⟩
      obtain ⟨q, hq, hqσ⟩ := hclosed _ hmem
      have hk := hk2.trans hk3
      have := iterate_sound hfix hL hbody hW m (i + 1) (x + 1) q R2 Z3 lets2 flow hq
        (by rw [hqσ]; exact h3) hhas2 hp2' (by rw [hqσ]; exact hat1.keeps hk)
        (by rw [hqσ]; exact hs1.keeps hk) (fun hw => by rw [hx hw]; simp) hit
      rw [show i + (m + 1) = i + 1 + m by omega]
      exact this

/-- Where a loop over a list ends: `y` is its last position. -/
theorem count_last {r : Expr} {f : Nat} {y : Int} (h : Rel S σ R Z lets)
    (hp : HoldAll R ps params) (hr : aEval (σ.known S) ps σ.slots r = .root)
    (he : eval call params lets (.arith .sub false (.count (.field r f)) (.int 1)) = .ok (.int y)) :
    (y - 0 + 1).toNat = (R.field f).items.length := by
  rw [eval] at he
  obtain ⟨c, hc, he⟩ := bind_ok he
  obtain ⟨o, ho, he⟩ := bind_ok he
  simp only [eval] at ho; cases ho
  rw [eval] at hc
  obtain ⟨l, hl, hc⟩ := bind_ok hc
  have := h.readField hp hr hl
  subst this
  split at hc
  case h_2 => cases hc
  rename_i vs hvs
  cases hc
  dsimp only at he
  obtain ⟨z, hz, he⟩ := bind_ok he
  cases he
  unfold intArith checked at hz
  split at hz
  case isFalse => cases hz
  cases hz
  rw [hvs]
  simp only [ArithOp.apply, Value.items]
  omega

theorem flags_unwalked (h : Rel S σ R Z lets) {l : Nat} (hl : l < S.lists.length)
    (hu : σ.unwalked l = true) : σ.flags Z l = List.replicate (σ.flags Z l).length false := by
  refine List.eq_replicate_iff.mpr ⟨rfl, fun b hb => ?_⟩
  obtain ⟨⟨t, m⟩, hz, rfl⟩ := List.mem_map.mp hb
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hz
  simp only [Abs.unwalked, Bool.and_eq_true, List.isEmpty_iff] at hu
  obtain ⟨hdone, hfoci⟩ := hu
  have hlen : l < σ.lists.length := by rw [h.size]; exact hl
  have ha := List.getElem?_eq_getElem hlen
  cases m with
  | rest => rfl
  | done =>
    have := ((h.bags l _ ha true).mem t).mpr hz
    rw [List.getD_eq_getElem?_getD, ha] at hdone
    have hdone : σ.lists[l].done = [] := hdone
    rw [show AList.bag _ true = _ from hdone] at this
    cases this
  | focus j =>
    obtain ⟨⟨d, h1⟩, _⟩ := h.only l i t j hl hi
    have := List.all_eq_true.mp hfoci _ (List.mem_of_getElem? h1)
    simpa [Abs.doneOf, h1] using this

/-- **Where a loop begins**: no round has run. -/
theorem walk_begins (h : Rel S σ R Z lets) (hp : HoldAll R ps params) {a b : Expr} {x y : Int}
    (ha : eval call params lets a = .ok (.int x)) (hb : eval call params lets b = .ok (.int y)) :
    Rel S ((walkOf S σ ps a b).enter σ) R Z lets ∧
      (∀ l, walkOf S σ ps a b = .once l → l ∉ σ.looped) ∧
      (walkOf S σ ps a b).At S ((walkOf S σ ps a b).enter σ) Z (y - x + 1).toNat 0 ∧
      Around S σ.looped ((walkOf S σ ps a b).enter σ).looped σ Z
        ((walkOf S σ ps a b).enter σ) Z ∧
      (walkOf S σ ps a b ≠ .free → x = (0 : Nat)) := by
  have around : Around S σ.looped σ.looped σ Z σ Z := ⟨⟨fun _ h => h, rfl⟩, fun _ _ _ => rfl⟩
  have free : ∀ w, w = Walk.free → Rel S (w.enter σ) R Z lets ∧
      (∀ l, w = .once l → l ∉ σ.looped) ∧ w.At S (w.enter σ) Z (y - x + 1).toNat 0 ∧
      Around S σ.looped (w.enter σ).looped σ Z (w.enter σ) Z ∧ (w ≠ .free → x = (0 : Nat)) := by
    rintro w rfl
    exact ⟨h, fun _ h => (by cases h), trivial, around, fun h => absurd rfl h⟩
  unfold walkOf
  split
  case h_2 => exact free _ rfl
  rename_i r f
  simp only [eval] at ha
  cases ha
  split
  case isFalse => exact free _ rfl
  rename_i hr
  have hlast := count_last h hp hr hb
  split
  case h_2 => exact free _ rfl
  rename_i l hl
  have hf := idxOf?_get hl
  have hlS : l < S.lists.length := (List.getElem?_eq_some_iff.mp hf).1
  split
  · rename_i hin
    exact ⟨h, fun _ h => (by cases h), ⟨hin, hlS, by rw [hlast, Nat.zero_add]; exact (flags_length h hf).symm⟩,
      around, fun _ => rfl⟩
  · rename_i hnot
    split
    case isFalse => exact free _ rfl
    rename_i hu
    refine ⟨{ h with }, fun l' h' => (by cases h'; exact hnot),
      ⟨List.mem_cons_self, hlS, ?_⟩, ⟨⟨fun _ h => List.mem_cons_of_mem _ h, rfl⟩, fun _ _ _ => ?_⟩,
      fun _ => rfl⟩
    · have := flags_unwalked h hlS hu
      rw [flags_length h hf, ← hlast] at this
      rw [List.replicate_zero, List.nil_append, ← this]
      exact List.map_congr_left fun z _ => by cases z.2 <;> rfl
    · exact List.map_congr_left fun z _ => by cases z.2 <;> rfl

/-- **Where a loop ends**: it is done with every entity. -/
theorem walk_leaves {σ₀ : Abs} {Z₀ : Nat → Marked} (h : Rel S σ R Z lets) {w : Walk} {n : Nat}
    (hat : w.At S σ Z 0 n) (hs : Around S σ₀.looped (w.enter σ₀).looped σ₀ Z₀ σ Z)
    (hL : ∀ l, w = .once l → l ∉ σ₀.looped) :
    ∃ σ', w.leave σ₀.looped σ = some σ' ∧ ∃ Z', Rel S σ' R Z' lets ∧ Keeps S σ₀ Z₀ σ' Z' := by
  cases w with
  | free => exact ⟨σ, rfl, Z, h, hs.1.2, hs.2⟩
  | any l => exact ⟨σ, rfl, Z, h, hs.1.2, hs.2⟩
  | once l =>
    obtain ⟨_, hlS, hflags⟩ := hat
    have ha := List.getElem?_eq_getElem (show l < σ.lists.length by rw [h.size]; exact hlS)
    have hall : ∀ (i : Nat) (z : List Nat × Mark), (Z l)[i]? = some z → σ.doneOf z.2 = true := by
      intro i z hz
      have : (σ.flags Z l)[i]? = some (σ.doneOf z.2) := by rw [flags_get, hz]; rfl
      rw [hflags] at this
      have := List.mem_of_getElem? this
      simp at this; exact this.2
    have hrest : (σ.lists.getD l {}).rest = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun t ht => ?_
      rw [List.getD_eq_getElem?_getD, ha] at ht
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (((h.bags l _ ha false).mem t).mp ht)
      cases hall i _ hi
    obtain ⟨Z', h', hk⟩ := h.reset hlS hrest σ₀.looped
    refine ⟨σ.reset l σ₀.looped, ?_, Z', h', rfl, fun l' hl' hs' => ?_⟩
    · simp only [Walk.leave]
      rw [_root_.if_pos]
      simp only [Bool.and_eq_true, List.isEmpty_iff]
      refine ⟨hrest, List.all_eq_true.mpr fun x hx => ?_⟩
      cases x with
      | none => rfl
      | some x =>
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
        by_cases hxl : x.list = l
        · obtain ⟨_, i, _, hz⟩ := h.focus j x hj
          rw [hxl] at hz
          have := hall i _ hz
          simp only [Abs.doneOf, hj] at this
          simp [this]
        · simp [hxl]
    · rw [hk l' hs' fun heq => hL l rfl (heq ▸ hl')]
      exact hs.2 l' hl' hs'

/-- **Bodies are followed**: however a real run of a body ends, one of the
ways `aBlock` gives stands for it. -/
theorem aBlock_sound (fuel : Nat) (hfix : ps.all AVal.Fixed = true) (hg : S.params params)
    (b : Block) :
    ∀ {σ : Abs} {R : Real} {Z : Nat → Marked} {lets : List Value} {outs : Ends} {flow : Flow},
      Rel S σ R Z lets → Has S R → HoldAll R ps params →
      evalBlock call params lets b = .ok flow → aBlock fuel S ps b σ = some outs →
      EndsAs S ps params σ Z outs flow := by
  induction b with
  | done =>
    intro σ R Z lets outs flow h hhas hp he ha
    simp only [evalBlock] at he; cases he
    simp only [aBlock] at ha; cases ha
    exact ⟨σ, by simp, R, Z, h, hhas, hp, .refl⟩
  | ret e =>
    intro σ R Z lets outs flow h hhas hp he ha
    simp only [evalBlock] at he
    obtain ⟨v, hv, he⟩ := bind_ok he
    cases he
    simp only [aBlock] at ha; cases ha
    exact ⟨σ, _, List.mem_singleton_self _, R, Z, lets, h, hhas,
      aEval_sound h.known Reads.ok e ps σ.slots hp h.slots hv⟩
  | letS k e rest ih =>
    intro σ R Z lets outs flow h hhas hp he ha
    simp only [evalBlock] at he
    obtain ⟨v, hv, he⟩ := bind_ok he
    simp only [aBlock] at ha
    split at ha
    case h_2 => cases ha
    rename_i σs hσs
    obtain ⟨σ', hm, R', Z', h', hhas', hp', hk⟩ := aLet_sound h hhas hp hg hfix hv hσs
    obtain ⟨ys, hys, hin⟩ := collect_mem ha σ' hm
    have hk' : Keeps S σ Z (σ'.typeSlot k ((σ.known S (S.lets k)).infer e)) Z' := hk.trans (.of_foci rfl rfl)
    exact ((ih (h'.typeSlot fun u hu => Reads.typed hg h.types hu hv) hhas' hp' he hys).after
      hk').mono hin
  | check f fields rules rest ih =>
    intro σ R Z lets outs flow h hhas hp he ha
    obtain ⟨htrue, he⟩ := check_ok he
    simp only [aBlock] at ha
    split at ha
    · rename_i hfalse
      obtain ⟨c, hc, hcf⟩ := List.any_eq_true.mp hfalse
      have := aEval_sound h.known Reads.ok c.1 ps σ.slots hp h.slots (htrue c hc)
      rw [show aEval (σ.known S) ps σ.slots c.1 = .bool false by simpa using hcf] at this
      cases this
    · exact ih h hhas hp he ha
  | ifS c thn els rest iht ihe ihr =>
    intro σ R Z lets outs flow h hhas hp he ha
    simp only [evalBlock] at he
    obtain ⟨v, hv, he⟩ := bind_ok he
    have hvc := aEval_sound h.known Reads.ok c ps σ.slots hp h.slots hv
    simp only [aBlock] at ha
    split at ha
    case h_2 => cases ha
    rename_i xs ys hxs hys
    -- What follows the branch that ran.
    have after : ∀ {fl : Flow} {zs : Ends}, (∀ z ∈ zs, z ∈ xs ++ ys) →
        EndsAs S ps params σ Z zs fl →
        (match fl with
          | .returned v => (.ok (.returned v) : Except Failure Flow)
          | .next lets => evalBlock call params lets rest) = .ok flow →
        EndsAs S ps params σ Z outs flow := by
      intro fl zs hsub hend hfl
      cases fl with
      | returned w =>
        cases hfl
        obtain ⟨σ', a, hm, hr⟩ := hend
        obtain ⟨os, hos, hin⟩ := collect_mem ha _ (hsub _ hm)
        cases hos
        exact ⟨σ', a, hin _ (List.mem_singleton_self _), hr⟩
      | next lets' =>
        obtain ⟨σ', hm, R', Z', h', hhas', hp', hk⟩ := hend
        obtain ⟨os, hos, hin⟩ := collect_mem ha _ (hsub _ hm)
        exact ((ihr h' hhas' hp' hfl hos).after hk).mono hin
    split at he
    · obtain ⟨fl, hfl, he⟩ := bind_ok he
      rw [_root_.if_neg (fun hc => by rw [hc] at hvc; cases hvc)] at hxs
      exact after (fun z hz => List.mem_append_left _ hz) (iht h hhas hp hfl hxs)
        (by cases fl <;> exact he)
    · obtain ⟨fl, hfl, he⟩ := bind_ok he
      rw [_root_.if_neg (fun hc => by rw [hc] at hvc; cases hvc)] at hys
      exact after (fun z hz => List.mem_append_right _ hz) (ihe h hhas hp hfl hys)
        (by cases fl <;> exact he)
    · cases he
  | loop k a b body rest ihb ihr =>
    intro σ R Z lets outs flow h hhas hp he ha
    simp only [evalBlock] at he
    obtain ⟨va, hva, he⟩ := bind_ok he
    obtain ⟨vb, hvb, he⟩ := bind_ok he
    obtain ⟨x, rfl⟩ : ∃ x, va = .int x := by
      cases va <;> first | exact ⟨_, rfl⟩ | cases he
    obtain ⟨y, rfl⟩ : ∃ y, vb = .int y := by
      cases vb <;> first | exact ⟨_, rfl⟩ | cases he
    dsimp only at he
    obtain ⟨fl, hfl, he⟩ := bind_ok he
    simp only [aBlock] at ha
    split at ha
    case h_2 => cases ha
    rename_i W hWc
    split at ha
    case h_2 => cases ha
    rename_i ends hends
    cases ha
    obtain ⟨_, hstart, hW⟩ := close_closed hWc (by simp)
    obtain ⟨p, hpW, hpσ⟩ := hstart _ (List.mem_singleton_self _)
    obtain ⟨hrel, hL, hat, haround, hx⟩ := walk_begins h hp hva hvb
    have := iterate_sound hfix hL (fun h1 h2 h3 h4 h5 => ihb h1 h2 h3 h4 h5) hW _ 0 x p R Z lets fl
      hpW (by rw [hpσ]; exact hrel) hhas hp (by rw [hpσ]; exact hat) (by rw [hpσ]; exact haround)
      hx hfl
    cases fl with
    | returned v =>
      cases he
      obtain ⟨q, hq, σ', a', hm, hr⟩ := this
      exact ⟨σ', a', List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨q, hq, List.mem_filter.mpr ⟨hm, rfl⟩⟩), hr⟩
    | next lets' =>
      obtain ⟨q, hq, R', Z', h', hhas', hp', hat', hs'⟩ := this
      have hleave := walk_leaves h' hat' hs' hL
      obtain ⟨σ', hσ', Z'', h'', hk⟩ := hleave
      obtain ⟨os, hos, hin⟩ := collect_mem hends σ' (List.mem_filterMap.mpr ⟨q, hq, hσ'⟩)
      exact ((ihr h'' hhas' hp' he hos).after hk).mono fun o ho =>
        List.mem_append_right _ (hin o ho)
  | write | ask | deferWrite | stop | repeatS | command | agg | fail | tryS =>
    intro σ R Z lets outs flow h hhas hp he ha
    simp [aBlock] at ha

end
end Entia.States
