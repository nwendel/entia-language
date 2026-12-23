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
    (h : HoldAll R ps params) (hf : ps.all AVal.Fixed = true) : HoldAll R' ps params := by
  intro k v hv
  have := h k v hv
  rw [List.getD_eq_getElem?_getD] at this ⊢
  cases hk : ps[k]? with
  | none => trivial
  | some a =>
    have hfa := List.all_eq_true.mp hf a (List.mem_of_getElem? hk)
    rw [hk] at this
    cases a <;> first | exact this | cases hfa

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
structure Has (S : List Nat) (R : Real) : Prop where
  nodup : S.Nodup
  field : ∀ f ∈ S, f < R.root.toEnt.fields.length

def Abs.setSlot (σ : Abs) (k : Nat) (a : AVal) : Abs := { σ with slots := setAVal σ.slots k a }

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
def aWith (S : List Nat) (σ : Abs) (ps : List AVal) (fs : List (Nat × Expr)) : Option Abs :=
  let K := σ.known S
  if fs.all fun x => (S.idxOf? x.1).isNone then some (σ.touch σ.states)
  else match fs with
  | [(f, .listUpdate (.field r f') p item)] =>
    if f = f' ∧ aEval K ps σ.slots r = .root then
      match S.idxOf? f, aEval K ps σ.slots p with
      | some l, .pos j =>
        match σ.foci[j]? with
        | some (some x) =>
          if x.list = l then
            (K.of (aEval K (.ent x.states :: ps) σ.slots item)).map (σ.update j x)
          else none
        | _ => none
      | _, _ => none
    else none
  | [(f, .append (.field r f') item)] =>
    if f = f' ∧ aEval K ps σ.slots r = .root then
      match S.idxOf? f, K.of (aEval K ps σ.slots item) with
      | some l, some t => some (σ.append l t)
      | _, _ => none
    else none
  | [(f, .listRemoveAt (.field r f') p)] =>
    if f = f' ∧ aEval K ps σ.slots r = .root then
      match S.idxOf? f, aEval K ps σ.slots p with
      | some l, .pos j =>
        match (σ.alone l j).foci[j]? with
        | some (some x) => if x.list = l then some ((σ.alone l j).drop j) else none
        | _ => none
      | _, _ => none
    else none
  | _ => none

/-- `let slot k = e` on an abstract state: every state it may give, or
`none` where the checker does not follow what `e` does to the root. -/
def aLet (S : List Nat) (σ : Abs) (ps : List AVal) (k : Nat) (e : Expr) : Option (List Abs) :=
  let K := σ.known S
  let plain := some [σ.setSlot k (aEval K ps σ.slots e)]
  match e with
  | .listFind (.field r f) _ _ =>
    if aEval K ps σ.slots r = .root then
      match S.idxOf? f with
      | some l => some (σ.setSlot k (.int (-1)) :: σ.picks l k)
      | none => plain
    else plain
  | .itemAt (.field r f) p =>
    if aEval K ps σ.slots r = .root then
      match S.idxOf? f, aEval K ps σ.slots p with
      | some l, .pos j =>
        match σ.foci[j]? with
        | some (some x) => if x.list = l then some [σ.setSlot k (.ent x.states)] else plain
        | _ => plain
      | _, _ => plain
    else plain
  | .entityMove r d t _ =>
    if aEval K ps σ.slots r = .root then
      some [(σ.touch (σ.states.set d t)).setSlot k .root]
    else plain
  | .entityWith r fs =>
    if aEval K ps σ.slots r = .root then
      (aWith S σ ps fs).map fun σ' => [σ'.setSlot k .root]
    else plain
  | _ => plain

/-! ## Proof -/

/-- What a line of a body leaves is stood for. -/
def Stands (S : List Nat) (ps : List AVal) (params : List Value) (σ : Abs) (lets : List Value) :
    Prop :=
  ∃ R Z, Rel S σ R Z lets ∧ Has S R ∧ HoldAll R ps params

section
variable {call : Nat → List Value → Except Failure Value} {S : List Nat} {σ : Abs} {R : Real}
  {Z : Nat → Marked} {ps : List AVal} {params lets : List Value}

/-- A field of the root is read as it is. -/
theorem Rel.readField (h : Rel S σ R Z lets) (hp : HoldAll R ps params) {r : Expr} {f : Nat}
    {x : Value} (hr : aEval (σ.known S) ps σ.slots r = .root)
    (hx : eval call params lets (.field r f) = .ok x) : x = R.field f := by
  simp only [eval] at hx
  obtain ⟨y, hy, hx⟩ := bind_ok hx
  have := aEval_sound h.known r ps σ.slots hp h.slots hy
  rw [hr] at this
  obtain ⟨n, fs, ds, hroot, _⟩ := h.root
  rw [show y = R.root from this, hroot] at hx
  simp only [Real.field, hroot]
  simp only [Except.ok.injEq, pure, Except.pure] at hx
  exact hx.symm

/-- The value of one line of a body, not the root's. -/
theorem Rel.plain (h : Rel S σ R Z lets) (hhas : Has S R) (hp : HoldAll R ps params) {k : Nat}
    {e : Expr} {v : Value} (he : eval call params lets e = .ok v) :
    Stands S ps params (σ.setSlot k (aEval (σ.known S) ps σ.slots e)) (setSlot lets k v) :=
  ⟨R, Z, h.set (aEval_sound h.known e ps σ.slots hp h.slots he), hhas, hp⟩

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
  have := aEval_sound h.known r ps σ.slots hp h.slots hx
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
    (∃ Z', Rel S (σ.aloneTo l j n) R Z' lets) ∧ (σ.aloneTo l j n).states = σ.states ∧
      (σ.aloneTo l j n).foci.length = σ.foci.length ∧
      ∀ (i : Nat) (x : Focus), i < n → (σ.aloneTo l j n).foci[i]? = some (some x) →
        x.list = l → i = j
  | 0 => ⟨⟨Z, h⟩, rfl, rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨⟨Z', h'⟩, hs, hlen, honly⟩ := Rel.aloneTo h l j n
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
        refine ⟨⟨_, h'.leave hx hat x.done⟩, hs, ?_, fun i y hi hy hyl => ?_⟩
        · simp only [Abs.leave, setFocus, hnl, _root_.if_true, List.length_set]; exact hlen
        · simp only [Abs.leave] at hy
          rw [setFocus_get (Nat.le_of_lt hnl)] at hy
          split at hy
          · cases hy
          · exact honly i y (by omega) hy hyl
      · rename_i hc
        refine ⟨⟨Z', h'⟩, hs, hlen, keep fun y hy hyl => ?_⟩
        rw [hx] at hy; cases hy
        exact Classical.byContradiction fun hne => hc ⟨hyl, hne⟩
    · rename_i hno
      exact ⟨⟨Z', h'⟩, hs, hlen, keep fun y hy _ => absurd hy (hno y)⟩

/-- **A change of the root is followed**: what `aWith` gives stands for the
root with the fields set. -/
theorem Rel.aWith (h : Rel S σ R Z lets) (hhas : Has S R) (hp : HoldAll R ps params) {r : Expr}
    {fs : List (Nat × Expr)} {v : Value} {σ' : Abs}
    (hr : aEval (σ.known S) ps σ.slots r = .root)
    (he : eval call params lets (.entityWith r fs) = .ok v) (ha : aWith S σ ps fs = some σ') :
    ∃ Z', Rel S σ' { R with root := v } Z' lets ∧ Has S { R with root := v } := by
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
  have hset : ∀ {f l : Nat} {w : Value}, S[l]? = some f → cs = [(f, w)] →
      ({ R with root := v } : Real).field f = w ∧
        ∀ (k f' : Nat), S[k]? = some f' → k ≠ l →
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
    refine ⟨Z, h.touch hv fun k f hk => ?_, hhas'⟩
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
      have hq' := aEval_sound h.known p ps σ.slots hp h.slots hq
      rw [hj] at hq'
      rw [show q = .int (R.at_ j) from hq', hat] at hw
      dsimp only at hw
      obtain ⟨u, hu, hw⟩ := bind_ok hw
      cases hw
      -- The entity there is in the states of the focus.
      have hok := h.list _ _ hf
      have hi : i < (R.field f).items.length := by
        rw [hok.length]; exact (List.getElem?_eq_some_iff.mp hz).1
      have hin := hok.states i _ _ _ (List.getElem?_eq_getElem hi) hz
      have hthere : InStates x.states (((R.field f).items.getD (Int.toNat i) .none).toEnt.toValue) := by
        obtain ⟨n', fs', ds', he', hd'⟩ := hin
        simp only [Int.toNat_natCast, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          Option.getD_some, he']
        exact ⟨_, fs', ds', rfl, hd'⟩
      have hu' := aEval_sound h.known item (.ent x.states :: ps) σ.slots
        (HoldAll.cons hthere hp) h.slots hu
      exact ⟨_, h.update hx hat hf hv (Known.of_holds h.known hu' ht)
        (by rw [hnew]; simp [Value.items]) hsame, hhas'⟩
    · -- An entity is appended.
      rename_i f r' f' item _
      split at ha
      case isFalse => cases ha
      rename_i hc
      obtain ⟨rfl, hr'⟩ := hc
      split at ha
      case h_2 => cases ha
      rename_i l t hl ht
      cases ha
      obtain ⟨w, hw, rfl⟩ := evalFields_one hcs
      have hf := idxOf?_get hl
      obtain ⟨hnew, hsame⟩ := hset hf rfl
      simp only [eval] at hw
      obtain ⟨y, hy, hw⟩ := bind_ok hw
      have hyf := h.readField hp hr' (by simpa only [eval] using hy)
      subst hyf
      obtain ⟨u, hu, hw⟩ := bind_ok hw
      cases hw
      have hu' := aEval_sound h.known item ps σ.slots hp h.slots hu
      exact ⟨_, h.append hf hv (Known.of_holds h.known hu' ht)
        (by rw [hnew]; simp [Value.items]) hsame, hhas'⟩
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
      rename_i hxl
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
      have hq' := aEval_sound h.known p ps σ.slots hp h.slots hq
      rw [hj] at hq'
      obtain ⟨⟨Z', h'⟩, hs, hlen, honly⟩ := h.aloneTo x.list j σ.foci.length
      obtain ⟨_, i, hat, hz⟩ := h'.focus j x hx
      rw [show q = .int (R.at_ j) from hq', hat] at hw
      cases hw
      refine ⟨_, h'.drop hx hat hf (fun j' x' hx' hxl => ?_) (by rw [hs]; exact hv)
        (by rw [hnew]; simp [Value.items]) hsame, hhas'⟩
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
    (hf : S[l]? = some f) (hi : i < (R.field f).items.length) :
    ∃ σ' ∈ σ.picks l k, Stands S ps params σ' (Run.setSlot lets k (.int i)) := by
  have hl : l < S.length := (List.getElem?_eq_some_iff.mp hf).1
  have hi' : i < (Z l).length := by rw [← (h.list l f hf).length]; exact hi
  obtain ⟨⟨t, m⟩, hz⟩ : ∃ z, (Z l)[i]? = some z := ⟨_, List.getElem?_eq_getElem hi'⟩
  have bag : ∀ d, m = bagMark d →
      ∃ σ' ∈ σ.picks l k, Stands S ps params σ' (Run.setSlot lets k (.int i)) := by
    rintro d rfl
    obtain ⟨b, hb, hrel⟩ := h.enter hl hz
    have ha := List.getElem?_eq_getElem (show l < σ.lists.length by rw [h.size]; exact hl)
    have hg : σ.lists.getD l {} = σ.lists[l]'(by rw [h.size]; exact hl) := by
      simp [List.getD_eq_getElem?_getD, ha]
    refine ⟨(σ.enter l d t b).setSlot k (.pos σ.fresh), ?_, _, _, hrel.set (by simp [AVal.Holds]),
      ⟨hhas.nodup, hhas.field⟩, hp.fixed hfix⟩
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
      R, Z, h.set (by simp [AVal.Holds, hat]), hhas, hp⟩
    · exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp hj).1
    · simp [hj]

/-- **One line is followed**: where the abstract state stands for the real
one before `let slot k = e`, one of those `aLet` gives does after it. -/
theorem aLet_sound (h : Stands S ps params σ lets) (hfix : ps.all AVal.Fixed = true) {k : Nat}
    {e : Expr} {v : Value} {out : List Abs} (he : eval call params lets e = .ok v)
    (ha : aLet S σ ps k e = some out) :
    ∃ σ' ∈ out, Stands S ps params σ' (Run.setSlot lets k v) := by
  obtain ⟨R, Z, h, hhas, hp⟩ := h
  have plain : ∀ {out : List Abs}, some [σ.setSlot k (aEval (σ.known S) ps σ.slots e)] = some out →
      ∃ σ' ∈ out, Stands S ps params σ' (Run.setSlot lets k v) := by
    intro out h'; cases h'
    exact ⟨_, List.mem_singleton_self _, h.plain hhas hp he⟩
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
    · exact ⟨_, List.mem_cons_self, R, Z, h.set (by simp [AVal.Holds]), hhas, hp⟩
  · rename_i r f p
    split at ha
    case isFalse => exact plain ha
    rename_i hr
    split at ha
    case h_2 => exact plain ha
    rename_i l j hl hj
    split at ha
    case h_2 => exact plain ha
    rename_i x hx
    split at ha
    case isFalse => exact plain ha
    rename_i hxl
    subst hxl
    cases ha
    refine ⟨_, List.mem_singleton_self _, R, Z, h.set ?_, hhas, hp⟩
    rw [eval] at he
    obtain ⟨y, hy, he⟩ := bind_ok he
    have := h.readField hp hr hy
    subst this
    obtain ⟨q, hq, he⟩ := bind_ok he
    have hq' := aEval_sound h.known p ps σ.slots hp h.slots hq
    rw [hj] at hq'
    obtain ⟨_, i, hat, hz⟩ := h.focus j x hx
    rw [show q = .int (R.at_ j) from hq', hat] at he
    have hok := h.list _ _ (idxOf?_get hl)
    split at he
    case h_2 => cases he
    rename_i vs n hvs hn
    cases hn
    split at he
    case isFalse => cases he
    split at he
    case h_2 => cases he
    rename_i w hw
    cases he
    exact hok.states i v _ _ (by rw [hvs]; simpa [Value.items] using hw) hz
  · rename_i r d t fields
    split at ha
    case isFalse => exact plain ha
    rename_i hr
    cases ha
    simp only [eval] at he
    obtain ⟨x, hx, he⟩ := bind_ok he
    obtain ⟨held, _, he⟩ := bind_ok he
    cases he
    have := aEval_sound h.known r ps σ.slots hp h.slots hx
    rw [hr] at this
    obtain ⟨n, fs, ds, hroot, hd⟩ := h.root
    rw [show x = R.root from this, hroot]
    refine ⟨_, List.mem_singleton_self _, _, _, (h.touch (states := σ.states.set d t)
      (v := (Value.entity n fs (ds.set d (t, held)))) ⟨n, fs, _, rfl, ?_⟩ fun k f hk => ?_).set ?_,
      ⟨hhas.nodup, fun f hf => ?_⟩, hp.fixed hfix⟩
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
    obtain ⟨σ', hσ, rfl⟩ := ha
    obtain ⟨Z', hrel, hhas'⟩ := h.aWith hhas hp hr he hσ
    exact ⟨_, List.mem_singleton_self _, _, Z', hrel.set rfl, hhas', hp.fixed hfix⟩
  · exact plain ha

end
end Entia.States
