import Entia.Core.VerifyEach

namespace Entia.Verify
open Entia.Core Entia.Run

/-! ## Let slots -/

theorem setSlot_getD (lets : List Value) (k j : Nat) (v : Value) :
    (setSlot lets k v).getD j .none = if j = k then v else lets.getD j .none := by
  unfold setSlot
  split
  · rename_i h
    by_cases hjk : j = k
    · subst hjk
      simp [List.getD_eq_getElem?_getD, h]
    · have : ¬ k = j := fun h => hjk h.symm
      simp [List.getD_eq_getElem?_getD, this, hjk]
  · rename_i h
    have hlen : lets.length ≤ k := Nat.le_of_not_lt h
    simp only [List.getD_eq_getElem?_getD, List.append_assoc]
    by_cases hj : j < lets.length
    · have : j ≠ k := by omega
      simp [List.getElem?_append_left hj, this]
    · rw [List.getElem?_append_right (by omega)]
      have hnone : lets[j]? = none := by simp; omega
      by_cases hj2 : j - lets.length < k - lets.length
      · have : j ≠ k := by omega
        rw [List.getElem?_append_left (by simpa using hj2)]
        simp [this, hnone, hj2]
      · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hj2)]
        simp only [List.length_replicate]
        by_cases hjk : j = k
        · subst hjk; simp
        · have : j - lets.length - (k - lets.length) ≠ 0 := by omega
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero this
          rw [hm]
          simp [hjk, hnone]

theorem setSlot_length (lets : List Value) (k : Nat) (v : Value) (ok : Nat)
    (h : lets.length ≤ ok) (hk : k < ok) : (setSlot lets k v).length ≤ ok := by
  unfold setSlot
  split
  · simpa using h
  · simp; omega

/-- Setting a slot a list has: the other slots stay. -/
theorem setSlot_in (L : List Value) (k : Nat) (v : Value) (h : k < L.length) :
    (setSlot L k v).length = L.length ∧ (setSlot L k v)[k]? = some v ∧
      ∀ j, j ≠ k → (setSlot L k v)[j]? = L[j]? := by
  unfold setSlot
  rw [if_pos h]
  refine ⟨by simp, by simp [h], ?_⟩
  intro j hj
  have : ¬ k = j := fun h => hj h.symm
  simp [this]

/-! ## Running the statements of a step -/

theorem runSs_append (evalI : List Value → List Value → Expr → Option Value)
    (params : List Value) :
    ∀ (xs ys : List SStmt) (L : List Value), runSs evalI params L (xs ++ ys) =
      match runSs evalI params L xs with
      | some L1 => runSs evalI params L1 ys
      | none => none
  | [], ys, L => by simp [runSs]
  | x :: xs, ys, L => by
    simp only [List.cons_append, runSs]
    cases runS evalI params L x with
    | none => rfl
    | some L1 => exact runSs_append evalI params xs ys L1

/-! ## One action, read as its step -/

/-- What is fixed while the step of one action is compared with a run of
the action: the aggregate `a` before the step, the arguments `args`, the
let slots `F` the action's values came to, and the parameters `P0` of the
step before its unknown ones. -/
structure Frame where
  call : Nat → List Value → Except Failure Value
  evalI : List Value → List Value → Expr → Option Value
  r : RAggregate
  c : Ctx
  a : AggVal
  args : List Value
  F : List Value
  /-- The parameters the action's values are worked out on (§7.12.11). -/
  PW : List Value
  P0 : List Value
  /-- `FO f v`: `v` is a value field `f` may have. -/
  FO : Nat → Value → Prop

/-- What holds of a frame. -/
structure Frame.Ok (fr : Frame) : Prop where
  agrees : Agrees fr.call fr.evalI
  pw : ∃ more, fr.P0 = fr.PW ++ more
  plen : fr.P0.length = fr.c.tags + fr.c.dims
  before : fr.P0[0]? = some (.record fr.r.name fr.a.fields)
  arg : ∀ p, p < fr.c.n → fr.P0[1 + p]? = some (arg (fr.args ++ fr.F) p)
  slot : ∀ p, fr.c.n ≤ p → Run.arg (fr.args ++ fr.F) p = fr.F.getD (p - fr.c.n) .none
  tagv : ∀ i, i < fr.c.dims → fr.P0[fr.c.tags + i]? = some (.int (stateOf fr.a.dims i))
  flen : fr.a.fields.length = fr.c.fields.length
  lists : fr.c.lists = fr.r.lists.map (·.1)
  owners : fr.c.ents = fr.r.lists.map (·.2)
  /-- Every entity before the step, at any depth, is an entity value. -/
  ents : AllEnts fr.r fr.a
  /-- Every entity is in the aggregate once. -/
  one : OneStack fr.r fr.a
  dims : fr.c.dims = fr.r.dims.length
  foa : ∀ f, fr.FO f (fr.a.fields.getD f .none)
  pres : ∀ s cur cur', execS fr.r fr.a (fr.args ++ fr.F) s cur = .ok cur' →
    (∀ f, fr.FO f (cur.fields.getD f .none)) → ∀ f, fr.FO f (cur'.fields.getD f .none)

/-- What an unknown parameter may be: a `Bool` for a condition, a value of
its field for a field. -/
def KindOk (FO : Nat → Value → Prop) : Option Nat → Value → Prop
  | none, v => ∃ b, v = .bool b
  | some f, v => FO f v

/-- The unknown parameters are what their kinds allow. -/
inductive Kinds (FO : Nat → Value → Prop) : List (Option Nat) → List Value → Prop
  | nil : Kinds FO [] []
  | cons {k : Option Nat} {v : Value} {ks : List (Option Nat)} {vs : List Value} :
    KindOk FO k v → Kinds FO ks vs → Kinds FO (k :: ks) (v :: vs)

theorem Kinds.length {FO : Nat → Value → Prop} {ks : List (Option Nat)} {vs : List Value}
    (h : Kinds FO ks vs) : vs.length = ks.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Kinds.append {FO : Nat → Value → Prop} {ks ks' : List (Option Nat)}
    {vs vs' : List Value} (h : Kinds FO ks vs) (h' : Kinds FO ks' vs') :
    Kinds FO (ks ++ ks') (vs ++ vs') := by
  induction h with
  | nil => simpa using h'
  | cons hk _ ih => exact .cons hk ih

theorem Kinds.get {FO : Nat → Value → Prop} {ks : List (Option Nat)} {vs : List Value}
    (h : Kinds FO ks vs) : ∀ (j : Nat) (v : Value), vs[j]? = some v →
      ∃ k, ks[j]? = some k ∧ KindOk FO k v := by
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

/-- The let slots `L` of the step say what the run has made so far: the
action's own let slots `lets`, `ok`, and the aggregate `cur` being built. -/
structure Inv (fr : Frame) (lets : List Value) (cur : AggVal) (L : List Value) : Prop where
  letsLen : lets.length ≤ fr.c.ok
  sync : ∀ j, j < fr.c.ok → L[j]? = some (lets.getD j .none)
  len : L.length = fr.c.ok + 1 + fr.c.fields.length + fr.c.dims
  ok : L[fr.c.ok]? = some (.bool true)
  /-- A field, up to what the states of the entities in it hold (`Same`). -/
  field : ∀ f, f < fr.c.fields.length →
    ∃ v, L[fr.c.fieldSlot f]? = some v ∧ Same v (cur.fields.getD f .none)
  tag : ∀ i, i < fr.c.dims → L[fr.c.tagSlot i]? = some (.int (stateOf cur.dims i))
  flen : cur.fields.length = fr.c.fields.length
  dlen : cur.dims.length = fr.c.dims
  fo : ∀ f, fr.FO f (cur.fields.getD f .none)

theorem Inv.setLet {fr : Frame} {lets : List Value} {cur : AggVal} {L : List Value}
    (h : Inv fr lets cur L) (k : Nat) (v : Value) (hk : k < fr.c.ok) :
    Inv fr (setSlot lets k v) cur (setSlot L k v) := by
  obtain ⟨hlen, hval, hother⟩ := setSlot_in L k v (by have := h.len; omega)
  refine ⟨setSlot_length lets k v _ h.letsLen hk, ?_, by rw [hlen, h.len], ?_, ?_, ?_, h.flen,
    h.dlen, h.fo⟩
  · intro j hj
    rw [setSlot_getD]
    by_cases hjk : j = k
    · subst hjk; simpa using hval
    · simpa [hjk, hother j hjk] using h.sync j hj
  · rw [hother _ (by omega)]; exact h.ok
  · intro f hf
    rw [hother _ (by unfold Ctx.fieldSlot; omega)]; exact h.field f hf
  · intro i hi
    rw [hother _ (by unfold Ctx.tagSlot; omega)]; exact h.tag i hi

theorem Inv.setOk {fr : Frame} {lets : List Value} {cur : AggVal} {L : List Value}
    (h : Inv fr lets cur L) : Inv fr lets cur (setSlot L fr.c.ok (.bool true)) := by
  obtain ⟨hlen, hval, hother⟩ := setSlot_in L fr.c.ok (.bool true) (by have := h.len; omega)
  refine ⟨h.letsLen, ?_, by rw [hlen, h.len], hval, ?_, ?_, h.flen, h.dlen, h.fo⟩
  · intro j hj
    rw [hother _ (by omega)]; exact h.sync j hj
  · intro f hf
    rw [hother _ (by unfold Ctx.fieldSlot; omega)]; exact h.field f hf
  · intro i hi
    rw [hother _ (by unfold Ctx.tagSlot; omega)]; exact h.tag i hi

/-- The aggregate being built changes in one field, and the field's slot
gets what the field is now, up to what states hold. -/
theorem Inv.setField {fr : Frame} {lets : List Value} {cur cur' : AggVal} {L : List Value}
    (h : Inv fr lets cur L) (f : Nat) (hf : f < fr.c.fields.length)
    (hdims : cur'.dims = cur.dims) (hflen : cur'.fields.length = cur.fields.length)
    (hsame : ∀ g, g ≠ f → cur'.fields.getD g .none = cur.fields.getD g .none)
    (hfo : ∀ g, fr.FO g (cur'.fields.getD g .none)) {v : Value}
    (hv : Same v (cur'.fields.getD f .none)) :
    Inv fr lets cur' (setSlot L (fr.c.fieldSlot f) v) := by
  obtain ⟨hlen, hval, hother⟩ := setSlot_in L (fr.c.fieldSlot f) v
    (by have := h.len; unfold Ctx.fieldSlot; omega)
  refine ⟨h.letsLen, ?_, by rw [hlen, h.len], ?_, ?_, ?_, by rw [hflen, h.flen],
    by rw [hdims, h.dlen], hfo⟩
  · intro j hj
    rw [hother _ (by unfold Ctx.fieldSlot; omega)]; exact h.sync j hj
  · rw [hother _ (by unfold Ctx.fieldSlot; omega)]; exact h.ok
  · intro g hg
    by_cases hgf : g = f
    · subst hgf; exact ⟨v, hval, hv⟩
    · rw [hother _ (by unfold Ctx.fieldSlot; omega), hsame g hgf]; exact h.field g hg
  · intro i hi
    rw [hother _ (by unfold Ctx.fieldSlot Ctx.tagSlot; omega), hdims]; exact h.tag i hi

/-- The aggregate being built moves in one dimension, and the dimension's
slot gets the state it is in now. -/
theorem Inv.setTag {fr : Frame} {lets : List Value} {cur cur' : AggVal} {L : List Value}
    (h : Inv fr lets cur L) (d : Nat) (hd : d < fr.c.dims)
    (hfields : cur'.fields = cur.fields) (hdlen : cur'.dims.length = cur.dims.length)
    (hsame : ∀ i, i ≠ d → stateOf cur'.dims i = stateOf cur.dims i) :
    Inv fr lets cur' (setSlot L (fr.c.tagSlot d) (.int (stateOf cur'.dims d))) := by
  obtain ⟨hlen, hval, hother⟩ := setSlot_in L (fr.c.tagSlot d) (.int (stateOf cur'.dims d))
    (by have := h.len; unfold Ctx.tagSlot; omega)
  refine ⟨h.letsLen, ?_, by rw [hlen, h.len], ?_, ?_, ?_, by rw [hfields, h.flen],
    by rw [hdlen, h.dlen], by rw [hfields]; exact h.fo⟩
  · intro j hj
    rw [hother _ (by unfold Ctx.tagSlot; omega)]; exact h.sync j hj
  · rw [hother _ (by unfold Ctx.tagSlot; omega)]; exact h.ok
  · intro g hg
    rw [hother _ (by unfold Ctx.fieldSlot Ctx.tagSlot; omega), hfields]; exact h.field g hg
  · intro i hi
    by_cases hid : i = d
    · subst hid; exact hval
    · rw [hother _ (by unfold Ctx.tagSlot; omega), hsame i hid]; exact h.tag i hi

/-! ## What the evaluator gives on the parameters and slots of a step -/

theorem unknown_get {α : Type} (P U0 U1 U2 : List α) (n m : Nat) (hP : P.length = n)
    (hU : U0.length = m) : (P ++ (U0 ++ U1 ++ U2))[n + m]? = (U1 ++ U2)[0]? := by
  rw [List.getElem?_append_right (by omega), List.append_assoc,
    List.getElem?_append_right (by omega)]
  congr 1
  omega

theorem unknown_get' {α : Type} (P U0 U1 U2 : List α) (n m i : Nat) (hP : P.length = n)
    (hU : U0.length = m) (hi : i < U1.length) : (P ++ (U0 ++ U1 ++ U2))[n + m + i]? = U1[i]? := by
  rw [List.getElem?_append_right (by omega), List.append_assoc,
    List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
  congr 1
  omega

theorem Frame.Ok.param {fr : Frame} (h : fr.Ok) (U L : List Value) (i : Nat) (v : Value)
    (hv : (fr.P0 ++ U)[i]? = some v) : fr.evalI (fr.P0 ++ U) L (.param i) = some v :=
  h.agrees.same (by simp [eval, hv])

theorem Frame.Ok.letVal {fr : Frame} (h : fr.Ok) (P L : List Value) (k : Nat) (v : Value)
    (hv : L[k]? = some v) : fr.evalI P L (.letVal k) = some v :=
  h.agrees.same (by simp [eval, hv])

theorem runSs_let (evalI : List Value → List Value → Expr → Option Value) (P L : List Value)
    (k : Nat) (e : Expr) (v : Value) (rest : List SStmt) (h : evalI P L e = some v) :
    runSs evalI P L (.letS k e :: rest) = runSs evalI P (setSlot L k v) rest := by
  simp [runSs, runS, h]

/-! ## A change of one field -/

theorem set_frame (cur : AggVal) (f : Nat) (x : Value) :
    ∀ g, g ≠ f → (cur.fields.set f x).getD g .none = cur.fields.getD g .none := by
  intro g hg
  have : ¬ f = g := fun h => hg h.symm
  simp [List.getD_eq_getElem?_getD, this]

theorem setList_frame (r : RAggregate) (cur : AggVal) (l : Nat) (items : List Value) :
    (r.setList cur l items).dims = cur.dims ∧
    (r.setList cur l items).fields.length = cur.fields.length ∧
    ∀ g, g ≠ (r.lists.map (·.1)).getD l 0 →
      (r.setList cur l items).fields.getD g .none = cur.fields.getD g .none := by
  unfold RAggregate.setList
  cases h : r.lists[l]? with
  | none => simp
  | some p =>
    obtain ⟨field, e⟩ := p
    refine ⟨rfl, by simp, ?_⟩
    intro g hg
    have : (r.lists.map (·.1)).getD l 0 = field := by
      simp [List.getD_eq_getElem?_getD, h]
    rw [this] at hg
    exact set_frame cur field _ g hg

/-- What a plain member leaves is what its statements leave. -/
def SimR (fr : Frame) (out : List SStmt × List (Option Nat)) (u : List (Option Nat))
    (U0 : List Value) (L : List Value) (lets : List Value) (cur' : AggVal) : Prop :=
  ∃ ks U1 L', out.2 = u ++ ks ∧ Kinds fr.FO ks U1 ∧
    (∀ U2, runSs fr.evalI (fr.P0 ++ (U0 ++ U1 ++ U2)) L out.1 = some L') ∧ Inv fr lets cur' L'

theorem sim_unknown (fr : Frame) (hfr : fr.Ok) (f : Nat) (hf : f < fr.c.fields.length)
    (u : List (Option Nat)) (U0 : List Value) (hU0 : U0.length = u.length)
    (lets : List Value) (cur cur' : AggVal) (L : List Value) (hinv : Inv fr lets cur L)
    (hdims : cur'.dims = cur.dims) (hflen : cur'.fields.length = cur.fields.length)
    (hsame : ∀ g, g ≠ f → cur'.fields.getD g .none = cur.fields.getD g .none)
    (hfo : ∀ g, fr.FO g (cur'.fields.getD g .none)) :
    SimR fr (fr.c.unknownField f u) u U0 L lets cur' := by
  refine ⟨[some f], [cur'.fields.getD f .none], _, rfl, .cons (hfo f) .nil, ?_,
    hinv.setField f hf hdims hflen hsame hfo rfl⟩
  intro U2
  have : fr.evalI (fr.P0 ++ (U0 ++ [cur'.fields.getD f .none] ++ U2)) L (fr.c.unknown u) =
      some (cur'.fields.getD f .none) := by
    apply hfr.param
    rw [unknown_get _ _ _ _ _ _ hfr.plen hU0]
    simp
  show runSs fr.evalI _ L [.letS (fr.c.fieldSlot f) (fr.c.unknown u)] = _
  rw [runSs_let _ _ _ _ _ _ _ this]
  rfl

/-- A statement that sets a field to a value the step says, up to what
states hold. -/
theorem sim_same (fr : Frame) (f : Nat) (hf : f < fr.c.fields.length)
    (u : List (Option Nat)) (U0 : List Value)
    (lets : List Value) (cur cur' : AggVal) (L : List Value) (hinv : Inv fr lets cur L)
    (e : Expr) (v : Value) (hv : Same v (cur'.fields.getD f .none))
    (he : ∀ U, fr.evalI (fr.P0 ++ U) L e = some v)
    (hdims : cur'.dims = cur.dims) (hflen : cur'.fields.length = cur.fields.length)
    (hsame : ∀ g, g ≠ f → cur'.fields.getD g .none = cur.fields.getD g .none)
    (hfo : ∀ g, fr.FO g (cur'.fields.getD g .none)) :
    SimR fr ([.letS (fr.c.fieldSlot f) e], u) u U0 L lets cur' := by
  refine ⟨[], [], _, by simp, .nil, ?_, hinv.setField f hf hdims hflen hsame hfo hv⟩
  intro U2
  show runSs fr.evalI _ L [.letS (fr.c.fieldSlot f) e] = _
  rw [runSs_let _ _ _ _ _ _ _ (he _)]
  rfl

/-- A statement that sets a field to a value the step says. -/
theorem sim_known (fr : Frame) (_ : fr.Ok) (f : Nat) (hf : f < fr.c.fields.length)
    (u : List (Option Nat)) (U0 : List Value)
    (lets : List Value) (cur cur' : AggVal) (L : List Value) (hinv : Inv fr lets cur L)
    (e : Expr)
    (he : ∀ U, fr.evalI (fr.P0 ++ U) L e = some (cur'.fields.getD f .none))
    (hdims : cur'.dims = cur.dims) (hflen : cur'.fields.length = cur.fields.length)
    (hsame : ∀ g, g ≠ f → cur'.fields.getD g .none = cur.fields.getD g .none)
    (hfo : ∀ g, fr.FO g (cur'.fields.getD g .none)) :
    SimR fr ([.letS (fr.c.fieldSlot f) e], u) u U0 L lets cur' := by
  exact sim_same fr f hf u U0 lets cur cur' L hinv e _ rfl he hdims hflen hsame hfo

theorem stateOf_set (dims : List DimVal) (d : Nat) (x : DimVal) (hd : d < dims.length) :
    stateOf (dims.set d x) d = x.1 ∧ ∀ i, i ≠ d → stateOf (dims.set d x) i = stateOf dims i := by
  refine ⟨by simp [stateOf, List.getD_eq_getElem?_getD, hd], ?_⟩
  intro i hi
  have : ¬ d = i := fun h => hi h.symm
  simp [stateOf, List.getD_eq_getElem?_getD, this]

/-! ## Owned lists (§7.45.9) -/

/-- An owned list in range: its field, its entity, and what the step reads
of them. -/
theorem Frame.Ok.owned {fr : Frame} (hfr : fr.Ok) (l : Nat) (hl : l < fr.c.lists.length) :
    ∃ field ent, fr.r.lists[l]? = some (field, ent) ∧ fr.c.lists.getD l 0 = field ∧
      fr.r.entity l = ent ∧ fr.c.ents.getD l default = ent := by
  have hl' : l < fr.r.lists.length := by
    have := congrArg List.length hfr.lists; simp at this; omega
  refine ⟨(fr.r.lists[l]).1, (fr.r.lists[l]).2, by simp [hl'], ?_, ?_, ?_⟩
  · rw [hfr.lists]; simp [List.getD_eq_getElem?_getD, hl']
  · simp [RAggregate.entity, List.getD_eq_getElem?_getD, hl']
  · rw [hfr.owners]; simp [List.getD_eq_getElem?_getD, hl']

theorem entities_of {r : RAggregate} {l field : Nat} {ent : REntity}
    (h : r.lists[l]? = some (field, ent)) (a : AggVal) :
    r.entities a l = (a.fields.getD field .none).items := by
  simp [RAggregate.entities, h]

theorem setList_of {r : RAggregate} {l field : Nat} {ent : REntity}
    (h : r.lists[l]? = some (field, ent)) (a : AggVal) (items : List Value) :
    r.setList a l items = { a with fields := a.fields.set field (.list items) } := by
  simp [RAggregate.setList, h]

/-- The field before the step. -/
theorem Frame.Ok.evalBefore {fr : Frame} (hfr : fr.Ok) (P L : List Value)
    (hpre : ∀ (i : Nat) (v : Value), fr.P0[i]? = some v → P[i]? = some v) (f : Nat)
    (hf : f < fr.c.fields.length) :
    eval fr.call P L (.field (.param 0) f) = .ok (fr.a.fields.getD f .none) := by
  have hf' : f < fr.a.fields.length := by rw [hfr.flen]; exact hf
  simp [eval, hpre _ _ hfr.before, List.getD_eq_getElem?_getD, hf', bind, Except.bind,
    pure, Except.pure]

/-- `if found` whose condition holds runs its first branch. -/
theorem sim_ifT (fr : Frame) (cond : Expr) (T F : List SStmt) (u : List (Option Nat))
    (U0 L lets : List Value) (cur' : AggVal)
    (hc : ∀ U, fr.evalI (fr.P0 ++ U) L cond = some (.bool true))
    (h : SimR fr (T, u) u U0 L lets cur') : SimR fr ([.ifS cond T F], u) u U0 L lets cur' := by
  obtain ⟨ks, U1, L', hk, hkinds, hrun, hinv⟩ := h
  refine ⟨ks, U1, L', hk, hkinds, fun U2 => ?_, hinv⟩
  show runSs fr.evalI _ L [.ifS cond T F] = _
  simp only [runSs, runS, hc, hrun U2]

/-- A condition outside any loop as the step reads it (`Ctx.cond`): its tests
of the aggregate's states, and its parts on data their let slots, read as
`value = true` (§7.7.1). -/
theorem idxOf_get {α : Type} [DecidableEq α] : ∀ (qs : List α) (q : α) (i : Nat),
    qs.idxOf? q = some i → qs[i]? = some q
  | [], q, i, h => by simp at h
  | x :: xs, q, i, h => by
    rw [List.idxOf?_cons] at h
    by_cases hx : x = q
    · subst hx; simp at h; subst h; simp
    · simp [hx] at h
      obtain ⟨j, hj, rfl⟩ := h
      simpa using idxOf_get xs q j hj

/-- The unknown `Bool`s of the tests over owned lists, given what the
tests are, read as the tests (`quantParam`). -/
theorem quantParam_eval (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (r : RAggregate) (a : AggVal) {ent : Option (List DimVal)} (qs : List LExpr) (base : Nat)
    (hp : ∀ i q, qs[i]? = some q → params[base + i]? = some (.bool (evalOn r a ent q))) :
    ∀ q x, quantParam qs base q = some x → eval call params lets x = .ok (.bool (evalOn r a ent q)) := by
  intro q x h
  simp only [quantParam, Option.map_eq_some_iff] at h
  obtain ⟨i, hi, rfl⟩ := h
  simp [eval, hp i q (idxOf_get qs q i hi)]

/-- A test over one of the loop entity's own lists is never among the
tests over owned lists of a condition outside any loop. -/
theorem sub_not_quants (al : Bool) (l d : Nat) (ss : List Nat) :
    ∀ c : LExpr, LExpr.sub al l d ss ∉ c.quants
  | .not x => by simpa [LExpr.quants] using sub_not_quants al l d ss x
  | .and x y => by
    simp [LExpr.quants, sub_not_quants al l d ss x, sub_not_quants al l d ss y]
  | .or x y => by
    simp [LExpr.quants, sub_not_quants al l d ss x, sub_not_quants al l d ss y]
  | .is _ _ | .lit _ | .all _ _ _ | .any _ _ _ | .each _ _ | .line _ _ | .sub _ _ _ _
  | .data _ _ | .value _ => by simp [LExpr.quants]

theorem topTest_eval (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (r : RAggregate) (a : AggVal) (dims eDims : Nat) (tag : Nat → Expr)
    (data : Nat → Nat → Option Expr) (hnone : ∀ l p, data l p = none) (o : LExpr → Bool)
    (htag : ∀ d, d < dims → eval call params lets (tag d) = .ok (.int (stateOf a.dims d)))
    (quant : LExpr → Option Expr)
    (hq : ∀ q x, quant q = some x → eval call params lets x = .ok (.bool (evalOn r a none q)))
    (hsub : ∀ al l d ss, quant (.sub al l d ss) = none) :
    ∀ (t : LExpr) (e : Expr), condOk dims eDims false t = true →
      (∀ k, LExpr.value k ∈ t.subs →
        ∃ v, lets[k]? = some v ∧ o (.value k) = Value.eq v (.bool true)) →
      memberTest tag none data t quant = some e →
      eval call params lets e = .ok (.bool (evalOn r a none (t.fill o)))
  | .is d ss, e, hd, _, h => by
    simp only [memberTest, Option.some.injEq] at h
    subst h
    simp only [condOk, decide_eq_true_eq] at hd
    simpa [evalOn, LExpr.fill] using isAny_eval call params lets (tag d) _ (htag d hd) ss
  | .lit b, e, _, _, h => by
    simp only [memberTest, Option.some.injEq] at h
    subst h
    simp [eval, evalOn, LExpr.fill]
  | .value k, e, _, hv, h => by
    simp only [memberTest, Option.some.injEq] at h
    subst h
    obtain ⟨v, hk, ho⟩ := hv k (by simp [LExpr.subs])
    simp [eval, hk, evalOn, LExpr.fill, ho, bind, Except.bind, pure, Except.pure]
  | .not t, e, hd, hv, h => by
    simp only [memberTest, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    simp only [condOk] at hd
    simp [eval, topTest_eval call params lets r a dims eDims tag data hnone o htag quant hq hsub t x hd
      (fun k hk => hv k (by simpa [LExpr.subs] using hk)) hx, evalOn, LExpr.fill, bind,
      Except.bind, pure, Except.pure]
  | .and t u, e, hd, hv, h => by
    simp only [condOk, Bool.and_eq_true] at hd
    simp only [memberTest] at h
    split at h
    · rename_i x y hx hy
      simp only [Option.some.injEq] at h
      subst h
      have h1 := topTest_eval call params lets r a dims eDims tag data hnone o htag quant hq hsub t x hd.1
        (fun k hk => hv k (by simp [LExpr.subs, hk])) hx
      have h2 := topTest_eval call params lets r a dims eDims tag data hnone o htag quant hq hsub u y hd.2
        (fun k hk => hv k (by simp [LExpr.subs, hk])) hy
      cases h3 : evalOn r a none (t.fill o) <;> cases h4 : evalOn r a none (u.fill o) <;>
        simp [eval, h1, h2, h3, h4, evalOn, LExpr.fill, bind, Except.bind, pure, Except.pure]
    · cases h
  | .or t u, e, hd, hv, h => by
    simp only [condOk, Bool.and_eq_true] at hd
    simp only [memberTest] at h
    split at h
    · rename_i x y hx hy
      simp only [Option.some.injEq] at h
      subst h
      have h1 := topTest_eval call params lets r a dims eDims tag data hnone o htag quant hq hsub t x hd.1
        (fun k hk => hv k (by simp [LExpr.subs, hk])) hx
      have h2 := topTest_eval call params lets r a dims eDims tag data hnone o htag quant hq hsub u y hd.2
        (fun k hk => hv k (by simp [LExpr.subs, hk])) hy
      cases h3 : evalOn r a none (t.fill o) <;> cases h4 : evalOn r a none (u.fill o) <;>
        simp [eval, h1, h2, h3, h4, evalOn, LExpr.fill, bind, Except.bind, pure, Except.pure]
    · cases h
  | .line _ _, e, _, _, h => by simp [memberTest] at h
  | .data _ _, e, _, _, h => by simp [memberTest, hnone] at h
  | .all l d ss, e, _, _, h => by
    simp only [memberTest, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    cases hb : evalOn r a none (.all l d ss) <;>
      simp [eval, hq _ _ hx, hb, LExpr.fill, bind, Except.bind, pure, Except.pure, Value.eq]
  | .any l d ss, e, _, _, h => by
    simp only [memberTest, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    cases hb : evalOn r a none (.any l d ss) <;>
      simp [eval, hq _ _ hx, hb, LExpr.fill, bind, Except.bind, pure, Except.pure, Value.eq]
  | .each l p, e, _, _, h => by
    simp only [memberTest, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    cases hb : evalOn r a none (.each l p) <;>
      simp [eval, hq _ _ hx, hb, LExpr.fill, bind, Except.bind, pure, Except.pure, Value.eq]
  | .sub al l d ss, e, _, _, h => by simp [memberTest, hsub] at h

/-- The parts on data of a condition the run worked out are let slots the
step has, with the values `valueOf` reads (§7.7.1). -/
theorem valuesSet_read (cond : LExpr) (lets L : List Value)
    (hset : valuesSet lets cond = true)
    (hlets : ∀ (k : Nat) (w : Value), lets[k]? = some w → L[k]? = some w) :
    ∀ k, LExpr.value k ∈ cond.subs →
      ∃ v, L[k]? = some v ∧ valueOf lets (.value k) = Value.eq v (.bool true) := by
  intro k hk
  have hlt : k < lets.length := by
    have := List.all_eq_true.mp hset _ hk
    simpa using this
  refine ⟨lets[k], hlets k _ (by simp [hlt]), ?_⟩
  simp [valueOf, List.getD_eq_getElem?_getD, hlt]

/-- What the expressions of a `for each` and of a change by identity read. -/
theorem Frame.Ok.reads {fr : Frame} (hfr : fr.Ok) {lets : List Value} {cur : AggVal}
    {L : List Value} (hinv : Inv fr lets cur L) (next : Nat) (hnext : next ≤ fr.c.ok)
    (hF : ∀ j, j < next → fr.F.getD j .none = lets.getD j .none) :
    Reads fr.c fr.r fr.a (fr.args ++ fr.F) next fr.P0 L where
  lists := hfr.lists
  before := hfr.before
  flen := hfr.flen
  arg := hfr.arg
  slot := fun j hj => by
    rw [hinv.sync j (by omega), hfr.slot _ (by omega), show fr.c.n + j - fr.c.n = j by omega,
      hF j hj]
  tagv := hfr.tagv

/-- What an expression comes to on the known parameters, the evaluator says
whatever the unknown ones are. -/
theorem Frame.Ok.known {fr : Frame} (hfr : fr.Ok) {L : List Value} {e : Expr} {v : Value}
    (h : eval fr.call fr.P0 L e = .ok v) (U : List Value) : fr.evalI (fr.P0 ++ U) L e = some v :=
  hfr.agrees fr.P0 L e v U L h fun _ _ h => h

theorem eachEntity_eachIn (r : RAggregate) (ent : REntity) (a : AggVal) (args : List Value)
    (body : List EStmt) : ∀ vs, eachEntity r ent a args body vs =
      eachIn (fun x => execEs r ent a args x body x) vs
  | [] => rfl
  | v :: rest => by simp only [eachEntity, eachIn, eachEntity_eachIn r ent a args body rest]

/-- A `for each` and its statement in the step; `vals` are the values
worked out for its entities and for those of the loops below (§7.12.13),
which the step reads right. -/
theorem sim_forEach (fr : Frame) (hfr : fr.Ok) (l : Nat) (vals : List (Nat × Expr))
    (body : List EStmt) (next : Nat) (u : List (Option Nat))
    (U0 : List Value) (hU0 : U0.length = u.length) (lets : List Value) (cur cur' : AggVal)
    (L : List Value) (hfit : plainFits fr.c next (.forEach l body) = true) (hnext : next ≤ fr.c.ok)
    (hF : ∀ j, j < next → fr.F.getD j .none = lets.getD j .none)
    (hexec : execS fr.r fr.a (fr.args ++ fr.F) (.forEach l body) cur = .ok cur')
    (hinv : Inv fr lets cur L)
    (hvals : ValsOk fr.call fr.c fr.r fr.a (fr.args ++ fr.F) next fr.P0 L l vals) :
    SimR fr (fr.c.forEachStep l vals body u) u U0 L lets cur' := by
  have hfo := hfr.pres _ cur cur' hexec hinv.fo
  simp only [plainFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
  obtain ⟨⟨⟨hf, hl⟩, hbody⟩, hloops⟩ := hfit
  obtain ⟨field, ent, hrl, hcl, hent, hce⟩ := hfr.owned l hl
  have hzip : fr.c.lists.zip fr.c.ents = fr.r.lists := by
    rw [hfr.lists, hfr.owners, List.zip_map']; simp
  rw [hzip, hce] at hloops
  rw [hcl] at hf
  simp only [execS] at hexec
  rw [hent] at hexec
  split at hexec
  · cases hexec
  · rename_i items heach
    cases hexec
    rw [setList_of hrl] at hfo ⊢
    unfold Ctx.forEachStep
    rw [hce]
    cases hit : eachItem fr.c vals ent [] body (.param 0) with
    | none =>
      simp only [hcl]
      exact sim_unknown fr hfr field hf u U0 hU0 lets cur _ L hinv rfl (by simp)
        (set_frame cur field _) hfo
    | some item =>
      simp only [hcl]
      rw [eachEntity_eachIn, entities_of hrl] at heach
      have hfl : field < cur.fields.length := by rw [hinv.flen]; exact hf
      have hmap : ∃ ys, (fr.a.fields.getD field .none).items.mapM
          (fun v => eval fr.call (v :: fr.P0) L item) = .ok ys ∧ ys.map bare = items.map bare := by
        refine eachIn_map (call := fr.call) (L := L) (E := fr.P0) (item := item) _ _ items
          (fun v hv x hx => ?_) heach
        have hs : [v] ∈ stacksOf fr.r fr.a l [] := by
          simp only [stacksOf, stacks, List.mem_flatMap, List.mem_singleton]
          exact ⟨v, by rw [entities_of hrl]; exact hv, rfl⟩
        have hv' := hfr.ents.head hs
        simp only [List.headD_cons] at hv'
        refine eachItem_sim (hfr.reads hinv next hnext hF) hfr.ents l vals hvals body [] [v]
          (.param 0) item v.toEnt x hs hbody (by rw [hent]; exact hloops)
          (by rw [hent]; exact hit) (by rw [hent]; exact hx) ⟨v.toEnt, ?_, rfl⟩
        simp [eval, hv']
      obtain ⟨ys, hys, hsame⟩ := hmap
      refine sim_same fr field hf u U0 lets cur _ L hinv _ (.list ys)
        (by simpa [List.getD_eq_getElem?_getD, hfl] using same_list.mpr hsame)
        (hfr.known ?_) rfl (by simp) (set_frame cur field _) hfo
      have hb := hfr.evalBefore fr.P0 L (fun _ _ h => h) field hf
      unfold Ctx.before
      rw [hcl]
      unfold eval
      rw [hb]
      simp only [ok_bind, hys]
      rfl

/-- A change by identity as the run runs it: the entity found, what the
change makes of it, and the list with that in its place. -/
theorem atStep_exec (r : RAggregate) (a cur cur' : AggVal) (args : List Value) (c : Ctx)
    (next : Nat) (s : RStmt) (l k : Nat) (e : EStmt)
    (hs : (l, k, e) ∈ (match s with
      | .atMove l k d ss t fill => some (l, k, EStmt.move d ss t fill)
      | .atSet l k f v => some (l, k, EStmt.set f v)
      | .atE l k e => some (l, k, e)
      | _ => none))
    (hfit : plainFits c next s = true) (hexec : execS r a args s cur = .ok cur') :
    (c.lists.getD l 0 < c.fields.length ∧ l < c.lists.length ∧ k < c.n ∧
      oneFits c next e = true) ∧ ∃ i x',
      findKey (r.entity l) (r.entities a l) (arg args k) = some i ∧
      LeafRun r (r.entity l) a args ((r.entities a l).getD i .none).toEnt e
        ((r.entities cur l).getD i .none).toEnt x' ∧
      cur' = r.setList cur l ((r.entities cur l).set i x'.toValue) := by
  cases s with
  | atMove l' k' d ss t fill =>
    simp only [Option.mem_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    simp only [plainFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
    refine ⟨⟨hfit.1.1, hfit.1.2, hfit.2, rfl⟩, ?_⟩
    simp only [execS] at hexec
    split at hexec
    · cases hexec
    · rename_i i hi
      split at hexec
      · rename_i hsrc
        cases hexec
        exact ⟨i, _, hi, ⟨hsrc, rfl⟩, rfl⟩
      · cases hexec
  | atSet l' k' f v =>
    simp only [Option.mem_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    simp only [plainFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
    refine ⟨⟨hfit.1.1.1, hfit.1.1.2, hfit.1.2, hfit.2⟩, ?_⟩
    simp only [execS] at hexec
    split at hexec
    · cases hexec
    · rename_i i hi
      cases hexec
      exact ⟨i, _, hi, rfl, rfl⟩
  | atE l' k' e' =>
    simp only [Option.mem_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    simp only [plainFits, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hfit
    refine ⟨⟨hfit.1.1.1.1, hfit.1.1.1.2, hfit.1.1.2, hfit.2⟩, ?_⟩
    simp only [execS] at hexec
    split at hexec
    · cases hexec
    · rename_i i hi
      split at hexec
      · cases hexec
      · rename_i x' hx
        cases hexec
        exact ⟨i, x', hi, leaf_of_exec hfit.1.2 hx, rfl⟩
  | _ => simp at hs

/-- **A change by identity and its statements in the step** (§7.45.9):
the entity is found in the list before the step and changed where it is,
at any depth (`byIdentity`, `Ctx.atStep`). -/
theorem sim_atStep (fr : Frame) (hfr : fr.Ok) (s : RStmt) (next : Nat) (u : List (Option Nat))
    (U0 : List Value) (hU0 : U0.length = u.length) (lets : List Value) (cur cur' : AggVal)
    (L : List Value) (hfit : plainFits fr.c next s = true) (hnext : next ≤ fr.c.ok)
    (hF : ∀ j, j < next → fr.F.getD j .none = lets.getD j .none)
    (hexec : execS fr.r fr.a (fr.args ++ fr.F) s cur = .ok cur') (hinv : Inv fr lets cur L)
    (hfo : ∀ f, fr.FO f (cur'.fields.getD f .none))
    {l k : Nat} {e : EStmt} (hs : stepR fr.c s u = fr.c.atStep l k e u)
    (hm : (l, k, e) ∈ (match s with
      | .atMove l k d ss t fill => some (l, k, EStmt.move d ss t fill)
      | .atSet l k f v => some (l, k, EStmt.set f v)
      | .atE l k e => some (l, k, e)
      | _ => none)) :
    SimR fr (stepR fr.c s u) u U0 L lets cur' := by
  rw [hs]
  obtain ⟨⟨hf, hl, hk, hone⟩, i, x', hfind, hrun, rfl⟩ :=
    atStep_exec fr.r fr.a cur cur' _ fr.c next s l k e hm hfit hexec
  obtain ⟨field, ent, hrl, hcl, hent, hce⟩ := hfr.owned l hl
  rw [hcl] at hf
  rw [hent] at hfind hrun
  rw [entities_of hrl] at hfind hrun
  rw [entities_of hrl] at hrun hfo ⊢
  rw [setList_of hrl] at hfo ⊢
  have hfl : field < cur.fields.length := by rw [hinv.flen]; exact hf
  unfold Ctx.atStep
  rw [hce]
  cases hby : byIdentity fr.c ent (fr.c.before l) k 0 1 e with
  | none =>
    simp only [hcl]
    exact sim_unknown fr hfr field hf u U0 hU0 lets cur _ L hinv rfl (by simp)
      (set_frame cur field _) hfo
  | some res =>
    obtain ⟨fd, src, pos, item⟩ := res
    simp only [hcl]
    have hsim : ∀ (L1 : List Value), Inv fr lets cur L1 →
        eval fr.call fr.P0 L1 pos = .ok (.int (i : Int)) ∧
        Gives fr.call fr.P0 L1 1 fd src item
          (((cur.fields.getD field .none).items).getD i .none).toEnt x' := by
      intro L1 hinv1
      refine (byIdentity_sim (S := []) (hfr.reads hinv1 next hnext hF) e ent (fr.c.before l) (fr.a.fields.getD field .none) k
        i 1 fd src pos item _ x' (.field _ (Finds.param 0)) ?_ ?_ hk
        hone hfind hrun hby).2
      · unfold Ctx.before
        rw [hcl]
        exact hfr.evalBefore _ L1 (fun _ _ h => h) field hf
      · intro v hv q w hw
        exact hfr.ents l v q w (by rw [entities_of hrl]; exact hv) (by rw [hent]; exact hw)
    have hupd : ∀ (L1 : List Value), Inv fr lets cur L1 →
        SimR fr ([.letS (fr.c.fieldSlot field) (.listUpdate (.letVal (fr.c.fieldSlot field)) pos item)],
          u) u U0 L1 lets ⟨cur.fields.set field
            (.list ((cur.fields.getD field .none).items.set i x'.toValue)), cur.dims⟩ := by
      intro L1 hinv1
      obtain ⟨v, hv, hsame⟩ := hinv1.field field hf
      obtain ⟨hp, _, _, hmade⟩ := hsim L1 hinv1
      obtain ⟨y, hy, hyx⟩ := hmade [] (v.items.getD i .none).toEnt rfl (same_getD hsame.items i).ent
      refine sim_same fr field hf u U0 lets cur _ L1 hinv1 _ (.list (v.items.set i y.toValue)) ?_
        (hfr.known (eval_update (by simp [eval, hv]) hp hy)) rfl (by simp)
        (set_frame cur field _) hfo
      simpa [List.getD_eq_getElem?_getD, hfl] using
        same_list.mpr (same_set hsame.items i hyx.value)
    refine sim_ifT fr _ _ _ u U0 L lets _ (hfr.known (hsim L hinv).2.1) ?_
    cases src with
    | none => exact hupd L hinv
    | some t =>
      obtain ⟨ks, U1, L', hk', hkinds, hrun', hinv'⟩ := hupd _ hinv.setOk
      refine ⟨ks, U1, L', hk', hkinds, fun U2 => ?_, hinv'⟩
      show runSs fr.evalI _ L (.letS fr.c.ok (.and (.letVal fr.c.ok) t) :: _) = _
      rw [runSs_let _ _ _ _ _ (Value.bool true) _ (hfr.known ?_ _)]
      · exact hrun' U2
      · simp [eval, hinv.ok, (hsim L hinv).2.2.1 t rfl, bind, Except.bind, pure, Except.pure]

/-- **A plain member of a body and its statements in the step** (§11.3):
when the member runs, the statements run to slots that say what it made. -/
theorem sim_R (fr : Frame) (hfr : fr.Ok) (s : RStmt) (next : Nat) (u : List (Option Nat))
    (U0 : List Value) (hU0 : U0.length = u.length) (lets : List Value) (cur cur' : AggVal)
    (L : List Value) (hfit : plainFits fr.c next s = true) (hnext : next ≤ fr.c.ok)
    (hF : ∀ j, j < next → fr.F.getD j .none = lets.getD j .none)
    (hexec : execS fr.r fr.a (fr.args ++ fr.F) s cur = .ok cur') (hinv : Inv fr lets cur L) :
    SimR fr (stepR fr.c s u) u U0 L lets cur' := by
  have hfo := hfr.pres s cur cur' hexec hinv.fo
  cases s with
  | move d ss t fill =>
    simp only [plainFits, decide_eq_true_eq] at hfit
    simp only [execS] at hexec
    split at hexec
    · rename_i hsrc
      cases hexec
      have hd : d < cur.dims.length := by rw [hinv.dlen]; exact hfit
      obtain ⟨hat, hsame⟩ := stateOf_set cur.dims d
        (t, fillFields fr.r.dims fr.a.dims (fr.args ++ fr.F) noPick d t fill) hd
      refine ⟨[], [], setSlot (setSlot L fr.c.ok (.bool true)) (fr.c.tagSlot d) (.int t),
        by simp [stepR], .nil, ?_, ?_⟩
      · intro U2
        have hpre : ∀ i v, fr.P0[i]? = some v → (fr.P0 ++ (U0 ++ [] ++ U2))[i]? = some v :=
          fun i v h => prefix_get _ _ _ _ h
        generalize fr.P0 ++ (U0 ++ [] ++ U2) = P at hpre ⊢
        have h1 : fr.evalI P L (.and (.letVal fr.c.ok) (isAny (fr.c.tag d) ss)) =
            some (.bool true) := by
          apply hfr.agrees.same
          have htag := isAny_eval fr.call P L (fr.c.tag d) (stateOf fr.a.dims d)
            (by simp [Ctx.tag, eval, hpre _ _ (hfr.tagv d hfit)]) ss
          rw [hsrc] at htag
          simp [eval, hinv.ok, htag, bind, Except.bind, pure, Except.pure]
        have h2 : ∀ L', fr.evalI P L' (.int t) = some (.int t) :=
          fun L' => hfr.agrees.same (by simp [eval])
        show runSs fr.evalI _ L [.letS fr.c.ok _, .letS (fr.c.tagSlot d) (.int t)] = _
        rw [runSs_let _ _ _ _ _ _ _ h1, runSs_let _ _ _ _ _ _ _ (h2 _)]
        rfl
      · have := (hinv.setOk).setTag
          (cur' := ⟨cur.fields, setDim cur.dims fr.r.dims fr.a.dims (fr.args ++ fr.F) noPick d t fill⟩)
          d hfit rfl (by simp [setDim]) hsame
        simpa [setDim, hat] using this
    · cases hexec
  | set f v =>
    simp only [plainFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
    simp only [execS, Except.ok.injEq] at hexec
    subst hexec
    have hfl : f < cur.fields.length := by rw [hinv.flen]; exact hfit.1
    refine sim_same fr f hfit.1 u U0 lets cur _ L hinv _ _ ?_ (hfr.known (setVal_eval (S := [])
      (hfr.reads hinv next hnext hF) (hfr.evalBefore _ L (fun _ _ h => h) f hfit.1) v hfit.2)) rfl
      (by simp) (set_frame cur f _) hfo
    simp [List.getD_eq_getElem?_getD, hfl, Same]
  | append f p =>
    simp only [plainFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
    simp only [execS, Except.ok.injEq] at hexec
    subst hexec
    have hfl : f < cur.fields.length := by rw [hinv.flen]; exact hfit.1
    refine sim_same fr f hfit.1 u U0 lets cur _ L hinv _ _ ?_ (hfr.known (setVal_eval (S := [])
      (hfr.reads hinv next hnext hF) (hfr.evalBefore _ L (fun _ _ h => h) f hfit.1) (.appended p)
      (by simpa [valFits] using hfit.2))) rfl (by simp) (set_frame cur f _) hfo
    simp [List.getD_eq_getElem?_getD, hfl, Same, Val.eval]
  | remove f p =>
    simp only [plainFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
    have hfl : f < cur.fields.length := by rw [hinv.flen]; exact hfit.1
    obtain ⟨w, hw, hsame⟩ := hinv.field f hfit.1
    have hrem := removed_eval (call := fr.call) (hfr.evalBefore fr.P0 L (fun _ _ h => h) f hfit.1)
      (show eval fr.call fr.P0 L (.param (1 + p)) = .ok (Run.arg (fr.args ++ fr.F) p) by
        simp [eval, hfr.arg p hfit.2])
      (show eval fr.call fr.P0 L (.letVal (fr.c.fieldSlot f)) = .ok w by simp [eval, hw])
    simp only [execS] at hexec
    split at hexec
    · rename_i i hi
      cases hexec
      rw [hi] at hrem
      refine sim_same fr f hfit.1 u U0 lets cur _ L hinv _ _ ?_ (hfr.known hrem) rfl (by simp)
        (set_frame cur f _) hfo
      simp [List.getD_eq_getElem?_getD, hfl, Same]
    · rename_i hi
      cases hexec
      rw [hi] at hrem
      exact sim_same fr f hfit.1 u U0 lets cur _ L hinv _ _ hsame (hfr.known hrem) rfl rfl
        (fun _ _ => rfl) hfo
  | add l p =>
    simp only [plainFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
    obtain ⟨⟨hf, hl⟩, hp⟩ := hfit
    obtain ⟨field, ent, hrl, hcl, hent, -⟩ := hfr.owned l hl
    rw [hcl] at hf
    simp only [execS] at hexec
    split at hexec
    · cases hexec
    · cases hexec
      rw [setList_of hrl] at hfo ⊢
      have hfl : field < cur.fields.length := by rw [hinv.flen]; exact hf
      simp only [stepR, Ctx.before, hcl]
      refine sim_known fr hfr field hf u U0 lets cur _ L hinv _ (hfr.known ?_) rfl (by simp)
        (set_frame cur field _) hfo
      have hb := hfr.evalBefore fr.P0 L (fun _ _ h => h) field hf
      have ha : eval fr.call fr.P0 L (.param (1 + p)) = .ok (Run.arg (fr.args ++ fr.F) p) := by
        simp [eval, hfr.arg p hp]
      unfold eval
      rw [hb, ha]
      simp [entities_of hrl, List.getD_eq_getElem?_getD, hfl, bind, Except.bind, pure, Except.pure]
  | drop l k g del rules =>
    simp only [plainFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
    obtain ⟨⟨hf, hl⟩, hk⟩ := hfit
    obtain ⟨field, ent, hrl, hcl, hent, hce⟩ := hfr.owned l hl
    rw [hcl] at hf
    simp only [execS] at hexec
    rw [hent] at hexec
    split at hexec
    · cases hexec
    · rename_i i hfind
      split at hexec
      · cases hexec
        rw [setList_of hrl] at hfo ⊢
        have hfl : field < cur.fields.length := by rw [hinv.flen]; exact hf
        have hb : eval fr.call fr.P0 L (fr.c.before l) = .ok (fr.a.fields.getD field .none) := by
          unfold Ctx.before
          rw [hcl]
          exact hfr.evalBefore fr.P0 L (fun _ _ h => h) field hf
        have hp := byPos_eval (S := []) (hfr.reads hinv next hnext hF) hb (entities_of hrl fr.a).symm
          ent k i hk hfind
        simp only [stepR, hcl, hce]
        refine sim_ifT fr _ _ _ u U0 L lets _ (hfr.known (byFound_eval hp)) ?_
        refine sim_known fr hfr field hf u U0 lets cur _ L hinv _ (hfr.known ?_) rfl (by simp)
          (set_frame cur field _) hfo
        have hp' : eval fr.call fr.P0 L (byPos ent (fr.c.before l) k 0) = .ok (.int (i : Int)) := hp
        generalize byPos ent (fr.c.before l) k 0 = pos at hp'
        simp only [eval, hb, hp', ok_bind, entities_of hrl, Int.toNat_natCast]
        simp [List.getD_eq_getElem?_getD, hfl, pure, Except.pure]
      · cases hexec
  | atMove l k d ss t fill =>
    exact sim_atStep fr hfr _ next u U0 hU0 lets cur cur' L hfit hnext hF hexec hinv hfo (l := l) (k := k) (e := .move d ss t fill) rfl rfl
  | atSet l k f v =>
    exact sim_atStep fr hfr _ next u U0 hU0 lets cur cur' L hfit hnext hF hexec hinv hfo (l := l) (k := k) (e := .set f v) rfl rfl
  | forEach l body =>
    exact sim_forEach fr hfr l [] body next u U0 hU0 lets cur cur' L hfit hnext hF hexec hinv
      (fun q s hs k e l' hk he => by simp [eachAt] at he)
  | atE l k c =>
    exact sim_atStep fr hfr _ next u U0 hU0 lets cur cur' L hfit hnext hF hexec hinv hfo (l := l) (k := k) (e := c) rfl rfl
  | ite c thn els => simp [plainFits] at hfit
  | fail name payload => simp [plainFits] at hfit

/-! ## Bodies -/

theorem execSs_append (r : RAggregate) (a : AggVal) (args : List Value) :
    ∀ (xs ys : List RStmt) (cur cur' : AggVal), execSs r a args (xs ++ ys) cur = .ok cur' →
      ∃ mid, execSs r a args xs cur = .ok mid ∧ execSs r a args ys mid = .ok cur'
  | [], ys, cur, cur', h => ⟨cur, by simp [execSs], by simpa using h⟩
  | x :: xs, ys, cur, cur', h => by
    simp only [List.cons_append, execSs] at h ⊢
    cases hx : execS r a args x cur with
    | error f => simp [hx] at h
    | ok next =>
      simp only [hx] at h ⊢
      exact execSs_append r a args xs ys next cur' h

theorem runS_if (evalI : List Value → List Value → Expr → Option Value) (P L : List Value)
    (e : Expr) (T F : List SStmt) (b : Bool) (h : evalI P L e = some (.bool b)) :
    runSs evalI P L [.ifS e T F] = runSs evalI P L (if b then T else F) := by
  cases b
  · show runSs evalI P L [.ifS e T F] = runSs evalI P L F
    simp only [runSs, runS, h]
    cases runSs evalI P L F <;> rfl
  · show runSs evalI P L [.ifS e T F] = runSs evalI P L T
    simp only [runSs, runS, h]
    cases runSs evalI P L T <;> rfl

/-- One after the other. -/
theorem SimR.seq {fr : Frame} {u : List (Option Nat)} {U0 L lets1 lets2 : List Value}
    {cur1 cur2 : AggVal} {o1 : List SStmt × List (Option Nat)}
    (hU0 : U0.length = u.length)
    (h1 : SimR fr o1 u U0 L lets1 cur1)
    (o2 : List (Option Nat) → List SStmt × List (Option Nat))
    (h2 : ∀ (U0' L1 : List Value), U0'.length = o1.2.length → Inv fr lets1 cur1 L1 →
      SimR fr (o2 o1.2) o1.2 U0' L1 lets2 cur2) :
    SimR fr (o1.1 ++ (o2 o1.2).1, (o2 o1.2).2) u U0 L lets2 cur2 := by
  obtain ⟨ks1, U1, L1, hk1, hkinds1, hrun1, hinv1⟩ := h1
  have hlen : (U0 ++ U1).length = o1.2.length := by
    rw [hk1]; simp [hU0, hkinds1.length]
  obtain ⟨ks2, U1', L2, hk2, hkinds2, hrun2, hinv2⟩ := h2 (U0 ++ U1) L1 hlen hinv1
  refine ⟨ks1 ++ ks2, U1 ++ U1', L2, by rw [hk2, hk1, List.append_assoc],
    hkinds1.append hkinds2, ?_, hinv2⟩
  intro U2
  have a1 := hrun1 (U1' ++ U2)
  have a2 := hrun2 U2
  simp only [List.append_assoc] at a1 a2 ⊢
  rw [runSs_append, a1]
  exact a2

/-! ## The values of a `for each` (§7.12.13) -/

theorem slotsFit_mono (c : Ctx) : ∀ (vals : List (Nat × Expr)) (next next' : Nat),
    slotsFit c vals next = some next' → next ≤ next'
  | [], next, next', h => by simp only [slotsFit, Option.some.injEq] at h; omega
  | (k, _) :: rest, next, next', h => by
    simp only [slotsFit] at h
    split at h
    · rename_i hk
      have := slotsFit_mono c rest (k + 1) next' h; omega
    · cases h

theorem slotsFit_le (c : Ctx) : ∀ (vals : List (Nat × Expr)) (next next' : Nat),
    slotsFit c vals next = some next' → next ≤ c.ok → next' ≤ c.ok
  | [], next, next', h, hn => by simp only [slotsFit, Option.some.injEq] at h; omega
  | (k, _) :: rest, next, next', h, _ => by
    simp only [slotsFit] at h
    split at h
    · rename_i hk
      exact slotsFit_le c rest (k + 1) next' h (by omega)
    · cases h

/-- What `workEach` leaves: the slots it sets are from `next` on, below
`next'`, and each holds its value for every entity, worked out on let
slots that it keeps. -/
theorem workEach_spec (c : Ctx) (call : Nat → List Value → Except Failure Value)
    (P vs : List Value) :
    ∀ (vals : List (Nat × Expr)) (next next' : Nat) (lets lets' : List Value),
      slotsFit c vals next = some next' → lets.length ≤ next →
      workEach call P vs lets vals = .ok lets' →
      lets'.length ≤ next' ∧ Holds lets lets' ∧
      (∀ j, j < next → lets'.getD j .none = lets.getD j .none) ∧
      ∀ k e, (k, e) ∈ vals → k < next' ∧ ∃ lk xs, lk.length ≤ k ∧ Holds lk lets' ∧
        vs.mapM (fun w => eval call (w :: P) lk e) = .ok xs ∧ lets'.getD k .none = .list xs
  | [], next, next', lets, lets', h, hlen, hw => by
    simp only [slotsFit, Option.some.injEq] at h
    simp only [workEach, Except.ok.injEq] at hw
    subst h hw
    exact ⟨hlen, Holds.refl _, fun _ _ => rfl, fun _ _ he => by simp at he⟩
  | (k, e) :: rest, next, next', lets, lets', h, hlen, hw => by
    simp only [slotsFit] at h
    split at h
    · rename_i hk
      simp only [workEach] at hw
      obtain ⟨xs, hxs, hw⟩ := bind_ok hw
      have hl1 : (setSlot lets k (.list xs)).length ≤ k + 1 := by
        unfold setSlot; rw [if_neg (by omega)]; simp; omega
      obtain ⟨hlen', hhold, hframe, hmem⟩ :=
        workEach_spec c call P vs rest (k + 1) next' _ lets' h hl1 hw
      have hk' := slotsFit_mono c rest (k + 1) next' h
      have hset : Holds lets (setSlot lets k (.list xs)) := Holds.setSlot lets k _ (by omega)
      refine ⟨hlen', hset.trans hhold, ?_, ?_⟩
      · intro j hj
        rw [hframe j (by omega), setSlot_getD, if_neg (by omega)]
      · intro k' e' hm
        rcases List.mem_cons.mp hm with he | he
        · simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨by omega, lets, xs, by omega, hset.trans hhold, hxs, ?_⟩
          rw [hframe k' (by omega), setSlot_getD, if_pos rfl]
        · exact hmem k' e' he
    · cases h

mutual
/-- The let slots are numbered upwards. -/
theorem fits_mono (c : Ctx) : ∀ (s : DStmt) (next next' : Nat), fits c s next = some next' →
    next ≤ next'
  | .plain s, next, next', h => by
    simp only [fits] at h
    split at h
    · cases h; exact Nat.le_refl _
    · cases h
  | .letS k e, next, next', h => by
    simp only [fits] at h
    split at h
    · cases h; omega
    · cases h
  | .ite _ thn els, next, next', h => by
    simp only [fits] at h
    split at h
    · rename_i n1 h1
      exact Nat.le_trans (allFit_mono c thn next n1 h1) (allFit_mono c els n1 next' h)
    · cases h
  | .forEachD l vals body, next, next', h => by
    simp only [fits] at h
    split at h
    · rename_i n1 h1
      split at h
      · cases h; exact slotsFit_mono c vals next _ h1
      · cases h
    · cases h

theorem allFit_mono (c : Ctx) : ∀ (ds : List DStmt) (next next' : Nat),
    allFit c ds next = some next' → next ≤ next'
  | [], next, next', h => by simp only [allFit, Option.some.injEq] at h; omega
  | s :: rest, next, next', h => by
    simp only [allFit] at h
    split at h
    · rename_i n1 h1
      exact Nat.le_trans (fits_mono c s next n1 h1) (allFit_mono c rest n1 next' h)
    · cases h
end

theorem workEach_frame (c : Ctx) (call : Nat → List Value → Except Failure Value)
    (P vs : List Value) :
    ∀ (vals : List (Nat × Expr)) (next next' : Nat) (lets lets' : List Value),
      slotsFit c vals next = some next' → workEach call P vs lets vals = .ok lets' →
      ∀ j, j < next → lets'.getD j .none = lets.getD j .none
  | [], next, next', lets, lets', _, hw => by
    simp only [workEach, Except.ok.injEq] at hw
    subst hw; intro _ _; rfl
  | (k, e) :: rest, next, next', lets, lets', h, hw => by
    simp only [slotsFit] at h
    split at h
    · rename_i hk
      simp only [workEach] at hw
      obtain ⟨xs, _, hw⟩ := bind_ok hw
      intro j hj
      rw [workEach_frame c call P vs rest (k + 1) next' _ lets' h hw j (by omega), setSlot_getD,
        if_neg (by omega)]
    · cases h

mutual
/-- The let slots set so far are below `next`. -/
theorem work_len (c : Ctx) (call : Nat → List Value → Except Failure Value) (P : List Value)
    (r : RAggregate) (a : AggVal) :
    ∀ (s : DStmt) (next next' : Nat) (lets lets' : List Value) (rs : List RStmt),
      fits c s next = some next' → lets.length ≤ next → work call P r a lets s = .ok (lets', rs) →
      lets'.length ≤ next'
  | .plain _, next, next', lets, lets', rs, hfit, hlen, h => by
    simp only [fits] at hfit
    split at hfit
    · simp only [Option.some.injEq] at hfit
      simp only [work, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      omega
    · cases hfit
  | .letS k e, next, next', lets, lets', rs, hfit, hlen, h => by
    simp only [fits] at hfit
    split at hfit
    · rename_i hk
      simp only [Option.some.injEq] at hfit
      simp only [work] at h
      obtain ⟨v, _, h⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      unfold setSlot; rw [if_neg (by omega)]; simp; omega
    · cases hfit
  | .ite cond thn els, next, next', lets, lets', rs, hfit, hlen, h => by
    simp only [fits] at hfit
    split at hfit
    · rename_i n1 h1
      have hm1 := allFit_mono c thn next n1 h1
      have hm2 := allFit_mono c els n1 next' hfit
      simp only [work] at h
      split at h
      · cases h
      split at h
      · obtain ⟨res, ht, h⟩ := bind_ok h
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        have := workAll_len c call P r a thn next n1 lets res.1 res.2 h1 hlen ht
        omega
      · obtain ⟨res, ht, h⟩ := bind_ok h
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact workAll_len c call P r a els n1 next' lets res.1 res.2 hfit (by omega) ht
    · cases hfit
  | .forEachD l vals body, next, next', lets, lets', rs, hfit, hlen, h => by
    simp only [fits] at hfit
    split at hfit
    · rename_i n1 h1
      split at hfit
      · simp only [Option.some.injEq] at hfit
        subst hfit
        simp only [work] at h
        obtain ⟨l1, he, h⟩ := bind_ok h
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact (workEach_spec c call P _ vals next n1 lets l1 h1 hlen he).1
      · cases hfit
    · cases hfit

theorem workAll_len (c : Ctx) (call : Nat → List Value → Except Failure Value)
    (P : List Value) (r : RAggregate) (a : AggVal) :
    ∀ (ds : List DStmt) (next next' : Nat) (lets lets' : List Value) (rs : List RStmt),
      allFit c ds next = some next' → lets.length ≤ next →
      workAll call P r a lets ds = .ok (lets', rs) → lets'.length ≤ next'
  | [], next, next', lets, lets', rs, hfit, hlen, h => by
    simp only [allFit, Option.some.injEq] at hfit
    simp only [workAll, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    omega
  | s :: rest, next, next', lets, lets', rs, hfit, hlen, h => by
    simp only [allFit] at hfit
    split at hfit
    · rename_i n1 h1
      simp only [workAll] at h
      obtain ⟨res, hs, h⟩ := bind_ok h
      obtain ⟨res2, hr, h⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact workAll_len c call P r a rest n1 next' res.1 res2.1 res2.2 hfit
        (work_len c call P r a s next n1 lets res.1 res.2 h1 hlen hs) hr
    · cases hfit
end

/-! ## Unknown parameters -/

theorem stepR_ext (c : Ctx) (s : RStmt) (u : List (Option Nat)) :
    ∃ ks, (stepR c s u).2 = u ++ ks := by
  cases s with
  | set f v => cases v <;> simp [stepR, Ctx.unknownField]
  | atMove l k d ss t fill =>
    simp only [stepR, Ctx.atStep]; split <;> simp [Ctx.unknownField]
  | atSet l k f v =>
    simp only [stepR, Ctx.atStep]; split <;> simp [Ctx.unknownField]
  | atE l k e =>
    simp only [stepR, Ctx.atStep]; split <;> simp [Ctx.unknownField]
  | forEach l body =>
    simp only [stepR, Ctx.forEachStep]; split <;> simp [Ctx.unknownField]
  | _ => simp [stepR, Ctx.unknownField]

theorem cond_ext (c : Ctx) (cond : LExpr) (u : List (Option Nat)) :
    ∃ ks, (c.cond cond u).2 = u ++ ks := by
  unfold Ctx.cond
  dsimp only
  split <;> simp


mutual
theorem stepD_ext (c : Ctx) : ∀ (s : DStmt) (u : List (Option Nat)),
    ∃ ks, (stepD c s u).2 = u ++ ks
  | .plain s, u => stepR_ext c s u
  | .letS _ _, u => ⟨[], by simp [stepD]⟩
  | .ite cond thn els, u => by
    obtain ⟨k1, h1⟩ := cond_ext c cond u
    obtain ⟨k2, h2⟩ := stepDs_ext c thn (c.cond cond u).2
    obtain ⟨k3, h3⟩ := stepDs_ext c els (stepDs c thn (c.cond cond u).2).2
    have e : (stepD c (.ite cond thn els) u).2 =
        (stepDs c els (stepDs c thn (c.cond cond u).2).2).2 := by simp [stepD]
    exact ⟨k1 ++ k2 ++ k3, by rw [e, h3, h2, h1]; simp⟩
  | .forEachD l vals body, u => by
    simp only [stepD, Ctx.forEachStep]; split <;> simp [Ctx.unknownField]

theorem stepDs_ext (c : Ctx) : ∀ (ds : List DStmt) (u : List (Option Nat)),
    ∃ ks, (stepDs c ds u).2 = u ++ ks
  | [], u => ⟨[], by simp [stepDs]⟩
  | s :: rest, u => by
    obtain ⟨k1, h1⟩ := stepD_ext c s u
    obtain ⟨k2, h2⟩ := stepDs_ext c rest (stepD c s u).2
    have e : (stepDs c (s :: rest) u).2 = (stepDs c rest (stepD c s u).2).2 := by simp [stepDs]
    exact ⟨k1 ++ k2, by rw [e, h2, h1]; simp⟩
end

/-- Values of any kinds exist: the fields before the step, and `false`. -/
theorem kinds_exist (FO : Nat → Value → Prop) (a : AggVal)
    (foa : ∀ f, FO f (a.fields.getD f .none)) :
    ∀ ks : List (Option Nat), ∃ vs, Kinds FO ks vs
  | [] => ⟨[], .nil⟩
  | k :: ks => by
    obtain ⟨vs, h⟩ := kinds_exist FO a foa ks
    cases k with
    | none => exact ⟨.bool false :: vs, .cons ⟨false, rfl⟩ h⟩
    | some f => exact ⟨a.fields.getD f .none :: vs, .cons (foa f) h⟩

theorem stepDs_cons (c : Ctx) (s : DStmt) (rest : List DStmt) (u : List (Option Nat)) :
    stepDs c (s :: rest) u =
      ((stepD c s u).1 ++ (stepDs c rest (stepD c s u).2).1, (stepDs c rest (stepD c s u).2).2) := by
  simp [stepDs]

theorem execSs_one (r : RAggregate) (a : AggVal) (args : List Value) (x : RStmt) (cur : AggVal) :
    execSs r a args [x] cur = execS r a args x cur := by
  simp only [execSs]
  cases execS r a args x cur <;> rfl

/-- Every unknown `Bool` of a test over an owned list is a `Bool`. -/
theorem kinds_quants (FO : Nat → Value → Prop) (r : RAggregate) (a : AggVal) :
    ∀ qs : List LExpr, Kinds FO (qs.map fun _ => none) (qs.map fun q => .bool (evalOn r a none q))
  | [] => .nil
  | _ :: qs => .cons ⟨_, rfl⟩ (kinds_quants FO r a qs)

/-- A condition of an `if`, as the step reads it: an expression with the
condition's value, after one unknown `Bool` per test over an owned list,
or after one unknown parameter for the whole condition. -/
theorem cond_eval (fr : Frame) (hfr : fr.Ok) (cond : LExpr) (u : List (Option Nat))
    (U0 L lets : List Value) (hU0 : U0.length = u.length) (hset : valuesSet lets cond = true)
    (hlets : ∀ (k : Nat) (w : Value), lets[k]? = some w → L[k]? = some w) :
    ∃ ks Ve, (fr.c.cond cond u).2 = u ++ ks ∧ Kinds fr.FO ks Ve ∧
      ∀ U2, fr.evalI (fr.P0 ++ (U0 ++ Ve ++ U2)) L (fr.c.cond cond u).1 =
        some (.bool (evalOn fr.r fr.a none (cond.fill (valueOf lets)))) := by
  unfold Ctx.cond
  dsimp only
  split
  · rename_i e he
    split at he
    · rename_i hc
      let Ve := cond.quants.map fun q => Value.bool (evalOn fr.r fr.a none q)
      refine ⟨cond.quants.map fun _ => none, Ve, by simp, kinds_quants _ _ _ _, ?_⟩
      intro U2
      apply hfr.agrees.same
      apply topTest_eval fr.call _ L fr.r fr.a fr.c.dims 0 fr.c.tag _ (fun _ _ => rfl) _ _
        (quantParam cond.quants (fr.c.tags + fr.c.dims + u.length)) _
        (fun al l d ss => by simp [quantParam, sub_not_quants]) cond e hc
        (valuesSet_read cond lets L hset hlets) he
      · intro d hd
        simp [Ctx.tag, eval, prefix_get _ _ _ _ (hfr.tagv d hd)]
      · apply quantParam_eval
        intro i q hq
        have hlt : i < Ve.length := by
          simpa [Ve] using (List.getElem?_eq_some_iff.mp hq).1
        rw [unknown_get' _ _ _ _ _ _ i hfr.plen hU0 hlt]
        simp [Ve, hq]
    · cases he
  · refine ⟨[none], [.bool (evalOn fr.r fr.a none (cond.fill (valueOf lets)))], by simp,
      .cons ⟨_, rfl⟩ .nil, ?_⟩
    intro U2
    apply hfr.param
    show (fr.P0 ++ _)[fr.c.tags + fr.c.dims + u.length]? = _
    rw [unknown_get _ _ _ _ _ _ hfr.plen hU0]
    simp

/-- The let slots the run reads are the step's. -/
theorem Inv.lets {fr : Frame} {lets : List Value} {cur : AggVal} {L : List Value}
    (h : Inv fr lets cur L) : ∀ (k : Nat) (w : Value), lets[k]? = some w → L[k]? = some w := by
  intro k w hk
  have hlt : k < lets.length := by
    cases Nat.lt_or_ge k lets.length with
    | inl h' => exact h'
    | inr h' => simp [List.getElem?_eq_none h'] at hk
  rw [h.sync k (by have := h.letsLen; omega)]
  simp [List.getD_eq_getElem?_getD, hk]

/-- What the run works out, the step works out. -/
theorem Frame.Ok.value {fr : Frame} (hfr : fr.Ok) {lets : List Value} {cur : AggVal}
    {L : List Value} (hinv : Inv fr lets cur L) (e : Expr) (v : Value)
    (h : eval fr.call fr.PW lets e = .ok v) (U : List Value) :
    fr.evalI (fr.P0 ++ U) L e = some v := by
  obtain ⟨more, hmore⟩ := hfr.pw
  have := hfr.agrees fr.PW lets e v (more ++ U) L h hinv.lets
  simpa [hmore, List.append_assoc] using this

/-- The values of a `for each` and their statements in the step. -/
theorem sim_lets (fr : Frame) (hfr : fr.Ok) (l : Nat) (hl : l < fr.c.lists.length)
    (hf : fr.c.lists.getD l 0 < fr.c.fields.length) (cur : AggVal) :
    ∀ (vals : List (Nat × Expr)) (next next' : Nat) (lets lets' L : List Value),
      slotsFit fr.c vals next = some next' → lets.length ≤ next →
      workEach fr.call fr.PW (fr.r.entities fr.a l) lets vals = .ok lets' →
      Inv fr lets cur L →
      ∃ L', (∀ U, runSs fr.evalI (fr.P0 ++ U) L (fr.c.eachLets l vals) = some L') ∧
        Inv fr lets' cur L'
  | [], next, next', lets, lets', L, _, _, hw, hinv => by
    simp only [workEach, Except.ok.injEq] at hw
    subst hw
    exact ⟨L, fun _ => by simp [Ctx.eachLets, runSs], hinv⟩
  | (k, e) :: rest, next, next', lets, lets', L, h, hlen, hw, hinv => by
    simp only [slotsFit] at h
    split at h
    · rename_i hk
      simp only [workEach] at hw
      obtain ⟨xs, hxs, hw⟩ := bind_ok hw
      have hl1 : (setSlot lets k (.list xs)).length ≤ k + 1 := by
        unfold setSlot; rw [if_neg (by omega)]; simp; omega
      obtain ⟨field, ent, hrl, hcl, _, _, _⟩ := hfr.owned l hl
      rw [hcl] at hf
      have hev : ∀ U, fr.evalI (fr.P0 ++ U) L (.listMap (fr.c.before l) e) = some (.list xs) := by
        intro U
        apply hfr.agrees.same
        have hb := hfr.evalBefore (fr.P0 ++ U) L (fun i v h => prefix_get _ _ _ _ h) field hf
        obtain ⟨more, hmore⟩ := hfr.pw
        have hmap : (fr.r.entities fr.a l).mapM (fun w => eval fr.call (w :: (fr.P0 ++ U)) L e) =
            .ok xs := by
          apply mapM_mono _ _ _ xs hxs
          intro w y _ hy
          apply eval_mono fr.call e _ _ lets L y _ hinv.lets hy
          rw [hmore, List.append_assoc]
          exact (Holds.prefix fr.PW (more ++ U)).cons w
        rw [entities_of hrl] at hmap
        unfold Ctx.before
        rw [hcl]
        unfold eval
        rw [hb]
        simp only [bind, Except.bind, hmap, pure, Except.pure]
      obtain ⟨L', hrun, hinv'⟩ := sim_lets fr hfr l hl (by rw [hcl]; exact hf) cur rest (k + 1)
        next' _ lets' _ h hl1 hw (hinv.setLet k (.list xs) hk.2)
      refine ⟨L', fun U => ?_, hinv'⟩
      simp only [Ctx.eachLets, List.map_cons]
      rw [runSs_let _ _ _ _ _ _ _ (hev U)]
      exact hrun U
    · cases h


/-! ## What a body works out -/

mutual
/-- A member sets only let slots from `next` on. -/
theorem work_frame (c : Ctx) (call : Nat → List Value → Except Failure Value) (P : List Value)
    (r : RAggregate) (a : AggVal) :
    ∀ (s : DStmt) (next next' : Nat) (lets lets' : List Value) (rs : List RStmt),
      fits c s next = some next' → work call P r a lets s = .ok (lets', rs) →
      ∀ j, j < next → lets'.getD j .none = lets.getD j .none
  | .plain _, next, next', lets, lets', rs, _, h => by
    simp only [work, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    intro j _; rfl
  | .letS k e, next, next', lets, lets', rs, hfit, h => by
    simp only [fits] at hfit
    split at hfit
    · rename_i hk
      simp only [work] at h
      cases he : eval call P lets e with
      | error f => simp [he, bind, Except.bind] at h
      | ok v =>
        simp only [he, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        intro j hj
        rw [setSlot_getD]
        have : j ≠ k := by omega
        simp [this]
    · cases hfit
  | .ite cond thn els, next, next', lets, lets', rs, hfit, h => by
    simp only [fits] at hfit
    split at hfit
    · rename_i n1 h1
      simp only [work] at h
      split at h
      · cases h
      split at h
      · cases ht : workAll call P r a lets thn with
        | error f => simp [ht, bind, Except.bind] at h
        | ok res =>
          obtain ⟨l1, t⟩ := res
          simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          exact workAll_frame c call P r a thn next n1 lets l1 t h1 ht
      · cases ht : workAll call P r a lets els with
        | error f => simp [ht, bind, Except.bind] at h
        | ok res =>
          obtain ⟨l1, t⟩ := res
          simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          intro j hj
          exact workAll_frame c call P r a els n1 next' lets l1 t hfit ht j
            (Nat.lt_of_lt_of_le hj (allFit_mono c thn next n1 h1))
    · cases hfit
  | .forEachD l vals body, next, next', lets, lets', rs, hfit, h => by
    simp only [fits] at hfit
    split at hfit
    · rename_i n1 h1
      simp only [work] at h
      obtain ⟨l1, he, h⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact workEach_frame c call P _ vals next n1 lets l1 h1 he
    · cases hfit

theorem workAll_frame (c : Ctx) (call : Nat → List Value → Except Failure Value)
    (P : List Value) (r : RAggregate) (a : AggVal) :
    ∀ (ds : List DStmt) (next next' : Nat) (lets lets' : List Value) (rs : List RStmt),
      allFit c ds next = some next' → workAll call P r a lets ds = .ok (lets', rs) →
      ∀ j, j < next → lets'.getD j .none = lets.getD j .none
  | [], next, next', lets, lets', rs, _, h => by
    simp only [workAll, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    intro j _; rfl
  | s :: rest, next, next', lets, lets', rs, hfit, h => by
    simp only [allFit] at hfit
    split at hfit
    · rename_i n1 h1
      simp only [workAll] at h
      cases hs : work call P r a lets s with
      | error f => simp [hs, bind, Except.bind] at h
      | ok res =>
        obtain ⟨l1, here⟩ := res
        simp only [hs, bind, Except.bind] at h
        cases hr : workAll call P r a l1 rest with
        | error f => simp [hr] at h
        | ok res2 =>
          obtain ⟨l2, more⟩ := res2
          simp only [hr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          intro j hj
          rw [workAll_frame c call P r a rest n1 next' l1 l2 more hfit hr j
            (Nat.lt_of_lt_of_le hj (fits_mono c s next n1 h1))]
          exact work_frame c call P r a s next n1 lets l1 here h1 hs j hj
    · cases hfit
end

theorem stepD_ite (c : Ctx) (cond : LExpr) (thn els : List DStmt) (u : List (Option Nat)) :
    stepD c (.ite cond thn els) u =
      ([.ifS (c.cond cond u).1 (stepDs c thn (c.cond cond u).2).1
          (stepDs c els (stepDs c thn (c.cond cond u).2).2).1],
        (stepDs c els (stepDs c thn (c.cond cond u).2).2).2) := by
  simp [stepD]

/-- An `if` of the step: the branch the run takes is the one the
statements take; the unknown parameters of the other are any values. -/
theorem sim_if (fr : Frame) (hfr : fr.Ok) (e : Expr) (u u1 ks0 : List (Option Nat))
    (U0 Ve L lets' : List Value) (cur' : AggVal) (hU0 : U0.length = u.length)
    (hu1 : u1 = u ++ ks0) (hK0 : Kinds fr.FO ks0 Ve) (b : Bool)
    (heval : ∀ U2, fr.evalI (fr.P0 ++ (U0 ++ Ve ++ U2)) L e = some (.bool b))
    (thn els : List DStmt)
    (hT : b = true → ∀ U0', U0'.length = u1.length →
      SimR fr (stepDs fr.c thn u1) u1 U0' L lets' cur')
    (hE : b = false → ∀ U0', U0'.length = (stepDs fr.c thn u1).2.length →
      SimR fr (stepDs fr.c els (stepDs fr.c thn u1).2) (stepDs fr.c thn u1).2 U0' L lets' cur') :
    SimR fr ([.ifS e (stepDs fr.c thn u1).1 (stepDs fr.c els (stepDs fr.c thn u1).2).1],
      (stepDs fr.c els (stepDs fr.c thn u1).2).2) u U0 L lets' cur' := by
  have hlen0 : (U0 ++ Ve).length = u1.length := by simp [hu1, hU0, hK0.length]
  cases b with
  | true =>
    obtain ⟨ks1, U1, L', hk1, hK1, hrun1, hinv1⟩ := hT rfl (U0 ++ Ve) hlen0
    obtain ⟨ks2, hk2⟩ := stepDs_ext fr.c els (stepDs fr.c thn u1).2
    obtain ⟨V2, hV2⟩ := kinds_exist fr.FO fr.a hfr.foa ks2
    refine ⟨ks0 ++ ks1 ++ ks2, Ve ++ U1 ++ V2, L', ?_, (hK0.append hK1).append hV2, ?_, hinv1⟩
    · simp only at hk1 ⊢
      rw [hk2, hk1, hu1]; simp
    · intro U2
      have h := heval (U1 ++ V2 ++ U2)
      have r1 := hrun1 (V2 ++ U2)
      simp only [List.append_assoc] at h r1 ⊢
      rw [runS_if _ _ _ _ _ _ true h]
      simpa using r1
  | false =>
    obtain ⟨ks1, hk1⟩ := stepDs_ext fr.c thn u1
    obtain ⟨V1, hV1⟩ := kinds_exist fr.FO fr.a hfr.foa ks1
    have hlen1 : (U0 ++ Ve ++ V1).length = (stepDs fr.c thn u1).2.length := by
      rw [hk1]; simp [hu1, hU0, hK0.length, hV1.length]
    obtain ⟨ks2, U2', L', hk2, hK2, hrun2, hinv2⟩ := hE rfl (U0 ++ Ve ++ V1) hlen1
    refine ⟨ks0 ++ ks1 ++ ks2, Ve ++ V1 ++ U2', L', ?_, (hK0.append hV1).append hK2, ?_, hinv2⟩
    · simp only at hk2 ⊢
      rw [hk2, hk1, hu1]; simp
    · intro U2
      have h := heval (V1 ++ U2' ++ U2)
      have r2 := hrun2 U2
      simp only [List.append_assoc] at h r2 ⊢
      rw [runS_if _ _ _ _ _ _ false h]
      simpa using r2

mutual
/-- **A member of an action's body and its statements in the step.** -/
theorem sim_D (fr : Frame) (hfr : fr.Ok) :
    ∀ (s : DStmt) (next next' : Nat) (u : List (Option Nat)) (U0 lets lets' : List Value)
      (rs : List RStmt) (cur cur' : AggVal) (L : List Value),
      U0.length = u.length → fits fr.c s next = some next' → next' ≤ fr.c.ok →
      work fr.call fr.PW fr.r fr.a lets s = .ok (lets', rs) →
      (∀ j, j < next' → fr.F.getD j .none = lets'.getD j .none) →
      execSs fr.r fr.a (fr.args ++ fr.F) rs cur = .ok cur' →
      Inv fr lets cur L → lets.length ≤ next →
      SimR fr (stepD fr.c s u) u U0 L lets' cur'
  | .plain s0, next, next', u, U0, lets, lets', rs, cur, cur', L, hU0, hfit, hok, hw, hF, hx,
      hinv, hll => by
    simp only [fits] at hfit
    split at hfit
    · rename_i hp
      simp only [Option.some.injEq] at hfit
      subst hfit
      simp only [work, Except.ok.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      rw [execSs_one] at hx
      rw [← plainFits_fillValues _ _ (valueOf lets)] at hp
      have := sim_R fr hfr _ next u U0 hU0 lets cur cur' L hp hok hF hx hinv
      simpa only [stepD, stepR_fillValues] using this
    · cases hfit
  | .letS k e, next, next', u, U0, lets, lets', rs, cur, cur', L, hU0, hfit, hok, hw, hF, hx,
      hinv, hll => by
    simp only [fits] at hfit
    split at hfit
    · rename_i hk
      simp only [work] at hw
      cases he : eval fr.call fr.PW lets e with
      | error f => simp [he, bind, Except.bind] at hw
      | ok v =>
        simp only [he, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        simp only [execSs, Except.ok.injEq] at hx
        subst hx
        refine ⟨[], [], setSlot L k v, by simp [stepD], .nil, ?_, hinv.setLet k v hk.2⟩
        intro U2
        show runSs fr.evalI _ L [.letS k e] = _
        rw [runSs_let _ _ _ _ _ _ _ (hfr.value hinv e v he _)]
        rfl
    · cases hfit
  | .ite cond thn els, next, next', u, U0, lets, lets', rs, cur, cur', L, hU0, hfit, hok, hw,
      hF, hx, hinv, hll => by
    simp only [fits] at hfit
    split at hfit
    · rename_i n1 h1
      have hn1 := allFit_mono fr.c els n1 next' hfit
      simp only [work] at hw
      split at hw
      · cases hw
      rename_i hset
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hset
      obtain ⟨ks0, Ve, hu1, hK0, heval⟩ := cond_eval fr hfr cond u U0 L lets hU0 hset hinv.lets
      rw [stepD_ite]
      apply sim_if fr hfr _ u _ ks0 U0 Ve L lets' cur' hU0 hu1 hK0 _ heval thn els
      · intro hb U0' hlen
        rw [if_pos hb] at hw
        cases ht : workAll fr.call fr.PW fr.r fr.a lets thn with
        | error f => simp [ht, bind, Except.bind] at hw
        | ok res =>
          obtain ⟨l1, t⟩ := res
          simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          rw [execSs_one] at hx
          simp only [execS, hb, ↓reduceIte] at hx
          exact sim_Ds fr hfr thn next n1 _ U0' lets l1 t cur cur' L hlen h1 (by omega) ht
            (fun j hj => hF j (by omega)) hx hinv hll
      · intro hb U0' hlen
        rw [if_neg (by simp [hb])] at hw
        cases ht : workAll fr.call fr.PW fr.r fr.a lets els with
        | error f => simp [ht, bind, Except.bind] at hw
        | ok res =>
          obtain ⟨l1, t⟩ := res
          simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          rw [execSs_one] at hx
          simp only [execS, hb, Bool.false_eq_true, ↓reduceIte] at hx
          exact sim_Ds fr hfr els n1 next' _ U0' lets l1 t cur cur' L hlen hfit hok ht hF hx hinv
            (by have := allFit_mono fr.c thn next n1 h1; omega)
    · cases hfit
  | .forEachD l vals body, next, next', u, U0, lets, lets', rs, cur, cur', L, hU0, hfit, hok,
      hw, hF, hx, hinv, hll => by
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
        have hp' := hp
        simp only [plainFits, Bool.and_eq_true, decide_eq_true_eq] at hp'
        obtain ⟨⟨⟨hf, hl⟩, _⟩, _⟩ := hp'
        obtain ⟨_, _, _, hmem⟩ := workEach_spec fr.c fr.call fr.PW _ vals next _ lets l1 h1
          hll he
        obtain ⟨L1, hrun, hinv1⟩ := sim_lets fr hfr l hl hf cur vals next _ lets l1 L h1 hll he
          hinv
        show SimR fr (fr.c.eachLets l vals ++ (fr.c.forEachStep l vals body u).1,
          (fr.c.forEachStep l vals body u).2) u U0 L l1 cur'
        apply SimR.seq (o1 := (fr.c.eachLets l vals, u)) hU0
          ⟨[], [], L1, by simp, .nil, fun U2 => by simpa using hrun (U0 ++ U2), hinv1⟩
          (fun u => fr.c.forEachStep l vals body u)
        intro U0' L2 hlen' hinv2
        apply sim_forEach fr hfr l vals body _ u U0' hlen' l1 cur cur' L2 hp hok hF hx hinv2
        intro q s hs k e l' _ he hl'
        simp only [eachAt, Option.bind_eq_some_iff] at he
        obtain ⟨v, hkv, hpeel⟩ := he
        obtain ⟨hk, lk, xs, _, hhold, hxs, hslot⟩ := hmem k v (lookup_mem vals k v hkv)
        have harg : Run.arg (fr.args ++ fr.F) (fr.c.n + k) = .list xs := by
          rw [hfr.slot _ (by omega), show fr.c.n + k - fr.c.n = k by omega, hF k hk, hslot]
        rw [harg]
        have hval := loop_value fr.call fr.r fr.a hfr.ents hfr.one fr.PW lk l q v e xs l' hl' hpeel
          hxs s hs
        obtain ⟨more, hmore⟩ := hfr.pw
        apply eval_mono fr.call e _ _ lk L2 _ _ (hhold.trans hinv2.lets) hval
        rw [hmore, ← List.append_assoc]
        exact Holds.prefix (s ++ fr.PW) more
      · cases hfit
    · cases hfit

theorem sim_Ds (fr : Frame) (hfr : fr.Ok) :
    ∀ (ds : List DStmt) (next next' : Nat) (u : List (Option Nat)) (U0 lets lets' : List Value)
      (rs : List RStmt) (cur cur' : AggVal) (L : List Value),
      U0.length = u.length → allFit fr.c ds next = some next' → next' ≤ fr.c.ok →
      workAll fr.call fr.PW fr.r fr.a lets ds = .ok (lets', rs) →
      (∀ j, j < next' → fr.F.getD j .none = lets'.getD j .none) →
      execSs fr.r fr.a (fr.args ++ fr.F) rs cur = .ok cur' →
      Inv fr lets cur L → lets.length ≤ next →
      SimR fr (stepDs fr.c ds u) u U0 L lets' cur'
  | [], next, next', u, U0, lets, lets', rs, cur, cur', L, _, _, _, hw, _, hx, hinv, _ => by
    simp only [workAll, Except.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    simp only [execSs, Except.ok.injEq] at hx
    subst hx
    exact ⟨[], [], L, by simp [stepDs], .nil, fun _ => by simp [stepDs, runSs], hinv⟩
  | s :: rest, next, next', u, U0, lets, lets', rs, cur, cur', L, hU0, hfit, hok, hw, hF, hx,
      hinv, hll => by
    simp only [allFit] at hfit
    split at hfit
    · rename_i n1 h1
      have hn1 := allFit_mono fr.c rest n1 next' hfit
      simp only [workAll] at hw
      cases hs : work fr.call fr.PW fr.r fr.a lets s with
      | error f => simp [hs, bind, Except.bind] at hw
      | ok res =>
        obtain ⟨l1, here⟩ := res
        simp only [hs, bind, Except.bind] at hw
        cases hr : workAll fr.call fr.PW fr.r fr.a l1 rest with
        | error f => simp [hr] at hw
        | ok res2 =>
          obtain ⟨l2, more⟩ := res2
          simp only [hr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          obtain ⟨mid, hx1, hx2⟩ := execSs_append _ _ _ here more cur cur' hx
          rw [stepDs_cons]
          apply SimR.seq hU0
            (sim_D fr hfr s next n1 u U0 lets l1 here cur mid L hU0 h1 (by omega) hs
              (fun j hj => by
                rw [hF j (by omega)]
                exact workAll_frame fr.c fr.call fr.PW fr.r fr.a rest n1 next' l1 _ more
                  hfit hr j hj) hx1 hinv hll)
            (stepDs fr.c rest)
          intro U0' L1 hlen hinv1
          exact sim_Ds fr hfr rest n1 next' _ U0' l1 _ more mid cur' L1 hlen hfit hok hr hF
            hx2 hinv1 (work_len fr.c fr.call fr.PW fr.r fr.a s next n1 lets l1 here h1 hll hs)
    · cases hfit
end

/-! ## The action as `execD` runs it -/

theorem mapM_ok_mem {α β ε : Type} (f : α → Except ε β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = .ok ys →
      ∀ x, x ∈ xs → ∃ y, y ∈ ys ∧ f x = .ok y
  | [], ys, _, x, hx => by simp at hx
  | z :: zs, ys, h, x, hx => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases hz : f z with
    | error e => simp [hz] at h
    | ok y =>
      simp only [hz] at h
      cases hzs : zs.mapM f with
      | error e => simp [hzs] at h
      | ok ys' =>
        simp only [hzs, pure, Except.pure, Except.ok.injEq] at h
        subst h
        cases List.mem_cons.mp hx with
        | inl he => subst he; exact ⟨y, by simp, hz⟩
        | inr hm =>
          obtain ⟨y', hy', hfy⟩ := mapM_ok_mem f zs ys' hzs x hm
          exact ⟨y', by simp [hy'], hfy⟩

theorem mapM_ok_get {α β ε : Type} (f : α → Except ε β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = .ok ys →
      ∀ (k : Nat) x, xs[k]? = some x → ∃ y, ys[k]? = some y ∧ f x = .ok y
  | [], ys, _, k, x, hx => by simp at hx
  | z :: zs, ys, h, k, x, hx => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases hz : f z with
    | error e => simp [hz] at h
    | ok y =>
      simp only [hz] at h
      cases hzs : zs.mapM f with
      | error e => simp [hzs] at h
      | ok ys' =>
        simp only [hzs, pure, Except.pure, Except.ok.injEq] at h
        subst h
        cases k with
        | zero => simp at hx; subst hx; exact ⟨y, by simp, hz⟩
        | succ k =>
          simp at hx
          obtain ⟨y', hy', hf⟩ := mapM_ok_get f zs ys' hzs k x hx
          exact ⟨y', by simpa using hy', hf⟩

/-- The parts on data of an action's rules, as the step reads them (the
expression `rules[k]`, §7.7.1), are what `prepare` filled in, with the
step's parameters after the ones the rules read. -/
theorem rules_fill (call : Nat → List Value → Except Failure Value) (rules : List Expr)
    (P more : List Value) (vals : List Value)
    (hv : rules.mapM (ruleValue call P) = .ok vals) :
    ∀ k x, rules[k]? = some x →
      eval call (P ++ more) [] x = .ok (.bool (valueOf vals (.value k))) := by
  intro k x hx
  obtain ⟨y, hy, hf⟩ := mapM_ok_get _ rules vals hv k x hx
  simp only [ruleValue, bind, Except.bind] at hf
  split at hf
  · cases hf
  · rename_i v hev
    cases v <;> simp [pure, Except.pure] at hf
    rename_i b
    subst hf
    have := eval_mono call x P (P ++ more) [] [] (.bool b) (Holds.prefix P more) (Holds.refl []) hev
    rw [this]
    simp [valueOf, List.getD_eq_getElem?_getD, hy, Value.eq]

/-- What a run of `execD` that gives an aggregate went through. -/
theorem execD_ok (call : Nat → List Value → Except Failure Value) (r : RAggregate)
    (act : RAction) (d : DAction) (a a' : AggVal) (args : List Value)
    (hdel : act.delete = false) (h : execD call r act d a args = .ok (some a')) :
    ∃ vals lets body,
      d.rules.mapM (ruleValue call
        (before r a :: (args ++ d.tests.map (fun c => Value.bool (evalOn r a none c))))) =
        .ok vals ∧
      act.guards.all (valuesSet vals) = true ∧
      guardsHold r a (act.guards.map (·.fill (valueOf vals))) = true ∧
      workAll call (before r a :: (args ++ (d.tests.map (fun c => Value.bool (evalOn r a none c)) ++
        d.reads.map (·.value a)))) r a [] d.body = .ok (lets, body) ∧
      execSs r a (args ++ lets) body a = .ok a' := by
  simp only [execD, prepare, bind, Except.bind, pure, Except.pure, List.cons_append,
    List.append_assoc] at h
  split at h
  · cases h
  · rename_i prep hp
    split at hp
    · cases hp
    · rename_i vals hv
      split at hp
      · cases hp
      · rename_i hset
        have hset' : act.guards.all (valuesSet vals) = true := by simpa using hset
        split at hp
        · rename_i hh
          simp only [Except.ok.injEq] at hp
          subst hp
          simp only [exec] at h
          have : guardsHold r a (act.guards.map (·.fill (valueOf vals))) = false := by
            simpa using hh
          simp [this] at h
        · rename_i hh
          have hh' : guardsHold r a (act.guards.map (·.fill (valueOf vals))) = true := by
            simpa using hh
          split at hp
          · cases hp
          · split at hp
            · cases hp
            · rename_i res hw
              obtain ⟨lets, body⟩ := res
              simp only [Except.ok.injEq] at hp
              subst hp
              simp only [exec, hh', hdel, ↓reduceIte, Bool.false_eq_true] at h
              split at h
              · rename_i result hx
                refine ⟨vals, lets, body, hv, hset', hh', hw, ?_⟩
                simp only [finish] at h
                split at h
                · cases h
                · split at h
                  · cases h
                  · simp only [Except.ok.injEq, Option.some.injEq] at h
                    subst h; exact hx
              · cases h

/-! ## The start of a step -/

theorem setSlot_end (L : List Value) (v : Value) : setSlot L L.length v = L ++ [v] := by
  simp [setSlot]

theorem runSs_range (evalI : List Value → List Value → Expr → Option Value) (P : List Value)
    (base : Nat) (slot : Nat → Nat) (e : Nat → Expr) (v : Nat → Value)
    (hslot : ∀ i, slot i = base + i) :
    ∀ (m : Nat), (∀ i, i < m → ∀ L', evalI P L' (e i) = some (v i)) →
      ∀ L : List Value, L.length = base →
        runSs evalI P L ((List.range m).map fun i => .letS (slot i) (e i)) =
          some (L ++ (List.range m).map v)
  | 0, _, L, _ => by simp [runSs]
  | m + 1, he, L, hL => by
    rw [List.range_succ, List.map_append, List.map_append, runSs_append,
      runSs_range evalI P base slot e v hslot m (fun i hi => he i (by omega)) L hL]
    simp only [List.map_cons, List.map_nil]
    rw [runSs_let _ _ _ _ _ _ _ (he m (by omega) _)]
    have hlen : (L ++ (List.range m).map v).length = slot m := by simp [hL, hslot]
    rw [← hlen, setSlot_end]
    simp [runSs]

theorem map_getD_range (xs : List Value) (n : Nat) (h : xs.length = n) :
    (List.range n).map (fun k => xs.getD k .none) = xs := by
  subst h
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, h2]

mutual
theorem fits_le (c : Ctx) : ∀ (s : DStmt) (next next' : Nat), fits c s next = some next' →
    next ≤ c.ok → next' ≤ c.ok
  | .plain s, next, next', h, hn => by
    simp only [fits] at h
    split at h
    · cases h; exact hn
    · cases h
  | .letS k e, next, next', h, _ => by
    simp only [fits] at h
    split at h
    · cases h; omega
    · cases h
  | .ite _ thn els, next, next', h, hn => by
    simp only [fits] at h
    split at h
    · rename_i n1 h1
      exact allFit_le c els n1 next' h (allFit_le c thn next n1 h1 hn)
    · cases h
  | .forEachD l vals body, next, next', h, hn => by
    simp only [fits] at h
    split at h
    · rename_i n1 h1
      split at h
      · cases h; exact slotsFit_le c vals next _ h1 hn
      · cases h
    · cases h

theorem allFit_le (c : Ctx) : ∀ (ds : List DStmt) (next next' : Nat),
    allFit c ds next = some next' → next ≤ c.ok → next' ≤ c.ok
  | [], next, next', h, hn => by simp only [allFit, Option.some.injEq] at h; omega
  | s :: rest, next, next', h, hn => by
    simp only [allFit] at h
    split at h
    · rename_i n1 h1
      exact allFit_le c rest n1 next' h (fits_le c s next n1 h1 hn)
    · cases h
end

theorem rulesAt_inv (dims : Nat) (rules : List DataRule) (fields : List Expr)
    (tag : Nat → Expr) (h : RuleAt) (hm : h ∈ rulesAt dims rules fields tag) :
    ∃ i, ∃ rule ∈ rules, rules.getD i default = rule ∧
      h = { rule := i,
            args := fields ++ rule.tests.map fun t => (testExpr dims tag t).getD (.bool false) } := by
  simp only [rulesAt, List.mem_map] at hm
  obtain ⟨⟨rule, i⟩, hmem, rfl⟩ := hm
  have hi : rules[i]? = some rule := by simpa [List.mk_mem_zipIdx_iff_getElem?] using hmem
  exact ⟨i, rule, List.mem_of_getElem? hi, by simp [List.getD_eq_getElem?_getD, hi], rfl⟩

/-! ## The theorem -/

/-- The parameters of the step of a change action, before its unknown
ones (§7.44.3): those of the action's values, then the states. -/
def stepParams (r : RAggregate) (a : AggVal) (args : List Value) (d : DAction) : List Value :=
  before r a :: (args ++ (d.tests.map (fun c => Value.bool (evalOn r a none c)) ++
    d.reads.map (·.value a))) ++
  (List.range r.dims.length).map fun i => Value.int (stateOf a.dims i)

/-- The statements a step starts with. -/
theorem start_run (evalI : List Value → List Value → Expr → Option Value) (P : List Value)
    (c : Ctx) (fieldVals tagVals : List Value)
    (hf : ∀ k, k < c.fields.length → ∀ L', evalI P L' (.field (.param 0) k) =
      some (fieldVals.getD k .none))
    (hfl : fieldVals.length = c.fields.length)
    (ht : ∀ i, i < c.dims → ∀ L', evalI P L' (c.tag i) = some (tagVals.getD i .none))
    (htl : tagVals.length = c.dims)
    (htrue : ∀ L', evalI P L' (.bool true) = some (.bool true)) :
    runSs evalI P []
      ([.letS c.ok (.bool true)] ++
        (List.range c.fields.length).map (fun k => .letS (c.fieldSlot k) (.field (.param 0) k)) ++
        (List.range c.dims).map (fun i => .letS (c.tagSlot i) (c.tag i))) =
      some (List.replicate c.ok .none ++ [.bool true] ++ fieldVals ++ tagVals) := by
  rw [runSs_append, runSs_append, runSs_let _ _ _ _ _ _ _ (htrue _)]
  have h0 : setSlot [] c.ok (Value.bool true) = List.replicate c.ok .none ++ [.bool true] := by
    simp [setSlot]
  simp only [runSs, h0]
  rw [runSs_range evalI P (c.ok + 1) c.fieldSlot _ (fun k => fieldVals.getD k .none)
    (fun i => by simp [Ctx.fieldSlot]) c.fields.length hf _ (by simp)]
  simp only
  rw [runSs_range evalI P (c.ok + 1 + c.fields.length) c.tagSlot _ (fun i => tagVals.getD i .none)
    (fun i => by simp [Ctx.tagSlot]) c.dims ht _ (by simp; omega)]
  rw [map_getD_range fieldVals _ hfl, map_getD_range tagVals _ htl]

mutual
/-- A statement that gives a slot no value leaves it. -/
theorem runS_keeps (evalI : List Value → List Value → Expr → Option Value) (P : List Value) (k : Nat) :
    ∀ (s : SStmt) (L L' : List Value), SStmt.assigns k s = false → k < L.length →
      runS evalI P L s = some L' → k < L'.length ∧ L'[k]? = L[k]?
  | .letS j e, L, L', h, hk, hr => by
    simp only [runS] at hr
    split at hr
    · rename_i v _
      simp only [Option.some.injEq] at hr
      subst hr
      have hj : k ≠ j := by
        intro he; subst he; simp [SStmt.assigns] at h
      unfold setSlot
      split
      · refine ⟨by simpa using hk, ?_⟩
        have : ¬ j = k := fun he => hj he.symm
        simp [this]
      · refine ⟨by simp; omega, ?_⟩
        rw [List.append_assoc, List.getElem?_append_left hk]
    · cases hr
  | .ifS c thn els, L, L', h, hk, hr => by
    simp only [SStmt.assigns, Bool.or_eq_false_iff] at h
    simp only [runS] at hr
    split at hr
    · exact runSs_keeps evalI P k thn L L' h.1 hk hr
    · exact runSs_keeps evalI P k els L L' h.2 hk hr
    · cases hr

theorem runSs_keeps (evalI : List Value → List Value → Expr → Option Value) (P : List Value) (k : Nat) :
    ∀ (ss : List SStmt) (L L' : List Value), SStmt.assignsAll k ss = false → k < L.length →
      runSs evalI P L ss = some L' → k < L'.length ∧ L'[k]? = L[k]?
  | [], L, L', _, hk, hr => by
    simp only [runSs, Option.some.injEq] at hr
    subst hr; exact ⟨hk, rfl⟩
  | s :: rest, L, L', h, hk, hr => by
    simp only [SStmt.assignsAll, Bool.or_eq_false_iff] at h
    simp only [runSs] at hr
    split at hr
    · rename_i L1 h1
      obtain ⟨hk1, he1⟩ := runS_keeps evalI P k s L L1 h.1 hk h1
      obtain ⟨hk2, he2⟩ := runSs_keeps evalI P k rest L1 L' h.2 hk1 hr
      exact ⟨hk2, by rw [he2, he1]⟩
    · cases hr
end

/-- What the step of a change action comes to where the action runs: the
parameters `P`, what the step requires and assumes of them, and the let
slots `L'` after its body, which say what the action made (`a'`): its
fields up to what states hold, and its states. A field the body does not
assign is the one before. -/
structure StepRun (evalI : List Value → List Value → Expr → Option Value) (T : Nat → Value → Prop)
    (rules : List DataRule) (c : Ctx) (step : PStep) (body : List SStmt) (r : RAggregate)
    (a a' : AggVal) (P L' : List Value) : Prop where
  typed : ∀ i v, P[i]? = some v → T i v
  before : P[0]? = some (.record r.name a.fields)
  requires : ∀ e, e ∈ step.requires → evalI P [] e = some (.bool true)
  holds : ∀ h, h ∈ step.holds → RuleTrue evalI rules P [] h
  run : runSs evalI P [] step.body = some L'
  ok : L'[step.ok]? = some (.bool true)
  field : ∀ f, f < c.fields.length →
    ∃ v, L'[c.fieldSlot f]? = some v ∧ Same v (a'.fields.getD f .none)
  tag : ∀ i, i < c.dims → L'[c.tagSlot i]? = some (.int (stateOf a'.dims i))
  flen : a'.fields.length = c.fields.length
  kept : ∀ f, f < c.fields.length → SStmt.assignsAll (c.fieldSlot f) body = false →
    L'[c.fieldSlot f]? = some (a.fields.getD f .none)

/-- **The step of a change action does what the action does** (§7.44.3,
§11.3): where `execD` makes `a'` of `a`, the step runs to slots that say
`a'` (`StepRun`). The hypotheses are those of `action_sound`. -/
theorem action_run (call : Nat → List Value → Except Failure Value)
    (evalI : List Value → List Value → Expr → Option Value) (hI : Agrees call evalI)
    (T : Nat → Value → Prop) (FO : Nat → Value → Prop) (r : RAggregate) (fields : List Ty)
    (ok : Nat) (act : RAction) (d : DAction) (invariants : List LExpr) (rules : List DataRule)
    (count : Name → Nat) (a a' : AggVal) (args : List Value)
    (hdel : act.delete = false)
    (hfit : actionFits r fields args.length ok d = true)
    (hplain : rulesPlain r.dims.length rules = true)
    (hflen : a.fields.length = fields.length) (hdlen : a.dims.length = r.dims.length)
    (hwf : ∀ i dim, r.dims[i]? = some dim → stateOf a.dims i < dim.states.length)
    (hfoa : ∀ f, FO f (a.fields.getD f .none))
    (hents : AllEnts r a) (hone : OneStack r a)
    (hpres : ∀ args' s cur cur', execS r a args' s cur = .ok cur' →
      (∀ f, FO f (cur.fields.getD f .none)) → ∀ f, FO f (cur'.fields.getD f .none))
    (hinvs : ∀ x, x ∈ invariants → evalOn r a none x = true)
    (hrules : ∀ rule, rule ∈ rules → RuleOn evalI r rule a)
    (hTP : ∀ i v, (stepParams r a args d)[i]? = some v → T i v)
    (hTU : ∀ j k v, (stepDs (actionCtx r fields args.length ok d) d.body []).2[j]? = some k →
      KindOk FO k v → T ((stepParams r a args d).length + j) v)
    (hrun : execD call r act d a args = .ok (some a')) :
    ∃ P L', StepRun evalI T rules (actionCtx r fields args.length ok d)
      (actionStep r fields args.length ok act d invariants rules count)
      (stepDs (actionCtx r fields args.length ok d) d.body []).1 r a a' P L' := by
  obtain ⟨vals, lets, body, hv, hset, hh, hw, hx⟩ := execD_ok call r act d a a' args hdel hrun
  let c := actionCtx r fields args.length ok d
  let PW := before r a :: (args ++ (d.tests.map (fun c => Value.bool (evalOn r a none c)) ++
    d.reads.map (·.value a)))
  let tagVals := (List.range r.dims.length).map fun i => Value.int (stateOf a.dims i)
  have hP0 : stepParams r a args d = PW ++ tagVals := rfl
  have hPWlen : PW.length = c.tags := by
    simp [PW, c, actionCtx]; omega
  let fr : Frame := { call, evalI, r, c, a, args, F := lets, PW, P0 := PW ++ tagVals, FO }
  have htagv : ∀ i, i < c.dims → (PW ++ tagVals)[c.tags + i]? = some (.int (stateOf a.dims i)) := by
    intro i hi
    rw [List.getElem?_append_right (by omega)]
    have : c.tags + i - PW.length = i := by omega
    rw [this]
    simp [tagVals, show i < r.dims.length from hi]
  have hfr : fr.Ok := {
    agrees := hI
    pw := ⟨tagVals, rfl⟩
    plen := by simp [fr, hPWlen, tagVals]; rfl
    before := by simp [fr, PW, before]
    arg := by
      intro p hp
      have hp' : p < args.length := hp
      simp only [fr, PW, Run.arg, List.getD_eq_getElem?_getD, Nat.add_comm 1 p, List.cons_append,
        List.getElem?_cons_succ, List.append_assoc]
      rw [List.getElem?_append_left hp', List.getElem?_append_left hp']
      simp [hp']
    slot := by
      intro p hp
      have hp' : args.length ≤ p := hp
      show (args ++ lets).getD p .none = lets.getD (p - args.length) .none
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right hp']
    tagv := htagv
    flen := hflen
    lists := rfl
    owners := rfl
    dims := rfl
    ents := hents
    one := hone
    foa := hfoa
    pres := fun s cur cur' h => hpres _ s cur cur' h }
  -- The body.
  obtain ⟨next', hnext⟩ := Option.isSome_iff_exists.mp hfit
  have hle := allFit_le c d.body 0 next' hnext (Nat.zero_le _)
  -- The start.
  let L0 := List.replicate ok Value.none ++ [Value.bool true] ++ a.fields ++ tagVals
  have hokc : fr.c.ok = ok := rfl
  have hfc : fr.c.fields = fields := rfl
  have hdc : fr.c.dims = r.dims.length := rfl
  have hinv0 : Inv fr [] a L0 := {
    letsLen := by simp
    sync := by
      intro j hj
      rw [hokc] at hj
      simp only [L0, List.append_assoc]
      rw [List.getElem?_append_left (by simp; omega)]
      simp [hj]
    len := by simp [L0, tagVals, hflen, hokc, hfc, hdc]; omega
    ok := by
      simp only [L0, List.append_assoc, hokc]
      rw [List.getElem?_append_right (by simp)]
      simp
    field := by
      intro f hf
      rw [hfc] at hf
      simp only [L0, List.append_assoc, Ctx.fieldSlot, hokc]
      rw [List.getElem?_append_right (by simp; omega)]
      have hfa : f < a.fields.length := by omega
      simp only [List.length_replicate, show ok + 1 + f - ok = f + 1 by omega,
        List.singleton_append, List.getElem?_cons_succ]
      rw [List.getElem?_append_left hfa]
      exact ⟨_, List.getElem?_eq_getElem hfa, by simp [List.getD_eq_getElem?_getD, hfa, Same]⟩
    tag := by
      intro i hi
      rw [hdc] at hi
      simp only [L0, List.append_assoc, Ctx.tagSlot, hokc, hfc]
      rw [List.getElem?_append_right (by simp; omega)]
      have hfa : a.fields.length ≤ fields.length + i := by omega
      simp only [List.length_replicate,
        show ok + 1 + fields.length + i - ok = (fields.length + i) + 1 by omega,
        List.singleton_append, List.getElem?_cons_succ]
      rw [List.getElem?_append_right hfa]
      simp [tagVals, show fields.length + i - a.fields.length = i by omega, hi]
    flen := hflen
    dlen := hdlen
    fo := hfoa }
  obtain ⟨ks, U1, L', hk, hK, hbody, hinv⟩ :=
    sim_Ds fr hfr d.body 0 next' [] [] [] lets body a a' L0 rfl hnext hle hw
      (fun _ _ => rfl) hx hinv0 (by simp)
  have hks : (stepDs c d.body []).2 = ks := by simpa using hk
  have hparams : ∀ i v, (PW ++ tagVals ++ U1)[i]? = some v → T i v := by
    intro i v hv
    by_cases hi : i < (PW ++ tagVals).length
    · rw [List.getElem?_append_left hi] at hv
      exact hTP i v (hP0 ▸ hv)
    · rw [List.getElem?_append_right (by omega)] at hv
      obtain ⟨k, hk1, hk2⟩ := hK.get _ v hv
      have := hTU (i - (PW ++ tagVals).length) k v (by rw [hks]; exact hk1) hk2
      rwa [hP0, show (PW ++ tagVals).length + (i - (PW ++ tagVals).length) = i by omega] at this
  have htag0 : ∀ i, i < c.dims → ∀ L, eval call (PW ++ tagVals ++ U1) L (c.tag i) =
      .ok (.int (stateOf a.dims i)) := by
    intro i hi L
    have := prefix_get _ U1 _ _ (htagv i hi)
    simp only [Ctx.tag, eval, this]
  have hstart := start_run evalI (PW ++ tagVals ++ U1) c a.fields tagVals
    (fun k hk L' => hI.same (by
      have h0 : (PW ++ tagVals ++ U1)[0]? = some (.record r.name a.fields) := by simp [PW, before]
      have hk' : k < a.fields.length := by simp [c, actionCtx] at hk; omega
      simp only [eval, h0, bind, Except.bind]
      simp [List.getD_eq_getElem?_getD, hk', pure, Except.pure]))
    (by simp [c, actionCtx, hflen])
    (fun i hi L' => hI.same (by
      have hi' : i < r.dims.length := hi
      simpa [tagVals, hi'] using htag0 i hi L'))
    (by simp [tagVals, c, actionCtx])
    (fun L' => hI.same (by simp [eval]))
  have hL0 : List.replicate c.ok Value.none ++ [Value.bool true] ++ a.fields ++ tagVals = L0 := rfl
  rw [hL0] at hstart
  have hrunall : runSs evalI (PW ++ tagVals ++ U1) []
      (actionStep r fields args.length ok act d invariants rules count).body = some L' := by
    have hb : (actionStep r fields args.length ok act d invariants rules count).body =
        ([.letS c.ok (.bool true)] ++
          (List.range c.fields.length).map (fun k => .letS (c.fieldSlot k) (.field (.param 0) k)) ++
          (List.range c.dims).map (fun i => .letS (c.tagSlot i) (c.tag i))) ++
        (stepDs c d.body []).1 := rfl
    rw [hb, runSs_append, hstart]
    have h := hbody []
    simp only [List.append_nil, List.nil_append] at h
    simp only []
    exact h
  -- The state tests, read on the step's parameters.
  have hte : ∀ (t : LExpr) (e : Expr), testExpr c.dims c.tag t = some e →
      eval call (PW ++ tagVals ++ U1) [] e = .ok (.bool (evalOn r a none t)) :=
    fun t e h => testExpr_eval call (PW ++ tagVals ++ U1) [] r a c.dims c.tag
      (fun i hi => htag0 i hi []) t e h
  have hguard : ∀ g, g ∈ act.guards → evalOn r a none (g.fill (valueOf vals)) = true :=
    fun g hg' => List.all_eq_true.mp hh _ (List.mem_map_of_mem hg')
  have hvals : ∀ k x, d.rules[k]? = some x →
      eval call (PW ++ tagVals ++ U1) [] x = .ok (.bool (valueOf vals (.value k))) := by
    intro k x hx
    have := rules_fill call d.rules _ (d.reads.map (·.value a) ++ tagVals ++ U1) vals hv k x hx
    simpa [PW, List.append_assoc] using this
  have hreq : ∀ e, e ∈ (actionStep r fields args.length ok act d invariants rules count).requires →
      evalI (PW ++ tagVals ++ U1) [] e = some (.bool true) := by
    intro e he
    simp only [actionStep, List.mem_append] at he
    rcases he with (((hr | ht) | hg') | hk)
    · simp only [List.mem_map] at hr
      obtain ⟨⟨dim, i⟩, hm, rfl⟩ := hr
      have hi : r.dims[i]? = some dim := by simpa [List.mk_mem_zipIdx_iff_getElem?] using hm
      have hlt : i < r.dims.length := (List.getElem?_eq_some_iff.mp hi).1
      have h1 : eval call (PW ++ tagVals ++ U1) [] ((actionCtx r fields args.length ok d).tag i) =
          .ok (.int (stateOf a.dims i)) := htag0 i hlt []
      have h2 := hwf i dim hi
      apply hI.same
      simp only [eval, h1, bind, Except.bind, pure, Except.pure, OrderOp.holds]
      simp
      omega
    · simp only [List.mem_filterMap, Option.map_eq_some_iff] at ht
      obtain ⟨⟨t, k⟩, hm, e', he', rfl⟩ := ht
      have hk : d.tests[k]? = some t := by simpa [List.mk_mem_zipIdx_iff_getElem?] using hm
      have hklt : k < d.tests.length := (List.getElem?_eq_some_iff.mp hk).1
      have hp : (PW ++ tagVals ++ U1)[1 + args.length + k]? =
          some (.bool (evalOn r a none t)) := by
        apply prefix_get
        apply prefix_get
        simp only [PW, show 1 + args.length + k = (args.length + k) + 1 by omega,
          List.getElem?_cons_succ]
        rw [List.getElem?_append_right (by omega), show args.length + k - args.length = k by omega,
          List.getElem?_append_left (by simpa using hklt)]
        simp [hk]
      apply hI.same
      simp only [eval, hp]
      rw [hte t e' he']
      simp [bind, Except.bind, pure, Except.pure, Value.eq]
    · simp only [List.mem_filterMap] at hg'
      obtain ⟨g, hgm, hge⟩ := hg'
      apply hI.same
      rw [testExpr_fill call (PW ++ tagVals ++ U1) [] r a c.dims c.tag (fun i hi => htag0 i hi [])
        (d.rules[·]?) (valueOf vals) hvals g e hge, hguard g hgm]
    · simp only [List.mem_filterMap] at hk
      obtain ⟨x, hxm, hxe⟩ := hk
      apply hI.same
      rw [hte x e hxe, hinvs x hxm]
  have hholds : ∀ h, h ∈ (actionStep r fields args.length ok act d invariants rules count).holds →
      RuleTrue evalI rules (PW ++ tagVals ++ U1) [] h := by
    intro h hm
    obtain ⟨i, rule, hrule, hi, rfl⟩ := rulesAt_inv c.dims rules
      ((List.range fields.length).map fun k => Expr.field (.param 0) k) c.tag h hm
    refine ⟨a.fields ++ rule.tests.map fun t => Value.bool (evalOn r a none t), ?_, ?_⟩
    · have hf : argsI evalI (PW ++ tagVals ++ U1) []
          ((List.range fields.length).map fun k => Expr.field (.param 0) k) = some a.fields := by
        have := argsI_map call evalI hI (PW ++ tagVals ++ U1) [] (fun k => Expr.field (.param 0) k)
          (fun k => a.fields.getD k .none) (List.range fields.length) (by
            intro k hk
            have h0 : (PW ++ tagVals ++ U1)[0]? = some (.record r.name a.fields) := by
              simp [PW, before]
            have hk' : k < a.fields.length := by simp at hk; omega
            simp only [eval, h0, bind, Except.bind]
            simp [List.getD_eq_getElem?_getD, hk', pure, Except.pure])
        rw [this, map_getD_range _ _ hflen]
      have ht := tests_eval call evalI hI (PW ++ tagVals ++ U1) [] r a c.dims c.tag
        (fun i hi => htag0 i hi []) rule.tests (List.all_eq_true.mp hplain rule hrule)
      exact argsI_append evalI _ _ _ _ _ _ hf ht
    · rw [hi]
      exact hrules rule hrule
  have hokL : L'[(actionStep r fields args.length ok act d invariants rules count).ok]? =
      some (.bool true) := hinv.ok
  refine ⟨PW ++ tagVals ++ U1, L', ⟨hparams, by simp [PW, before], hreq, hholds, hrunall, hokL,
    hinv.field, hinv.tag, hinv.flen, ?_⟩⟩
  intro f hf hno
  have h := hbody []
  simp only [List.append_nil, List.nil_append] at h
  have hf' : c.fieldSlot f < L0.length := by
    have := hinv0.len
    simp only [Ctx.fieldSlot]
    rw [this]
    show ok + 1 + f < ok + 1 + fields.length + r.dims.length
    have : f < fields.length := hf
    omega
  rw [(runSs_keeps evalI _ _ _ L0 L' hno hf' h).2]
  obtain ⟨_, h0, _⟩ := hinv0.field f hf
  have hfa : f < a.fields.length := by
    have : f < fields.length := hf
    omega
  show L0[ok + 1 + f]? = _
  simp only [L0, List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_replicate, show ok + 1 + f - ok = f + 1 by omega,
    List.singleton_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_left hfa]
  simp [List.getD_eq_getElem?_getD, hfa]

/-- **A proved change action keeps the invariants that read data**
(§7.44.2). When the step of the action is valid (what the prover proves),
every invariant holds before the action, and the action as `execD` runs it
gives an aggregate, then every invariant holds for that aggregate.

What the statement takes from elsewhere: `a` is an aggregate of the
action's type (`hflen`, `hdlen`, `hwf`), the invariants on states
hold of it (`hinvs`, the model checker's theorem), the fields keep what
`FO` says of them (`hfoa`, `hpres`), every entity in it is an entity value
that is there once (`hents`, `hone`, §7.14.10), the prover does not see
what states hold (`hblind`, §7.44.5), and `T` says of each parameter of the
step what the prover assumed (`hTP`, `hTU`). The action is one the
front end and the Lean audit accept (`hfit`, `hplain`). -/
theorem action_sound (call : Nat → List Value → Except Failure Value)
    (evalI : List Value → List Value → Expr → Option Value) (hI : Agrees call evalI)
    (hblind : Blind evalI) (T : Nat → Value → Prop) (FO : Nat → Value → Prop) (r : RAggregate) (fields : List Ty)
    (ok : Nat) (act : RAction) (d : DAction) (invariants : List LExpr) (rules : List DataRule)
    (count : Name → Nat) (a a' : AggVal) (args : List Value)
    (hdel : act.delete = false)
    (hfit : actionFits r fields args.length ok d = true)
    (hplain : rulesPlain r.dims.length rules = true)
    (hflen : a.fields.length = fields.length) (hdlen : a.dims.length = r.dims.length)
    (hwf : ∀ i dim, r.dims[i]? = some dim → stateOf a.dims i < dim.states.length)
    (hfoa : ∀ f, FO f (a.fields.getD f .none))
    (hents : AllEnts r a) (hone : OneStack r a)
    (hpres : ∀ args' s cur cur', execS r a args' s cur = .ok cur' →
      (∀ f, FO f (cur.fields.getD f .none)) → ∀ f, FO f (cur'.fields.getD f .none))
    (hinvs : ∀ x, x ∈ invariants → evalOn r a none x = true)
    (hrules : ∀ rule, rule ∈ rules → RuleOn evalI r rule a)
    (hTP : ∀ i v, (stepParams r a args d)[i]? = some v → T i v)
    (hTU : ∀ j k v, (stepDs (actionCtx r fields args.length ok d) d.body []).2[j]? = some k →
      KindOk FO k v → T ((stepParams r a args d).length + j) v)
    (hvalid : StepValid evalI T rules (actionStep r fields args.length ok act d invariants rules
      count))
    (hrun : execD call r act d a args = .ok (some a')) :
    ∀ rule, rule ∈ rules → RuleOn evalI r rule a' := by
  obtain ⟨P, L', h⟩ := action_run call evalI hI T FO r fields ok act d invariants rules count a a' args
    hdel hfit hplain hflen hdlen hwf hfoa hents hone hpres hinvs hrules hTP hTU hrun
  let c := actionCtx r fields args.length ok d
  intro rule hrule
  obtain ⟨i, hi, hmem⟩ := rulesAt_mem c.dims rules
    ((List.range fields.length).map fun k => .letVal (c.fieldSlot k))
    (fun i => .letVal (c.tagSlot i)) rule hrule
  obtain ⟨vals, hvals, htrue⟩ := hvalid P h.typed h.requires h.holds L' h.run h.ok _
    (show _ ∈ (actionStep r fields args.length ok act d invariants rules count).goals from hmem)
  let ws := (List.range fields.length).map fun k => (L'[c.fieldSlot k]?).getD .none
  have hfa : argsI evalI P L'
      ((List.range fields.length).map fun k => .letVal (c.fieldSlot k)) = some ws :=
    argsI_map call evalI hI P L' (fun k => Expr.letVal (c.fieldSlot k))
      (fun k => (L'[c.fieldSlot k]?).getD .none) (List.range fields.length) (by
        intro k hk
        have hk' : k < c.fields.length := by simpa using hk
        obtain ⟨v, hv, _⟩ := h.field k hk'
        simp only [eval]
        rw [hv]
        rfl)
  -- The fields the step says are the run's, up to what states hold.
  have hws : ws.map bare = a'.fields.map bare := by
    rw [← map_getD_range _ _ (show a'.fields.length = fields.length from h.flen)]
    simp only [ws, List.map_map]
    apply List.map_congr_left
    intro k hk
    have hk' : k < c.fields.length := by simpa using hk
    obtain ⟨v, hv, hs⟩ := h.field k hk'
    simp only [Function.comp]
    rw [hv]
    exact hs
  have hta := tests_eval call evalI hI P L' r a' c.dims
    (fun i => .letVal (c.tagSlot i))
    (fun i hi => by
      simp only [eval]
      rw [h.tag i hi])
    rule.tests (List.all_eq_true.mp hplain rule hrule)
  have hall := argsI_append evalI P L' _ _ _ _ hfa hta
  dsimp only at hvals
  rw [hall] at hvals
  simp only [Option.some.injEq] at hvals
  subst hvals
  rw [hi] at htrue
  exact hblind _ _ _ _ (by simp [hws]) htrue

end Entia.Verify
