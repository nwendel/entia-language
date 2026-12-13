import Entia.Core.VerifySound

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
  list : ∀ f t, fr.c.fields.getD f .bool = .list t → ∃ items, fr.a.fields.getD f .none = .list items
  lists : fr.c.lists = fr.r.lists.map (·.1)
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
  field : ∀ f, f < fr.c.fields.length → L[fr.c.fieldSlot f]? = some (cur.fields.getD f .none)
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
gets what the field is now. -/
theorem Inv.setField {fr : Frame} {lets : List Value} {cur cur' : AggVal} {L : List Value}
    (h : Inv fr lets cur L) (f : Nat) (hf : f < fr.c.fields.length)
    (hdims : cur'.dims = cur.dims) (hflen : cur'.fields.length = cur.fields.length)
    (hsame : ∀ g, g ≠ f → cur'.fields.getD g .none = cur.fields.getD g .none)
    (hfo : ∀ g, fr.FO g (cur'.fields.getD g .none)) :
    Inv fr lets cur' (setSlot L (fr.c.fieldSlot f) (cur'.fields.getD f .none)) := by
  obtain ⟨hlen, hval, hother⟩ := setSlot_in L (fr.c.fieldSlot f) (cur'.fields.getD f .none)
    (by have := h.len; unfold Ctx.fieldSlot; omega)
  refine ⟨h.letsLen, ?_, by rw [hlen, h.len], ?_, ?_, ?_, by rw [hflen, h.flen],
    by rw [hdims, h.dlen], hfo⟩
  · intro j hj
    rw [hother _ (by unfold Ctx.fieldSlot; omega)]; exact h.sync j hj
  · rw [hother _ (by unfold Ctx.fieldSlot; omega)]; exact h.ok
  · intro g hg
    by_cases hgf : g = f
    · subst hgf; exact hval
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

theorem prefix_get {α : Type} (P U : List α) (i : Nat) (v : α) (h : P[i]? = some v) :
    (P ++ U)[i]? = some v := by
  have hi : i < P.length := by
    cases Nat.lt_or_ge i P.length with
    | inl h' => exact h'
    | inr h' => simp [List.getElem?_eq_none h'] at h
  rw [List.getElem?_append_left hi]; exact h

theorem unknown_get {α : Type} (P U0 U1 U2 : List α) (n m : Nat) (hP : P.length = n)
    (hU : U0.length = m) : (P ++ (U0 ++ U1 ++ U2))[n + m]? = (U1 ++ U2)[0]? := by
  rw [List.getElem?_append_right (by omega), List.append_assoc,
    List.getElem?_append_right (by omega)]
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
    hinv.setField f hf hdims hflen hsame hfo⟩
  intro U2
  have : fr.evalI (fr.P0 ++ (U0 ++ [cur'.fields.getD f .none] ++ U2)) L (fr.c.unknown u) =
      some (cur'.fields.getD f .none) := by
    apply hfr.param
    rw [unknown_get _ _ _ _ _ _ hfr.plen hU0]
    simp
  show runSs fr.evalI _ L [.letS (fr.c.fieldSlot f) (fr.c.unknown u)] = _
  rw [runSs_let _ _ _ _ _ _ _ this]
  rfl

/-- A statement that sets a field to a value the step says. -/
theorem sim_known (fr : Frame) (hfr : fr.Ok) (f : Nat) (hf : f < fr.c.fields.length)
    (u : List (Option Nat)) (U0 : List Value)
    (lets : List Value) (cur cur' : AggVal) (L : List Value) (hinv : Inv fr lets cur L)
    (e : Expr)
    (he : ∀ U, fr.evalI (fr.P0 ++ U) L e = some (cur'.fields.getD f .none))
    (hdims : cur'.dims = cur.dims) (hflen : cur'.fields.length = cur.fields.length)
    (hsame : ∀ g, g ≠ f → cur'.fields.getD g .none = cur.fields.getD g .none)
    (hfo : ∀ g, fr.FO g (cur'.fields.getD g .none)) :
    SimR fr ([.letS (fr.c.fieldSlot f) e], u) u U0 L lets cur' := by
  refine ⟨[], [], _, by simp, .nil, ?_, hinv.setField f hf hdims hflen hsame hfo⟩
  intro U2
  show runSs fr.evalI _ L [.letS (fr.c.fieldSlot f) e] = _
  rw [runSs_let _ _ _ _ _ _ _ (he _)]
  rfl

theorem stateOf_set (dims : List DimVal) (d : Nat) (x : DimVal) (hd : d < dims.length) :
    stateOf (dims.set d x) d = x.1 ∧ ∀ i, i ≠ d → stateOf (dims.set d x) i = stateOf dims i := by
  refine ⟨by simp [stateOf, List.getD_eq_getElem?_getD, hd], ?_⟩
  intro i hi
  have : ¬ d = i := fun h => hi h.symm
  simp [stateOf, List.getD_eq_getElem?_getD, this]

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
        (t, fillFields fr.r.dims fr.a.dims (fr.args ++ fr.F) d t fill) hd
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
          (cur' := ⟨cur.fields, setDim cur.dims fr.r.dims fr.a.dims (fr.args ++ fr.F) d t fill⟩)
          d hfit rfl (by simp [setDim]) hsame
        simpa [setDim, hat] using this
    · cases hexec
  | set f v =>
    cases v with
    | param p =>
      simp only [plainFits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hfit
      obtain ⟨hf, hp⟩ := hfit
      simp only [execS, Except.ok.injEq] at hexec
      subst hexec
      have hfl : f < cur.fields.length := by rw [hinv.flen]; exact hf
      have hval : (cur.fields.set f (Val.eval (fr.args ++ fr.F) (fr.a.fields.getD f .none)
          (.param p))).getD f .none = Run.arg (fr.args ++ fr.F) p := by
        simp [List.getD_eq_getElem?_getD, hfl, Val.eval]
      refine sim_known fr hfr f hf u U0 lets cur
        ⟨cur.fields.set f (Val.eval (fr.args ++ fr.F) (fr.a.fields.getD f .none) (.param p)),
          cur.dims⟩ L hinv (if p < fr.c.n then .param (1 + p) else .letVal (p - fr.c.n)) ?_ rfl
        (by simp) (set_frame cur f _) hfo
      intro U
      show _ = some ((cur.fields.set f _).getD f .none)
      rw [hval]
      by_cases hpn : p < fr.c.n
      · simp only [hpn, if_pos]
        exact hfr.param _ _ _ _ (prefix_get _ _ _ _ (hfr.arg p hpn))
      · simp only [hpn, if_neg, not_false_eq_true]
        have hlt : p - fr.c.n < next := by omega
        apply hfr.letVal
        rw [hinv.sync _ (by omega), hfr.slot p (by omega), hF _ hlt]
    | some p =>
      simp only [plainFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
      obtain ⟨hf, hp⟩ := hfit
      simp only [execS, Except.ok.injEq] at hexec
      subst hexec
      have hfl : f < cur.fields.length := by rw [hinv.flen]; exact hf
      have hval : (cur.fields.set f (Val.eval (fr.args ++ fr.F) (fr.a.fields.getD f .none)
          (.some p))).getD f .none = .some (Run.arg (fr.args ++ fr.F) p) := by
        simp [List.getD_eq_getElem?_getD, hfl, Val.eval]
      refine sim_known fr hfr f hf u U0 lets cur
        ⟨cur.fields.set f (Val.eval (fr.args ++ fr.F) (fr.a.fields.getD f .none) (.some p)),
          cur.dims⟩ L hinv (.some (.param (1 + p))) ?_ rfl (by simp) (set_frame cur f _) hfo
      intro U
      show _ = some ((cur.fields.set f _).getD f .none)
      rw [hval]
      apply hfr.agrees.same
      simp [eval, prefix_get _ _ _ _ (hfr.arg p hp), bind, Except.bind, pure, Except.pure]
    | appended p =>
      simp only [plainFits, decide_eq_true_eq] at hfit
      simp only [execS, Except.ok.injEq] at hexec
      subst hexec
      exact sim_unknown fr hfr f hfit u U0 hU0 lets cur _ L hinv rfl (by simp)
        (set_frame cur f _) hfo
    | removed p =>
      simp only [plainFits, decide_eq_true_eq] at hfit
      simp only [execS, Except.ok.injEq] at hexec
      subst hexec
      exact sim_unknown fr hfr f hfit u U0 hU0 lets cur _ L hinv rfl (by simp)
        (set_frame cur f _) hfo
  | append f p =>
    simp only [plainFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
    obtain ⟨⟨hf, hp⟩, hty⟩ := hfit
    simp only [execS, Except.ok.injEq] at hexec
    subst hexec
    have hfl : f < cur.fields.length := by rw [hinv.flen]; exact hf
    obtain ⟨items, hitems⟩ : ∃ items, fr.a.fields.getD f .none = .list items := by
      cases hc : fr.c.fields.getD f .bool with
      | list t => exact hfr.list f t hc
      | _ => rw [List.getD_eq_getElem?_getD] at hc; simp [hc] at hty
    refine sim_known fr hfr f hf u U0 lets cur
      ⟨cur.fields.set f (.list ((fr.a.fields.getD f .none).items ++ [Run.arg (fr.args ++ fr.F) p])),
        cur.dims⟩ L hinv (.append (.field (.param 0) f) (.param (1 + p))) ?_ rfl (by simp)
      (set_frame cur f _) hfo
    intro U
    show _ = some ((cur.fields.set f _).getD f .none)
    have hget : fr.a.fields[f]? = some (.list items) := by
      have : f < fr.a.fields.length := by rw [hfr.flen]; exact hf
      simpa [List.getD_eq_getElem?_getD, this] using hitems
    apply hfr.agrees.same
    simp [eval, prefix_get _ _ _ _ hfr.before, prefix_get _ _ _ _ (hfr.arg p hp), hget,
      Value.items, List.getD_eq_getElem?_getD, hfl, bind, Except.bind, pure, Except.pure]
  | remove f p =>
    simp only [plainFits, decide_eq_true_eq] at hfit
    simp only [execS] at hexec
    split at hexec
    · cases hexec
      exact sim_unknown fr hfr f hfit u U0 hU0 lets cur _ L hinv rfl (by simp)
        (set_frame cur f _) hfo
    · cases hexec
      exact sim_unknown fr hfr f hfit u U0 hU0 lets cur _ L hinv rfl rfl (fun _ _ => rfl) hfo
  | add l p =>
    simp only [plainFits, decide_eq_true_eq] at hfit
    simp only [execS] at hexec
    split at hexec
    · cases hexec
    · cases hexec
      obtain ⟨h1, h2, h3⟩ := setList_frame fr.r cur l
        (fr.r.entities fr.a l ++ [Run.arg (fr.args ++ fr.F) p])
      rw [← hfr.lists] at h3
      exact sim_unknown fr hfr _ hfit u U0 hU0 lets cur _ L hinv h1 h2 h3 hfo
  | drop l k g del rules =>
    simp only [plainFits, decide_eq_true_eq] at hfit
    simp only [execS] at hexec
    split at hexec
    · cases hexec
    · split at hexec
      · cases hexec
        obtain ⟨h1, h2, h3⟩ := setList_frame fr.r cur l _
        rw [← hfr.lists] at h3
        exact sim_unknown fr hfr _ hfit u U0 hU0 lets cur _ L hinv h1 h2 h3 hfo
      · cases hexec
  | atMove l k d ss t fill =>
    simp only [plainFits, decide_eq_true_eq] at hfit
    simp only [execS] at hexec
    split at hexec
    · cases hexec
    · split at hexec
      · cases hexec
        obtain ⟨h1, h2, h3⟩ := setList_frame fr.r cur l _
        rw [← hfr.lists] at h3
        exact sim_unknown fr hfr _ hfit u U0 hU0 lets cur _ L hinv h1 h2 h3 hfo
      · cases hexec
  | atSet l k f v =>
    simp only [plainFits, decide_eq_true_eq] at hfit
    simp only [execS] at hexec
    split at hexec
    · cases hexec
    · cases hexec
      obtain ⟨h1, h2, h3⟩ := setList_frame fr.r cur l _
      rw [← hfr.lists] at h3
      exact sim_unknown fr hfr _ hfit u U0 hU0 lets cur _ L hinv h1 h2 h3 hfo
  | forEach l body =>
    simp only [plainFits, decide_eq_true_eq] at hfit
    simp only [execS] at hexec
    split at hexec
    · cases hexec
    · cases hexec
      obtain ⟨h1, h2, h3⟩ := setList_frame fr.r cur l _
      rw [← hfr.lists] at h3
      exact sim_unknown fr hfr _ hfit u U0 hU0 lets cur _ L hinv h1 h2 h3 hfo
  | atE l k c =>
    simp only [plainFits, decide_eq_true_eq] at hfit
    simp only [execS] at hexec
    split at hexec
    · cases hexec
    · split at hexec
      · cases hexec
      · cases hexec
        obtain ⟨h1, h2, h3⟩ := setList_frame fr.r cur l _
        rw [← hfr.lists] at h3
        exact sim_unknown fr hfr _ hfit u U0 hU0 lets cur _ L hinv h1 h2 h3 hfo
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
  | .ifData k thn els, next, next', h => by
    simp only [fits] at h
    split at h
    · split at h
      · rename_i n1 h1
        exact Nat.le_trans (allFit_mono c thn next n1 h1) (allFit_mono c els n1 next' h)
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

/-! ## Unknown parameters -/

theorem stepR_ext (c : Ctx) (s : RStmt) (u : List (Option Nat)) :
    ∃ ks, (stepR c s u).2 = u ++ ks := by
  cases s with
  | set f v => cases v <;> simp [stepR, Ctx.unknownField]
  | _ => simp [stepR, Ctx.unknownField]

theorem cond_ext (c : Ctx) (cond : LExpr) (u : List (Option Nat)) :
    ∃ ks, (c.cond cond u).2 = u ++ ks := by
  unfold Ctx.cond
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
  | .ifData k thn els, u => by
    obtain ⟨k2, h2⟩ := stepDs_ext c thn u
    obtain ⟨k3, h3⟩ := stepDs_ext c els (stepDs c thn u).2
    have e : (stepD c (.ifData k thn els) u).2 = (stepDs c els (stepDs c thn u).2).2 := by
      simp [stepD]
    exact ⟨k2 ++ k3, by rw [e, h3, h2]; simp⟩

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

/-- A condition of an `if`, as the step reads it: an expression with the
condition's value, perhaps after one more unknown parameter. -/
theorem cond_eval (fr : Frame) (hfr : fr.Ok) (cond : LExpr) (u : List (Option Nat))
    (U0 L : List Value) (hU0 : U0.length = u.length) :
    ∃ ks Ve, (fr.c.cond cond u).2 = u ++ ks ∧ Kinds fr.FO ks Ve ∧
      ∀ U2, fr.evalI (fr.P0 ++ (U0 ++ Ve ++ U2)) L (fr.c.cond cond u).1 =
        some (.bool (evalOn fr.r fr.a none cond)) := by
  unfold Ctx.cond
  split
  · rename_i e he
    refine ⟨[], [], by simp, .nil, ?_⟩
    intro U2
    apply hfr.agrees.same
    apply testExpr_eval fr.call _ L fr.r fr.a fr.c.dims fr.c.tag _ cond e he
    intro d hd
    simp [Ctx.tag, eval, prefix_get _ _ _ _ (hfr.tagv d hd)]
  · refine ⟨[none], [.bool (evalOn fr.r fr.a none cond)], by simp, .cons ⟨_, rfl⟩ .nil, ?_⟩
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
  | .ifData k thn els, next, next', lets, lets', rs, hfit, h => by
    simp only [fits] at hfit
    split at hfit
    · split at hfit
      · rename_i n1 h1
        simp only [work] at h
        split at h
        · exact workAll_frame c call P r a thn next n1 lets lets' rs h1 h
        · intro j hj
          exact workAll_frame c call P r a els n1 next' lets lets' rs hfit h j
            (Nat.lt_of_lt_of_le hj (allFit_mono c thn next n1 h1))
        · cases h
      · cases hfit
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

theorem stepD_ifData (c : Ctx) (k : Nat) (thn els : List DStmt) (u : List (Option Nat)) :
    stepD c (.ifData k thn els) u =
      ([.ifS (.letVal k) (stepDs c thn u).1 (stepDs c els (stepDs c thn u).2).1],
        (stepDs c els (stepDs c thn u).2).2) := by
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
      Inv fr lets cur L →
      SimR fr (stepD fr.c s u) u U0 L lets' cur'
  | .plain s0, next, next', u, U0, lets, lets', rs, cur, cur', L, hU0, hfit, hok, hw, hF, hx,
      hinv => by
    simp only [fits] at hfit
    split at hfit
    · rename_i hp
      simp only [Option.some.injEq] at hfit
      subst hfit
      simp only [work, Except.ok.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      rw [execSs_one] at hx
      exact sim_R fr hfr s0 next u U0 hU0 lets cur cur' L hp hok hF hx hinv
    · cases hfit
  | .letS k e, next, next', u, U0, lets, lets', rs, cur, cur', L, hU0, hfit, hok, hw, hF, hx,
      hinv => by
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
      hF, hx, hinv => by
    simp only [fits] at hfit
    split at hfit
    · rename_i n1 h1
      have hn1 := allFit_mono fr.c els n1 next' hfit
      obtain ⟨ks0, Ve, hu1, hK0, heval⟩ := cond_eval fr hfr cond u U0 L hU0
      rw [stepD_ite]
      simp only [work] at hw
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
            (fun j hj => hF j (by omega)) hx hinv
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
    · cases hfit
  | .ifData k thn els, next, next', u, U0, lets, lets', rs, cur, cur', L, hU0, hfit, hok, hw,
      hF, hx, hinv => by
    simp only [fits] at hfit
    split at hfit
    · rename_i hk
      split at hfit
      · rename_i n1 h1
        have hn1 := allFit_mono fr.c els n1 next' hfit
        rw [stepD_ifData]
        simp only [work] at hw
        split at hw
        · rename_i hkv
          have heval : ∀ U2, fr.evalI (fr.P0 ++ (U0 ++ [] ++ U2)) L (.letVal k) =
              some (.bool true) := fun U2 => hfr.letVal _ L k _ (hinv.lets k _ hkv)
          apply sim_if fr hfr _ u u [] U0 [] L lets' cur' hU0 (by simp) .nil true heval thn els
          · intro _ U0' hlen
            exact sim_Ds fr hfr thn next n1 _ U0' lets lets' rs cur cur' L hlen h1 (by omega) hw
              (fun j hj => hF j (by omega)) hx hinv
          · intro h; cases h
        · rename_i hkv
          have heval : ∀ U2, fr.evalI (fr.P0 ++ (U0 ++ [] ++ U2)) L (.letVal k) =
              some (.bool false) := fun U2 => hfr.letVal _ L k _ (hinv.lets k _ hkv)
          apply sim_if fr hfr _ u u [] U0 [] L lets' cur' hU0 (by simp) .nil false heval thn els
          · intro h; cases h
          · intro _ U0' hlen
            exact sim_Ds fr hfr els n1 next' _ U0' lets lets' rs cur cur' L hlen hfit hok hw hF hx
              hinv
        · cases hw
      · cases hfit
    · cases hfit

theorem sim_Ds (fr : Frame) (hfr : fr.Ok) :
    ∀ (ds : List DStmt) (next next' : Nat) (u : List (Option Nat)) (U0 lets lets' : List Value)
      (rs : List RStmt) (cur cur' : AggVal) (L : List Value),
      U0.length = u.length → allFit fr.c ds next = some next' → next' ≤ fr.c.ok →
      workAll fr.call fr.PW fr.r fr.a lets ds = .ok (lets', rs) →
      (∀ j, j < next' → fr.F.getD j .none = lets'.getD j .none) →
      execSs fr.r fr.a (fr.args ++ fr.F) rs cur = .ok cur' →
      Inv fr lets cur L →
      SimR fr (stepDs fr.c ds u) u U0 L lets' cur'
  | [], next, next', u, U0, lets, lets', rs, cur, cur', L, _, _, _, hw, _, hx, hinv => by
    simp only [workAll, Except.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    simp only [execSs, Except.ok.injEq] at hx
    subst hx
    exact ⟨[], [], L, by simp [stepDs], .nil, fun _ => by simp [stepDs, runSs], hinv⟩
  | s :: rest, next, next', u, U0, lets, lets', rs, cur, cur', L, hU0, hfit, hok, hw, hF, hx,
      hinv => by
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
                  hfit hr j hj) hx1 hinv)
            (stepDs fr.c rest)
          intro U0' L1 hlen hinv1
          exact sim_Ds fr hfr rest n1 next' _ U0' l1 _ more mid cur' L1 hlen hfit hok hr hF
            hx2 hinv1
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

/-- What a run of `execD` that gives an aggregate went through. -/
theorem execD_ok (call : Nat → List Value → Except Failure Value) (r : RAggregate)
    (act : RAction) (d : DAction) (a a' : AggVal) (args : List Value)
    (hdel : act.delete = false) (h : execD call r act d a args = .ok (some a')) :
    ∃ guards lets body,
      (act.guards.zip d.rules).mapM (dataGuard call
        (before r a :: (args ++ d.tests.map (fun c => Value.bool (evalOn r a none c))))) =
        .ok guards ∧
      guardsHold r a (guards ++ act.guards.drop d.rules.length) = true ∧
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
    · rename_i guards hg
      split at hp
      · rename_i hh
        simp only [Except.ok.injEq] at hp
        subst hp
        simp only [exec] at h
        have : guardsHold r a (guards ++ act.guards.drop d.rules.length) = false := by
          simpa using hh
        simp [this] at h
      · rename_i hh
        have hh' : guardsHold r a (guards ++ act.guards.drop d.rules.length) = true := by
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
              refine ⟨guards, lets, body, hg, hh', hw, ?_⟩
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
  | .ifData k thn els, next, next', h, hn => by
    simp only [fits] at h
    split at h
    · split at h
      · rename_i n1 h1
        exact allFit_le c els n1 next' h (allFit_le c thn next n1 h1 hn)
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

/-- **A proved change action keeps the invariants that read data**
(§7.44.2). When the step of the action is valid (what the prover proves),
every invariant holds before the action, and the action as `execD` runs it
gives an aggregate, then every invariant holds for that aggregate.

What the statement takes from elsewhere: `a` is an aggregate of the
action's type (`hflen`, `hdlen`, `hwf`, `hlist`), the invariants on states
hold of it (`hinvs`, the model checker's theorem), the fields keep what
`FO` says of them (`hfoa`, `hpres`), and `T` says of each parameter of the
step what the prover assumed (`hTP`, `hTU`). The action is one the
front end and the Lean audit accept (`hfit`, `hplain`). -/
theorem action_sound (call : Nat → List Value → Except Failure Value)
    (evalI : List Value → List Value → Expr → Option Value) (hI : Agrees call evalI)
    (T : Nat → Value → Prop) (FO : Nat → Value → Prop) (r : RAggregate) (fields : List Ty)
    (ok : Nat) (act : RAction) (d : DAction) (invariants : List LExpr) (rules : List DataRule)
    (a a' : AggVal) (args : List Value)
    (hdel : act.delete = false)
    (hfit : actionFits r fields args.length ok d = true)
    (hplain : rulesPlain r.dims.length rules = true)
    (hflen : a.fields.length = fields.length) (hdlen : a.dims.length = r.dims.length)
    (hwf : ∀ i dim, r.dims[i]? = some dim → stateOf a.dims i < dim.states.length)
    (hlist : ∀ f t, fields.getD f .bool = .list t → ∃ items, a.fields.getD f .none = .list items)
    (hfoa : ∀ f, FO f (a.fields.getD f .none))
    (hpres : ∀ args' s cur cur', execS r a args' s cur = .ok cur' →
      (∀ f, FO f (cur.fields.getD f .none)) → ∀ f, FO f (cur'.fields.getD f .none))
    (hinvs : ∀ x, x ∈ invariants → evalOn r a none x = true)
    (hrules : ∀ rule, rule ∈ rules → RuleOn evalI r rule a)
    (hTP : ∀ i v, (stepParams r a args d)[i]? = some v → T i v)
    (hTU : ∀ j k v, (stepDs (actionCtx r fields args.length ok d) d.body []).2[j]? = some k →
      KindOk FO k v → T ((stepParams r a args d).length + j) v)
    (hvalid : StepValid evalI T rules (actionStep r fields args.length ok act d invariants rules))
    (hrun : execD call r act d a args = .ok (some a')) :
    ∀ rule, rule ∈ rules → RuleOn evalI r rule a' := by
  obtain ⟨guards, lets, body, hg, hh, hw, hx⟩ := execD_ok call r act d a a' args hdel hrun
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
    list := hlist
    lists := rfl
    dims := rfl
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
      simp [List.getD_eq_getElem?_getD, hfa]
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
      (fun _ _ => rfl) hx hinv0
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
      (actionStep r fields args.length ok act d invariants rules).body = some L' := by
    have hb : (actionStep r fields args.length ok act d invariants rules).body =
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
  have hguard : ∀ g, g ∈ guards ++ act.guards.drop d.rules.length → evalOn r a none g = true :=
    fun g hg' => List.all_eq_true.mp hh g hg'
  have hreq : ∀ e, e ∈ (actionStep r fields args.length ok act d invariants rules).requires →
      evalI (PW ++ tagVals ++ U1) [] e = some (.bool true) := by
    intro e he
    simp only [actionStep, List.mem_append] at he
    rcases he with ((((hr | ht) | hg') | hl) | hk)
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
      obtain ⟨⟨g, rl⟩, hm, hge⟩ := hg'
      obtain ⟨y, hy, hdg⟩ := mapM_ok_mem _ _ _ hg (g, rl) hm
      cases rl with
      | none =>
        simp only at hge
        simp only [dataGuard, Except.ok.injEq] at hdg
        subst hdg
        apply hI.same
        rw [hte _ _ hge, hguard _ (by simp [hy])]
      | some e0 =>
        simp only [Option.some.injEq] at hge
        subst hge
        cases hev : eval call (before r a :: (args ++ d.tests.map fun c =>
            Value.bool (evalOn r a none c))) [] e0 with
        | error f => simp [dataGuard, hev, bind, Except.bind] at hdg
        | ok v =>
          cases v <;> simp [dataGuard, hev, bind, Except.bind, pure, Except.pure] at hdg
          rename_i b
          subst hdg
          have hb := hguard (.lit b) (by simp [hy])
          simp only [evalOn] at hb
          subst hb
          have := hI _ [] e0 (.bool true) (d.reads.map (·.value a) ++ tagVals ++ U1) [] hev
            (fun _ _ h => h)
          simpa [PW, List.append_assoc] using this
    · simp only [List.mem_filterMap] at hl
      obtain ⟨g, hgm, hge⟩ := hl
      apply hI.same
      rw [hte g e hge, hguard g (by simp [hgm])]
    · simp only [List.mem_filterMap] at hk
      obtain ⟨x, hxm, hxe⟩ := hk
      apply hI.same
      rw [hte x e hxe, hinvs x hxm]
  have hholds : ∀ h, h ∈ (actionStep r fields args.length ok act d invariants rules).holds →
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
  have hokL : L'[(actionStep r fields args.length ok act d invariants rules).ok]? =
      some (.bool true) := hinv.ok
  intro rule hrule
  obtain ⟨i, hi, hmem⟩ := rulesAt_mem c.dims rules
    ((List.range fields.length).map fun k => .letVal (c.fieldSlot k))
    (fun i => .letVal (c.tagSlot i)) rule hrule
  obtain ⟨vals, hvals, htrue⟩ := hvalid (PW ++ tagVals ++ U1) hparams hreq hholds L' hrunall hokL _
    (show _ ∈ (actionStep r fields args.length ok act d invariants rules).goals from hmem)
  have hfa : argsI evalI (PW ++ tagVals ++ U1) L'
      ((List.range fields.length).map fun k => .letVal (c.fieldSlot k)) = some a'.fields := by
    have := argsI_map call evalI hI (PW ++ tagVals ++ U1) L' (fun k => Expr.letVal (c.fieldSlot k))
      (fun k => a'.fields.getD k .none) (List.range fields.length) (by
        intro k hk
        have hk' : k < fr.c.fields.length := by simpa using hk
        have := hinv.field k hk'
        simp only [eval]
        rw [show c.fieldSlot k = fr.c.fieldSlot k from rfl, this])
    rw [this, map_getD_range _ _ (show a'.fields.length = fields.length from hinv.flen)]
  have hta := tests_eval call evalI hI (PW ++ tagVals ++ U1) L' r a' c.dims
    (fun i => .letVal (c.tagSlot i))
    (fun i hi => by
      simp only [eval]
      rw [show c.tagSlot i = fr.c.tagSlot i from rfl, hinv.tag i hi])
    rule.tests (List.all_eq_true.mp hplain rule hrule)
  have hall := argsI_append evalI (PW ++ tagVals ++ U1) L' _ _ _ _ hfa hta
  dsimp only at hvals
  rw [hall] at hvals
  simp only [Option.some.injEq] at hvals
  subst hvals
  rw [hi] at htrue
  exact htrue

end Entia.Verify
