import Entia.Core.VerifySound
import Entia.Core.ExprMono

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
  keys : fr.c.keys = fr.r.lists.map (·.2.key)
  /-- Every item of an owned list before the step is an entity. -/
  ents : ∀ l v, v ∈ fr.r.entities fr.a l → v.toEnt.toValue = v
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

/-! ## Owned lists (§7.45.9) -/

/-- An owned list in range: its field, its entity, and what the step reads
of them. -/
theorem Frame.Ok.owned {fr : Frame} (hfr : fr.Ok) (l : Nat) (hl : l < fr.c.lists.length) :
    ∃ field ent, fr.r.lists[l]? = some (field, ent) ∧ fr.c.lists.getD l 0 = field ∧
      fr.c.keys.getD l 0 = ent.key ∧ fr.r.entity l = ent := by
  have hl' : l < fr.r.lists.length := by
    have := congrArg List.length hfr.lists; simp at this; omega
  refine ⟨(fr.r.lists[l]).1, (fr.r.lists[l]).2, by simp [hl'], ?_, ?_, ?_⟩
  · rw [hfr.lists]; simp [List.getD_eq_getElem?_getD, hl']
  · rw [hfr.keys]; simp [List.getD_eq_getElem?_getD, hl']
  · simp [RAggregate.entity, List.getD_eq_getElem?_getD, hl']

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

/-- The position the step finds is the one `findKey` finds. -/
theorem Frame.Ok.evalFind {fr : Frame} (hfr : fr.Ok) (P L : List Value)
    (hpre : ∀ (i : Nat) (v : Value), fr.P0[i]? = some v → P[i]? = some v) (l k field : Nat) (ent : REntity)
    (hrl : fr.r.lists[l]? = some (field, ent)) (hcl : fr.c.lists.getD l 0 = field)
    (hck : fr.c.keys.getD l 0 = ent.key) (hf : field < fr.c.fields.length) (hk : k < fr.c.n) :
    eval fr.call P L (fr.c.find l k) =
      .ok (.int (match findKey ent (fr.r.entities fr.a l) (Run.arg (fr.args ++ fr.F) k) with
        | some i => ((i : Nat) : Int)
        | none => -1)) := by
  have hf' : field < fr.a.fields.length := by rw [hfr.flen]; exact hf
  have h0 : P[0]? = some (.record fr.r.name fr.a.fields) := hpre _ _ hfr.before
  have hget : fr.a.fields[field]? = some (fr.a.fields.getD field .none) := by
    simp [List.getD_eq_getElem?_getD, hf']
  have hkey := hpre _ _ (hfr.arg k hk)
  unfold Ctx.find Ctx.before
  rw [hcl, hck, entities_of hrl]
  simp only [eval, h0, hget, hkey, findKey, bind, Except.bind, pure, Except.pure]
  cases findIdx (fun v => (v.toEnt.fields.getD ent.key .none).eq (Run.arg (fr.args ++ fr.F) k))
    (fr.a.fields.getD field .none).items <;> rfl

theorem findIdx_lt {α : Type} (p : α → Bool) : ∀ (xs : List α) (i : Nat),
    findIdx p xs = some i → i < xs.length
  | [], i, h => by simp [findIdx] at h
  | x :: xs, i, h => by
    simp only [findIdx] at h
    split at h
    · cases h; simp
    · cases hi : findIdx p xs with
      | none => simp [hi] at h
      | some j =>
        simp [hi] at h
        have := findIdx_lt p xs j hi
        simp; omega

/-- `if found` whose condition holds runs its first branch. -/
theorem sim_ifT (fr : Frame) (cond : Expr) (T F : List SStmt) (u : List (Option Nat))
    (U0 L lets : List Value) (cur' : AggVal)
    (hc : ∀ U, fr.evalI (fr.P0 ++ U) L cond = some (.bool true))
    (h : SimR fr (T, u) u U0 L lets cur') : SimR fr ([.ifS cond T F], u) u U0 L lets cur' := by
  obtain ⟨ks, U1, L', hk, hkinds, hrun, hinv⟩ := h
  refine ⟨ks, U1, L', hk, hkinds, fun U2 => ?_, hinv⟩
  show runSs fr.evalI _ L [.ifS cond T F] = _
  simp only [runSs, runS, hc, hrun U2]

/-- `Value.eq v true` is what the run reads a value worked out for a
condition on data as (`Entia.Run.atomOf`). -/
theorem eq_true_atom (v : Value) :
    Value.eq v (.bool true) = (match v with | .bool b => b | _ => false) := by
  cases v <;> simp [Value.eq]

/-- What the value `data` gives a condition on data (§7.56) evaluates to
is what the run's oracle `o` says of it. -/
def DataOk (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (data : Nat → Nat → Option Expr) (o : LExpr → Bool) : Prop :=
  ∀ l p e, data l p = some e →
    ∃ v, eval call params lets e = .ok v ∧ o (.data l p) = Value.eq v (.bool true)

theorem memberTest_eval (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (r : RAggregate) (a : AggVal) (dims : Nat) (line : List DimVal) (tag lineE : Nat → Expr)
    (data : Nat → Nat → Option Expr) (o : LExpr → Bool)
    (htag : ∀ d, d < dims → eval call params lets (tag d) = .ok (.int (stateOf a.dims d)))
    (hline : ∀ d, eval call params lets (lineE d) = .ok (.int (stateOf line d)))
    (hdata : DataOk call params lets data o) :
    ∀ (t : LExpr) (e : Expr), memberDims dims t = true → memberTest tag (some lineE) data t = some e →
      eval call params lets e = .ok (.bool (evalOn r a (some line) (t.fill o)))
  | .is d ss, e, hd, h => by
    simp only [memberTest, Option.some.injEq] at h
    subst h
    simp only [memberDims, decide_eq_true_eq] at hd
    simpa [evalOn, LExpr.fill] using isAny_eval call params lets (tag d) _ (htag d hd) ss
  | .line d ss, e, _, h => by
    simp only [memberTest, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [evalOn, LExpr.fill] using isAny_eval call params lets (lineE d) _ (hline d) ss
  | .lit b, e, _, h => by
    simp only [memberTest, Option.some.injEq] at h
    subst h
    simp [eval, evalOn, LExpr.fill]
  | .data l p, e, _, h => by
    simp only [memberTest, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    obtain ⟨v, hv, ho⟩ := hdata l p x hx
    simp [eval, hv, evalOn, LExpr.fill, ho, bind, Except.bind, pure, Except.pure]
  | .value _, _, hd, _ => by simp [memberDims] at hd
  | .not t, e, hd, h => by
    simp only [memberTest, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    simp only [memberDims] at hd
    simp [eval, memberTest_eval call params lets r a dims line tag lineE data o htag hline hdata
      t x hd hx, evalOn, LExpr.fill, bind, Except.bind, pure, Except.pure]
  | .and t u, e, hd, h => by
    simp only [memberDims, Bool.and_eq_true] at hd
    simp only [memberTest] at h
    split at h
    · rename_i x y hx hy
      simp only [Option.some.injEq] at h
      subst h
      have h1 := memberTest_eval call params lets r a dims line tag lineE data o htag hline hdata
        t x hd.1 hx
      have h2 := memberTest_eval call params lets r a dims line tag lineE data o htag hline hdata
        u y hd.2 hy
      cases h3 : evalOn r a (some line) (t.fill o) <;>
        cases h4 : evalOn r a (some line) (u.fill o) <;>
        simp [eval, h1, h2, h3, h4, evalOn, LExpr.fill, bind, Except.bind, pure, Except.pure]
    · cases h
  | .or t u, e, hd, h => by
    simp only [memberDims, Bool.and_eq_true] at hd
    simp only [memberTest] at h
    split at h
    · rename_i x y hx hy
      simp only [Option.some.injEq] at h
      subst h
      have h1 := memberTest_eval call params lets r a dims line tag lineE data o htag hline hdata
        t x hd.1 hx
      have h2 := memberTest_eval call params lets r a dims line tag lineE data o htag hline hdata
        u y hd.2 hy
      cases h3 : evalOn r a (some line) (t.fill o) <;>
        cases h4 : evalOn r a (some line) (u.fill o) <;>
        simp [eval, h1, h2, h3, h4, evalOn, LExpr.fill, bind, Except.bind, pure, Except.pure]
    · cases h
  | .all _ _ _, e, _, h => by simp [memberTest] at h
  | .any _ _ _, e, _, h => by simp [memberTest] at h
  | .each _ _, e, _, h => by simp [memberTest] at h
  | .sub _ _ _ _, e, _, h => by simp [memberTest] at h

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

theorem topTest_eval (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (r : RAggregate) (a : AggVal) (dims eDims : Nat) (tag : Nat → Expr)
    (data : Nat → Nat → Option Expr) (hnone : ∀ l p, data l p = none) (o : LExpr → Bool)
    (htag : ∀ d, d < dims → eval call params lets (tag d) = .ok (.int (stateOf a.dims d)))
    (quant : LExpr → Option Expr)
    (hq : ∀ q x, quant q = some x → eval call params lets x = .ok (.bool (evalOn r a none q))) :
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
    simp [eval, topTest_eval call params lets r a dims eDims tag data hnone o htag quant hq t x hd
      (fun k hk => hv k (by simpa [LExpr.subs] using hk)) hx, evalOn, LExpr.fill, bind,
      Except.bind, pure, Except.pure]
  | .and t u, e, hd, hv, h => by
    simp only [condOk, Bool.and_eq_true] at hd
    simp only [memberTest] at h
    split at h
    · rename_i x y hx hy
      simp only [Option.some.injEq] at h
      subst h
      have h1 := topTest_eval call params lets r a dims eDims tag data hnone o htag quant hq t x hd.1
        (fun k hk => hv k (by simp [LExpr.subs, hk])) hx
      have h2 := topTest_eval call params lets r a dims eDims tag data hnone o htag quant hq u y hd.2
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
      have h1 := topTest_eval call params lets r a dims eDims tag data hnone o htag quant hq t x hd.1
        (fun k hk => hv k (by simp [LExpr.subs, hk])) hx
      have h2 := topTest_eval call params lets r a dims eDims tag data hnone o htag quant hq u y hd.2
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
  | .sub _ _ _ _, e, _, _, h => by simp [memberTest] at h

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

/-- What a value given in a member is, read one parameter further on. -/
theorem Frame.Ok.inner {fr : Frame} (hfr : fr.Ok) {lets : List Value} {cur : AggVal}
    {L : List Value} (hinv : Inv fr lets cur L) (next : Nat) (hnext : next ≤ fr.c.ok)
    (hF : ∀ j, j < next → fr.F.getD j .none = lets.getD j .none)
    (v : Val) (hv : valFits fr.c next v = true) (e2 : Expr) (he2 : fr.c.inner v = some e2)
    (x : Value) (U : List Value) (old : Value) :
    eval fr.call (x :: (fr.P0 ++ U)) L e2 = .ok (Val.eval (fr.args ++ fr.F) old v) := by
  cases v with
  | param p =>
    simp only [Ctx.inner, Option.some.injEq] at he2
    subst he2
    simp only [valFits, Bool.or_eq_true, decide_eq_true_eq] at hv
    by_cases hpn : p < fr.c.n
    · simp only [hpn, if_pos]
      have := prefix_get _ U _ _ (hfr.arg p hpn)
      simp [eval, Val.eval, show 2 + p = (1 + p) + 1 by omega, this]
    · simp only [hpn, if_neg, not_false_eq_true]
      have hlt : p - fr.c.n < next := by omega
      have hL : L[p - fr.c.n]? = some (Run.arg (fr.args ++ fr.F) p) := by
        rw [hinv.sync _ (by omega), hfr.slot p (by omega), hF _ hlt]
      simp [eval, Val.eval, hL]
  | some p =>
    simp only [Ctx.inner, Option.some.injEq] at he2
    subst he2
    simp only [valFits, decide_eq_true_eq] at hv
    have := prefix_get _ U _ _ (hfr.arg p hv)
    simp [eval, Val.eval, show 2 + p = (1 + p) + 1 by omega, this, bind, Except.bind,
      pure, Except.pure]
  | appended p => simp [Ctx.inner] at he2
  | removed p => simp [Ctx.inner] at he2

theorem fillFields_nil (decl : List Dimension) (old : List DimVal) (args : List Value)
    (pick : Nat → Nat → Value) (dim target : Nat) :
    fillFields decl old args pick dim target [] = [] := by
  unfold fillFields
  simp

mutual
/-- What `oneItem` makes of a member of `for each` is the entity the member
leaves (§7.45.9); `v` is the entity before the step. -/
theorem oneItem_sim {fr : Frame} (hfr : fr.Ok) {lets : List Value} {acur : AggVal}
    {L : List Value} (hinv : Inv fr lets acur L) (next : Nat) (hnext : next ≤ fr.c.ok)
    (hF : ∀ j, j < next → fr.F.getD j .none = lets.getD j .none)
    (ent : REntity) (v : Value) (U : List Value) (l0 : Nat) (vals : List (Nat × Expr))
    (hvals : ∀ k e, vals.lookup k = some e → eval fr.call (v :: (fr.P0 ++ U)) L e =
      .ok (fr.r.loopValue fr.a l0 (Run.arg (fr.args ++ fr.F) (fr.c.n + k))
        v.toEnt.toValue)) :
    ∀ (s : EStmt) (item item' : Expr) (cur cur' : Ent),
      oneFits fr.c next s = true → oneItem fr.c l0 vals s item = some item' →
      execE fr.r ent fr.a (fr.args ++ fr.F) v.toEnt s cur = .ok cur' →
      eval fr.call (v :: (fr.P0 ++ U)) L item = .ok cur.toValue →
      eval fr.call (v :: (fr.P0 ++ U)) L item' = .ok cur'.toValue
  | .set f val, item, item', cur, cur', hfit, hone, hexec, hitem => by
    simp only [oneFits] at hfit
    simp only [oneItem, Option.map_eq_some_iff] at hone
    obtain ⟨e2, he2, rfl⟩ := hone
    simp only [execE, Except.ok.injEq] at hexec
    subst hexec
    have hval := hfr.inner hinv next hnext hF val hfit e2 he2 v U (v.toEnt.fields.getD f .none)
    simp [eval, hitem, evalFields, hval, bind, Except.bind, pure, Except.pure, replaceFields,
      Value.toEnt, Ent.toValue]
  | .setEach f l p, item, item', cur, cur', _, hone, hexec, hitem => by
    simp only [oneItem] at hone
    split at hone
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨rfl, hp⟩ := hc
      simp only [Option.map_eq_some_iff] at hone
      obtain ⟨e, he, rfl⟩ := hone
      simp only [execE, Except.ok.injEq] at hexec
      subst hexec
      have hval := hvals _ e he
      rw [show fr.c.n + (p - fr.c.n) = p by omega] at hval
      simp [eval, hitem, evalFields, hval, bind, Except.bind, pure, Except.pure, replaceFields,
        Value.toEnt, Ent.toValue]
    · cases hone
  | .move d ss t fill, item, item', cur, cur', _, hone, hexec, hitem => by
    simp only [oneItem] at hone
    split at hone
    · rename_i hfill
      simp only [Option.some.injEq] at hone
      subst hone
      have hfill' : fill = [] := by simpa using hfill
      subst hfill'
      have hst : eval fr.call (v :: (fr.P0 ++ U)) L (.entityState (.param 0) d) =
          .ok (.int (stateOf v.toEnt.dims d)) := by
        simp [eval, bind, Except.bind, pure, Except.pure]
      have hany := isAny_eval fr.call (v :: (fr.P0 ++ U)) L _ _ hst ss
      simp only [execE] at hexec
      split at hexec
      · rename_i hsrc
        simp only [Except.ok.injEq] at hexec
        subst hexec
        rw [hsrc] at hany
        simp [eval, hany, hitem, setDim, fillFields_nil, Value.toEnt, Ent.toValue,
          bind, Except.bind, pure, Except.pure]
      · rename_i hsrc
        simp only [Except.ok.injEq] at hexec
        subst hexec
        simp only [Bool.not_eq_true] at hsrc
        rw [hsrc] at hany
        simp [eval, hany, hitem, bind, Except.bind, pure, Except.pure]
    · cases hone
  | .ite cond thn els, item, item', cur, cur', hfit, hone, hexec, hitem => by
    simp only [oneFits, Bool.and_eq_true] at hfit
    obtain ⟨⟨hdims, hthn⟩, hels⟩ := hfit
    simp only [oneItem] at hone
    split at hone
    · rename_i e a b he ha hb
      simp only [Option.some.injEq] at hone
      subst hone
      have hcond := memberTest_eval fr.call (v :: (fr.P0 ++ U)) L fr.r fr.a fr.c.dims v.toEnt.dims
        (fun d => .param (1 + fr.c.tags + d)) (fun d => .entityState (.param 0) d) _
        (atomOf fr.r fr.a (fr.args ++ fr.F) ent v.toEnt)
        (fun d hd => by
          have := prefix_get _ U _ _ (hfr.tagv d hd)
          simp [eval, show 1 + fr.c.tags + d = (fr.c.tags + d) + 1 by omega, this])
        (fun d => by simp [eval, bind, Except.bind, pure, Except.pure])
        (by
          intro l p x hx
          by_cases hc : (l == l0 && fr.c.n ≤ p) = true
          · simp only [hc, _root_.if_true] at hx
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            obtain ⟨rfl, hp⟩ := hc
            refine ⟨_, hvals _ x hx, ?_⟩
            rw [eq_true_atom, show fr.c.n + (p - fr.c.n) = p by omega]
            rfl
          · simp only [hc, Bool.false_eq_true, _root_.if_false] at hx
            cases hx)
        cond e hdims.1 he
      simp only [execE] at hexec
      split at hexec
      · rename_i hc
        have := eachItem_sim hfr hinv next hnext hF ent v U l0 vals hvals thn item a cur cur' hthn ha
          hexec hitem
        simp [eval, hcond, hc, this, bind, Except.bind]
      · rename_i hc
        simp only [Bool.not_eq_true] at hc
        have := eachItem_sim hfr hinv next hnext hF ent v U l0 vals hvals els item b cur cur' hels hb
          hexec hitem
        simp [eval, hcond, hc, this, bind, Except.bind]
    · cases hone
  | .fail _ _, _, _, _, _, _, hone, _, _ => by simp [oneItem] at hone
  | .add _ _, _, _, _, _, _, hone, _, _ => by simp [oneItem] at hone
  | .drop _ _ _ _ _, _, _, _, _, _, hone, _, _ => by simp [oneItem] at hone
  | .atMove _ _ _ _ _ _, _, _, _, _, _, hone, _, _ => by simp [oneItem] at hone
  | .byKey _ _ _, _, _, _, _, _, hone, _, _ => by simp [oneItem] at hone
  | .forEach _ _, _, _, _, _, _, hone, _, _ => by simp [oneItem] at hone

theorem eachItem_sim {fr : Frame} (hfr : fr.Ok) {lets : List Value} {acur : AggVal}
    {L : List Value} (hinv : Inv fr lets acur L) (next : Nat) (hnext : next ≤ fr.c.ok)
    (hF : ∀ j, j < next → fr.F.getD j .none = lets.getD j .none)
    (ent : REntity) (v : Value) (U : List Value) (l0 : Nat) (vals : List (Nat × Expr))
    (hvals : ∀ k e, vals.lookup k = some e → eval fr.call (v :: (fr.P0 ++ U)) L e =
      .ok (fr.r.loopValue fr.a l0 (Run.arg (fr.args ++ fr.F) (fr.c.n + k))
        v.toEnt.toValue)) :
    ∀ (body : List EStmt) (item item' : Expr) (cur cur' : Ent),
      eachFits fr.c next body = true → eachItem fr.c l0 vals body item = some item' →
      execEs fr.r ent fr.a (fr.args ++ fr.F) v.toEnt body cur = .ok cur' →
      eval fr.call (v :: (fr.P0 ++ U)) L item = .ok cur.toValue →
      eval fr.call (v :: (fr.P0 ++ U)) L item' = .ok cur'.toValue
  | [], item, item', cur, cur', _, hone, hexec, hitem => by
    simp only [eachItem, Option.some.injEq] at hone
    simp only [execEs, Except.ok.injEq] at hexec
    subst hone hexec
    exact hitem
  | s :: rest, item, item', cur, cur', hfit, hone, hexec, hitem => by
    simp only [eachFits, Bool.and_eq_true] at hfit
    simp only [eachItem] at hone
    split at hone
    · rename_i i1 h1
      simp only [execEs] at hexec
      split at hexec
      · rename_i mid hmid
        have := oneItem_sim hfr hinv next hnext hF ent v U l0 vals hvals s item i1 cur mid hfit.1 h1
          hmid hitem
        exact eachItem_sim hfr hinv next hnext hF ent v U l0 vals hvals rest i1 item' mid cur' hfit.2
          hone hexec this
      · cases hexec
    · cases hone
end

/-- `for each` over the list before the step is `listMap` of the entity
`eachItem` makes. -/
theorem eachEntity_map {fr : Frame} (hfr : fr.Ok) {lets : List Value} {acur : AggVal}
    {L : List Value} (hinv : Inv fr lets acur L) (next : Nat) (hnext : next ≤ fr.c.ok)
    (hF : ∀ j, j < next → fr.F.getD j .none = lets.getD j .none)
    (ent : REntity) (U : List Value) (body : List EStmt) (item : Expr) (l0 : Nat)
    (vals : List (Nat × Expr))
    (hfit : eachFits fr.c next body = true) (hitem : eachItem fr.c l0 vals body (.param 0) = some item) :
    ∀ (vs out : List Value), (∀ w, w ∈ vs → w.toEnt.toValue = w) →
      (∀ w, w ∈ vs → ∀ k e, vals.lookup k = some e → eval fr.call (w :: (fr.P0 ++ U)) L e =
        .ok (fr.r.loopValue fr.a l0 (Run.arg (fr.args ++ fr.F) (fr.c.n + k))
          w.toEnt.toValue)) →
      eachEntity fr.r ent fr.a (fr.args ++ fr.F) body vs = .ok out →
      vs.mapM (fun w => eval fr.call (w :: (fr.P0 ++ U)) L item) = .ok out
  | [], out, _, _, h => by
    simp only [eachEntity, Except.ok.injEq] at h
    subst h
    rfl
  | w :: rest, out, hw, hv, h => by
    simp only [eachEntity] at h
    split at h
    · cases h
    · rename_i e he
      split at h
      · cases h
      · rename_i done hdone
        simp only [Except.ok.injEq] at h
        subst h
        have h0 : eval fr.call (w :: (fr.P0 ++ U)) L (.param 0) = .ok w.toEnt.toValue := by
          rw [hw w (by simp)]
          simp [eval]
        have h1 := eachItem_sim hfr hinv next hnext hF ent w U l0 vals (hv w (by simp)) body
          (.param 0) item w.toEnt e hfit hitem he h0
        have h2 := eachEntity_map hfr hinv next hnext hF ent U body item l0 vals hfit hitem rest done
          (fun x hx => hw x (by simp [hx])) (fun x hx => hv x (by simp [hx])) hdone
        simp [List.mapM_cons, h1, h2, bind, Except.bind, pure, Except.pure]

/-- A `for each` and its statement in the step; `vals` are the values
worked out for its entities (§7.12.13), which the step reads right. -/
theorem sim_forEach (fr : Frame) (hfr : fr.Ok) (l : Nat) (vals : List (Nat × Expr))
    (body : List EStmt) (next : Nat) (u : List (Option Nat))
    (U0 : List Value) (hU0 : U0.length = u.length) (lets : List Value) (cur cur' : AggVal)
    (L : List Value) (hfit : plainFits fr.c next (.forEach l body) = true) (hnext : next ≤ fr.c.ok)
    (hF : ∀ j, j < next → fr.F.getD j .none = lets.getD j .none)
    (hexec : execS fr.r fr.a (fr.args ++ fr.F) (.forEach l body) cur = .ok cur')
    (hinv : Inv fr lets cur L)
    (hvals : ∀ U, ∀ w, w ∈ fr.r.entities fr.a l → ∀ k e, vals.lookup k = some e →
      eval fr.call (w :: (fr.P0 ++ U)) L e =
        .ok (pickEach (fr.r.entities fr.a l) (Run.arg (fr.args ++ fr.F) (fr.c.n + k)).items
          w.toEnt.toValue)) :
    SimR fr (fr.c.forEachStep l vals body u) u U0 L lets cur' := by
  have hfo := hfr.pres _ cur cur' hexec hinv.fo
  simp only [plainFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
  obtain ⟨⟨hf, hl⟩, hbody⟩ := hfit
  obtain ⟨field, ent, hrl, hcl, hck, hent⟩ := hfr.owned l hl
  rw [hcl] at hf
  simp only [execS] at hexec
  rw [hent] at hexec
  split at hexec
  · cases hexec
  · rename_i items heach
    cases hexec
    rw [setList_of hrl] at hfo ⊢
    unfold Ctx.forEachStep
    cases hit : eachItem fr.c l vals body (.param 0) with
    | none =>
      simp only [hcl]
      exact sim_unknown fr hfr field hf u U0 hU0 lets cur _ L hinv rfl (by simp)
        (set_frame cur field _) hfo
    | some item =>
      simp only [hcl]
      refine sim_known fr hfr field hf u U0 lets cur _ L hinv _ ?_ rfl (by simp)
        (set_frame cur field _) hfo
      intro U
      apply hfr.agrees.same
      have hll : l < fr.r.lists.length := (List.getElem?_eq_some_iff.1 hrl).1
      have hmap := eachEntity_map hfr hinv next hnext hF ent U body item l vals hbody hit
        (fr.r.entities fr.a l) items (hfr.ents l)
        (fun w hw k e hk => by rw [loopValue_list hll]; exact hvals U w hw k e hk)
        heach
      rw [entities_of hrl] at hmap
      have hb := hfr.evalBefore (fr.P0 ++ U) L (fun i v h => prefix_get _ _ _ _ h) field hf
      have hfl : field < cur.fields.length := by rw [hinv.flen]; exact hf
      unfold Ctx.before
      rw [hcl]
      have hlm : eval fr.call (fr.P0 ++ U) L (.listMap (.field (.param 0) field) item) =
          .ok (.list items) := by
        unfold eval
        rw [hb]
        simp only [bind, Except.bind, hmap, pure, Except.pure]
      rw [hlm]
      simp [List.getD_eq_getElem?_getD, hfl]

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
    simp only [plainFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
    obtain ⟨⟨⟨hf, hl⟩, hp⟩, hty⟩ := hfit
    obtain ⟨field, ent, hrl, hcl, hck, hent⟩ := hfr.owned l hl
    rw [hcl] at hf hty
    obtain ⟨items, hitems⟩ : ∃ items, fr.a.fields.getD field .none = .list items := by
      cases hc : fr.c.fields.getD field .bool with
      | list t => exact hfr.list field t hc
      | _ => rw [hc] at hty; simp at hty
    simp only [execS] at hexec
    split at hexec
    · cases hexec
    · cases hexec
      rw [setList_of hrl] at hfo ⊢
      have hfl : field < cur.fields.length := by rw [hinv.flen]; exact hf
      simp only [stepR, Ctx.before, hcl]
      refine sim_known fr hfr field hf u U0 lets cur _ L hinv _ ?_ rfl (by simp)
        (set_frame cur field _) hfo
      intro U
      apply hfr.agrees.same
      have hf' : field < fr.a.fields.length := by rw [hfr.flen]; exact hf
      have h0 := prefix_get _ U _ _ hfr.before
      have hget : fr.a.fields[field]? = some (.list items) := by
        rw [← hitems]; simp [List.getD_eq_getElem?_getD, hf']
      simp [eval, h0, hget, prefix_get _ _ _ _ (hfr.arg p hp), entities_of hrl, Value.items,
        List.getD_eq_getElem?_getD, hfl, bind, Except.bind, pure, Except.pure]
  | drop l k g del rules =>
    simp only [plainFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
    obtain ⟨⟨hf, hl⟩, hk⟩ := hfit
    obtain ⟨field, ent, hrl, hcl, hck, hent⟩ := hfr.owned l hl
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
        have hfd : ∀ U, eval fr.call (fr.P0 ++ U) L (fr.c.find l k) = .ok (.int ((i : Nat) : Int)) :=
          fun U => by
            rw [hfr.evalFind (fr.P0 ++ U) L (fun i v h => prefix_get _ _ _ _ h) l k field ent hrl hcl
              hck hf hk, hfind]
        simp only [stepR]
        refine sim_ifT fr _ _ _ u U0 L lets _ (fun U => hfr.agrees.same ?_) ?_
        · simp [found, eval, hfd, bind, Except.bind, pure, Except.pure, OrderOp.holds]
        · simp only [Ctx.before, hcl]
          refine sim_known fr hfr field hf u U0 lets cur _ L hinv _ ?_ rfl (by simp)
            (set_frame cur field _) hfo
          intro U
          apply hfr.agrees.same
          have hf' : field < fr.a.fields.length := by rw [hfr.flen]; exact hf
          have h0 := prefix_get _ U _ _ hfr.before
          have hget : fr.a.fields[field]? = some (fr.a.fields.getD field .none) := by
            simp [List.getD_eq_getElem?_getD, hf']
          simp only [eval, h0, hget, hfd U, entities_of hrl, bind, Except.bind, pure, Except.pure]
          have hi : (((i : Nat) : Int)).toNat = i := by omega
          rw [hi]
          simp [List.getD_eq_getElem?_getD, hfl]
      · cases hexec
  | atMove l k d ss t fill =>
    simp only [plainFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
    obtain ⟨⟨hf, hl⟩, hk⟩ := hfit
    obtain ⟨field, ent, hrl, hcl, hck, hent⟩ := hfr.owned l hl
    rw [hcl] at hf
    simp only [execS] at hexec
    rw [hent] at hexec
    split at hexec
    · cases hexec
    · rename_i i hfind
      split at hexec
      · rename_i hsrc
        cases hexec
        rw [setList_of hrl] at hfo ⊢
        have hfl : field < cur.fields.length := by rw [hinv.flen]; exact hf
        have hf' : field < fr.a.fields.length := by rw [hfr.flen]; exact hf
        have hfdP : ∀ (P : List Value), (∀ (j : Nat) (v : Value), fr.P0[j]? = some v → P[j]? = some v) →
            ∀ L', eval fr.call P L' (fr.c.find l k) = .ok (.int ((i : Nat) : Int)) :=
          fun P hpre L' => by
            rw [hfr.evalFind P L' hpre l k field ent hrl hcl hck hf hk, hfind]
        have hfd : ∀ U, eval fr.call (fr.P0 ++ U) L (fr.c.find l k) =
            .ok (.int ((i : Nat) : Int)) :=
          fun U => hfdP _ (fun j v h => prefix_get _ _ _ _ h) L
        simp only [stepR]
        split
        · rename_i hfill
          have hnil : fill = [] := List.isEmpty_iff.mp hfill
          subst hnil
          refine sim_ifT fr _ _ _ u U0 L lets _ (fun U => hfr.agrees.same ?_) ?_
          · simp [found, eval, hfd, bind, Except.bind, pure, Except.pure, OrderOp.holds]
          · -- The entity was in a source: `ok` stays true; the list gets the moved entity.
            simp only [hcl]
            have hlt : i < (fr.r.entities fr.a l).length := findIdx_lt _ _ _ hfind
            rw [entities_of hrl] at hlt hsrc
            obtain ⟨vs, hvs⟩ : ∃ vs, fr.a.fields.getD field .none = .list vs := by
              cases hv : fr.a.fields.getD field .none with
              | list vs => exact ⟨vs, rfl⟩
              | _ => rw [hv] at hlt; simp [Value.items] at hlt
            rw [hvs] at hlt hsrc
            simp only [Value.items] at hlt hsrc
            have hinv1 := hinv.setOk
            refine ⟨[], [], setSlot (setSlot L fr.c.ok (.bool true)) (fr.c.fieldSlot field) _,
              by simp, .nil, ?_, hinv1.setField field hf rfl (by simp) (set_frame cur field _) ?_⟩
            · intro U2
              have hpre : ∀ (j : Nat) (v : Value), fr.P0[j]? = some v →
                  (fr.P0 ++ (U0 ++ [] ++ U2))[j]? = some v := fun j v h => prefix_get _ _ _ _ h
              have hagr := hfr.agrees
              generalize fr.P0 ++ (U0 ++ [] ++ U2) = P at hpre ⊢
              have h0 := hpre _ _ hfr.before
              have hget : fr.a.fields[field]? = some (.list vs) := by
                rw [← hvs]; simp [List.getD_eq_getElem?_getD, hf']
              have hvi : vs[i]? = some (vs.getD i .none) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
              have h1 : fr.evalI P L (.and (.letVal fr.c.ok)
                  (isAny (.entityState (.itemAt (fr.c.before l) (fr.c.find l k)) d) ss)) =
                  some (.bool true) := by
                apply hagr.same
                have hx : eval fr.call P L
                    (.entityState (.itemAt (fr.c.before l) (fr.c.find l k)) d) =
                    .ok (.int (stateOf (vs.getD i .none).toEnt.dims d)) := by
                  have hfind' := hfdP P hpre L
                  simp only [Ctx.before, hcl] at hfind' ⊢
                  simp only [eval, h0, hget, hfind', bind, Except.bind, pure, Except.pure]
                  have hi : (((i : Nat) : Int)).toNat = i := by omega
                  have h1i : (0 : Int) ≤ ((i : Nat) : Int) := by omega
                  simp only [hi, hvi, h1i, ↓reduceIte]
                have hany := isAny_eval fr.call _ L _ _ hx ss
                rw [hsrc] at hany
                simp [eval, hinv.ok, hany, bind, Except.bind, pure, Except.pure]
              have h2 : fr.evalI P (setSlot L fr.c.ok (.bool true))
                  (.listUpdate (.letVal (fr.c.fieldSlot field)) (fr.c.find l k)
                    (.entityMove (.param 0) d t)) =
                  some ((cur.fields.set field (.list ((cur.fields.getD field .none).items.set i
                    (Ent.toValue { ((cur.fields.getD field .none).items.getD i .none).toEnt with
                      dims := setDim ((cur.fields.getD field .none).items.getD i .none).toEnt.dims
                        ent.dims (vs.getD i .none).toEnt.dims (fr.args ++ fr.F) noPick d t [] })))).getD
                    field .none) := by
                apply hagr.same
                have hslot := hinv1.field field hf
                simp only [eval, hslot, hfdP P hpre, bind, Except.bind, pure, Except.pure]
                have hi : (((i : Nat) : Int)).toNat = i := by omega
                rw [hi]
                have hset : ∀ X : Value, (cur.fields.set field X).getD field .none = X := by
                  intro X; simp [List.getD_eq_getElem?_getD, hfl]
                simp only [List.getElem?_cons_zero, hset, setDim, fillFields, List.zip_nil_right,
                  List.map_nil]
              dsimp only
              show runSs fr.evalI _ L [.letS fr.c.ok _, .letS (fr.c.fieldSlot field) _] = _
              rw [runSs_let _ _ _ _ _ _ _ h1, runSs_let _ _ _ _ _ _ _ h2]
              have hvs' : fr.a.fields[field]?.getD .none = .list vs := by
                rw [← hvs, List.getD_eq_getElem?_getD]
              simp [runSs, entities_of hrl, hvs', Value.items]
            · simpa [entities_of hrl, hvs, Value.items] using hfo
        · simp only [hcl]
          exact sim_unknown fr hfr field hf u U0 hU0 lets cur _ L hinv rfl (by simp)
            (set_frame cur field _) hfo
      · cases hexec
  | atSet l k f v =>
    simp only [plainFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
    obtain ⟨⟨⟨hf, hl⟩, hk⟩, hv⟩ := hfit
    obtain ⟨field, ent, hrl, hcl, hck, hent⟩ := hfr.owned l hl
    rw [hcl] at hf
    simp only [execS] at hexec
    rw [hent] at hexec
    split at hexec
    · cases hexec
    · rename_i i hfind
      cases hexec
      rw [setList_of hrl] at hfo ⊢
      have hfl : field < cur.fields.length := by rw [hinv.flen]; exact hf
      have hfd : ∀ U, eval fr.call (fr.P0 ++ U) L (fr.c.find l k) =
          .ok (.int ((i : Nat) : Int)) := fun U => by
        rw [hfr.evalFind (fr.P0 ++ U) L (fun i v h => prefix_get _ _ _ _ h) l k field ent hrl hcl
          hck hf hk, hfind]
      -- What the value given is, read one parameter further on.
      have hin : ∀ e2, fr.c.inner v = some e2 → ∀ (x : Value) (U : List Value) (old : Value),
          eval fr.call (x :: (fr.P0 ++ U)) L e2 = .ok (Val.eval (fr.args ++ fr.F) old v) := by
        intro e2 he2 x U old
        cases v with
        | param p =>
          simp only [Ctx.inner, Option.some.injEq] at he2
          subst he2
          simp only [valFits, Bool.or_eq_true, decide_eq_true_eq] at hv
          by_cases hpn : p < fr.c.n
          · simp only [hpn, if_pos]
            have := prefix_get _ U _ _ (hfr.arg p hpn)
            simp [eval, Val.eval, show 2 + p = (1 + p) + 1 by omega, this]
          · simp only [hpn, if_neg, not_false_eq_true]
            have hlt : p - fr.c.n < next := by omega
            have hL : L[p - fr.c.n]? = some (Run.arg (fr.args ++ fr.F) p) := by
              rw [hinv.sync _ (by omega), hfr.slot p (by omega), hF _ hlt]
            simp [eval, Val.eval, hL]
        | some p =>
          simp only [Ctx.inner, Option.some.injEq] at he2
          subst he2
          simp only [valFits, decide_eq_true_eq] at hv
          have := prefix_get _ U _ _ (hfr.arg p hv)
          simp [eval, Val.eval, show 2 + p = (1 + p) + 1 by omega, this, bind, Except.bind,
            pure, Except.pure]
        | appended p => simp [Ctx.inner] at he2
        | removed p => simp [Ctx.inner] at he2
      simp only [stepR]
      cases hiv : fr.c.inner v with
      | none =>
        simp only [hcl]
        exact sim_unknown fr hfr field hf u U0 hU0 lets cur _ L hinv rfl (by simp)
          (set_frame cur field _) hfo
      | some e2 =>
        simp only
        refine sim_ifT fr _ _ _ u U0 L lets _ (fun U => hfr.agrees.same ?_) ?_
        · simp [found, eval, hfd, bind, Except.bind, pure, Except.pure, OrderOp.holds]
        · simp only [hcl]
          refine sim_known fr hfr field hf u U0 lets cur _ L hinv _ ?_ rfl (by simp)
            (set_frame cur field _) hfo
          intro U
          apply hfr.agrees.same
          have hslot := hinv.field field hf
          have hval := hin e2 hiv (((cur.fields.getD field .none).items.getD i .none)) U
            ((((fr.a.fields.getD field .none).items.getD i .none)).toEnt.fields.getD f .none)
          simp only [eval, hslot, hfd U, evalFields, entities_of hrl, bind,
            Except.bind, pure, Except.pure]
          have hi : (((i : Nat) : Int)).toNat = i := by omega
          rw [hi, hval]
          simp [replaceFields, List.getD_eq_getElem?_getD, hfl]
  | forEach l body =>
    exact sim_forEach fr hfr l [] body next u U0 hU0 lets cur cur' L hfit hnext hF hexec hinv
      (by simp)
  | atE l k c =>
    simp only [plainFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
    replace hfit := hfit.1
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
    simp only [stepR]; split <;> simp [Ctx.unknownField]
  | atSet l k f v =>
    simp only [stepR]; split <;> simp [Ctx.unknownField]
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
        (quantParam cond.quants (fr.c.tags + fr.c.dims + u.length)) _ cond e hc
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
      obtain ⟨field, ent, hrl, hcl, _, _⟩ := hfr.owned l hl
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
        obtain ⟨⟨hf, hl⟩, _⟩ := hp'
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
        intro U w hw k e hke
        obtain ⟨hk, lk, xs, _, hhold, hxs, hslot⟩ := hmem k e (lookup_mem vals k e hke)
        have harg : Run.arg (fr.args ++ fr.F) (fr.c.n + k) = .list xs := by
          rw [hfr.slot _ (by omega), show fr.c.n + k - fr.c.n = k by omega, hF k hk, hslot]
        rw [harg]
        have hpick := pickEach_mapM _ _ xs hxs w hw
        rw [hfr.ents l w hw]
        simp only [Value.items]
        obtain ⟨more, hmore⟩ := hfr.pw
        apply eval_mono fr.call e _ _ lk L2 _ _ (hhold.trans hinv2.lets) hpick
        rw [hmore, List.append_assoc]
        exact (Holds.prefix fr.PW (more ++ U)).cons w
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
    (hents : ∀ l v, v ∈ r.entities a l → v.toEnt.toValue = v)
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
    list := hlist
    lists := rfl
    keys := rfl
    dims := rfl
    ents := hents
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
  have hguard : ∀ g, g ∈ act.guards → evalOn r a none (g.fill (valueOf vals)) = true :=
    fun g hg' => List.all_eq_true.mp hh _ (List.mem_map_of_mem hg')
  have hvals : ∀ k x, d.rules[k]? = some x →
      eval call (PW ++ tagVals ++ U1) [] x = .ok (.bool (valueOf vals (.value k))) := by
    intro k x hx
    have := rules_fill call d.rules _ (d.reads.map (·.value a) ++ tagVals ++ U1) vals hv k x hx
    simpa [PW, List.append_assoc] using this
  have hreq : ∀ e, e ∈ (actionStep r fields args.length ok act d invariants rules).requires →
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
