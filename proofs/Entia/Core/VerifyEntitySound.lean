import Entia.Core.VerifyEntitySim

/-!
# Entity steps: the theorem (SPEC.md §7.45.7, V2d)

`entity_sound` puts the two halves together: `kept_action` (every entity
after the action is good or was reached) and `esim_Ds` (the step follows a
reached entity through the body exactly).
-/

namespace Entia.Verify
open Entia.Core Entia.Run

/-- The context `entityStep` makes its statements in. -/
def entityCtx (r : RAggregate) (n ok : Nat) (d : DAction) (path : List Nat) (e : REntity)
    (eFields : List Ty) : ECtx :=
  { ok, aTags := 1 + n + d.tests.length + d.reads.length, fields := eFields,
    lists := e.lists.map (·.1),
    eTags := 1 + n + d.tests.length + d.reads.length + r.dims.length + eFields.length,
    unknown0 := (1 + n + d.tests.length + d.reads.length + r.dims.length + eFields.length +
      e.dims.length + 1),
    path, n, aLists := r.lists.map (·.1),
    aRoot := r.lists,
    fields0 := 1 + n + d.tests.length + d.reads.length + r.dims.length,
    whole := 1 + n + d.tests.length + d.reads.length + r.dims.length + eFields.length +
      e.dims.length }

def eRanges (tag : Nat → Expr) (dims : List Dimension) : List Expr :=
  dims.zipIdx.map fun (dim, i) =>
    Expr.and (.order .ge false (tag i) (.int 0)) (.order .lt false (tag i) (.int dim.states.length))

theorem entityStep_some (r : RAggregate) (n ok : Nat) (act : RAction) (d : DAction)
    (invariants : List LExpr) (path : List Nat) (e : REntity) (eFields : List Ty)
    (rules : List DataRule)
    (h : (dSteps (entityCtx r n ok d path e eFields) d.body []).2.2 = true) :
    let c := entityCtx r n ok d path e eFields
    let aTag := fun i => Expr.param (c.aTags + i)
    entityStep r n ok act d invariants path e eFields rules = some
      { extra := r.dims.map (fun _ => Ty.int) ++ eFields ++ e.dims.map (fun _ => Ty.int) ++
          [.entityRef e.name] ++ (dSteps c d.body []).2.1,
        requires := eRanges aTag r.dims ++ eRanges c.eTag e.dims ++
          (List.range e.dims.length).map (fun i =>
            Expr.equal (.entityState (.param c.whole) i) (c.eTag i)) ++
          d.tests.zipIdx.filterMap (fun (t, k) =>
            (testExpr r.dims.length aTag t).map fun x => Expr.equal (.param (1 + n + k)) x) ++
          (act.guards.zip d.rules).filterMap (fun (g, rule) =>
            match rule with
            | some x => some x
            | none => testExpr r.dims.length aTag g) ++
          (act.guards.drop d.rules.length).filterMap (testExpr r.dims.length aTag) ++
          invariants.filterMap (testExpr r.dims.length aTag),
        holds := rulesAt e.dims.length rules
          ((List.range eFields.length).map fun k => Expr.param (c.aTags + r.dims.length + k))
          c.eTag,
        body := ([.letS ok (.bool true)] ++
          (List.range eFields.length).map (fun k =>
            SStmt.letS (c.fieldSlot k) (.param (c.aTags + r.dims.length + k))) ++
          (List.range e.dims.length).map (fun i => SStmt.letS (c.tagSlot i) (c.eTag i))) ++
          (dSteps c d.body []).1,
        ok,
        goals := rulesAt e.dims.length rules
          ((List.range eFields.length).map fun k => .letVal (c.fieldSlot k))
          fun i => .letVal (c.tagSlot i) } := by
  intro c aTag
  have h' : (dSteps c d.body []).2.2 = true := h
  unfold entityStep
  simp only []
  rw [show ECtx.mk ok (1 + n + d.tests.length + d.reads.length) eFields (e.lists.map (·.1))
    (1 + n + d.tests.length + d.reads.length + r.dims.length + eFields.length)
    (1 + n + d.tests.length + d.reads.length + r.dims.length + eFields.length + e.dims.length + 1)
    path n (r.lists.map (·.1)) (1 + n + d.tests.length + d.reads.length + r.dims.length)
    (1 + n + d.tests.length + d.reads.length + r.dims.length + eFields.length + e.dims.length)
    [] 0 r.lists = c from rfl]
  generalize hds : dSteps c d.body [] = ds at h'
  obtain ⟨body, unknown, changed⟩ := ds
  simp only at h'
  subst h'
  rfl

theorem entityStep_none (r : RAggregate) (n ok : Nat) (act : RAction) (d : DAction)
    (invariants : List LExpr) (path : List Nat) (e : REntity) (eFields : List Ty)
    (rules : List DataRule)
    (h : (dSteps (entityCtx r n ok d path e eFields) d.body []).2.2 = false) :
    entityStep r n ok act d invariants path e eFields rules = none := by
  have h' := h
  unfold entityStep
  simp only []
  rw [show ECtx.mk ok (1 + n + d.tests.length + d.reads.length) eFields (e.lists.map (·.1))
    (1 + n + d.tests.length + d.reads.length + r.dims.length + eFields.length)
    (1 + n + d.tests.length + d.reads.length + r.dims.length + eFields.length + e.dims.length + 1)
    path n (r.lists.map (·.1)) (1 + n + d.tests.length + d.reads.length + r.dims.length)
    (1 + n + d.tests.length + d.reads.length + r.dims.length + eFields.length + e.dims.length)
    [] 0 r.lists = entityCtx r n ok d path e eFields from rfl]
  generalize dSteps (entityCtx r n ok d path e eFields) d.body [] = ds at h'
  obtain ⟨body, unknown, changed⟩ := ds
  simp only at h'
  subst h'
  rfl


/-! ## Small lemmas -/

theorem argsG_true (A : List Value) (n : Nat) :
    ∀ (ls : List (Nat × REntity)) (q : List Nat), ArgsG (fun _ => True) A n ls q
  | _, [] => trivial
  | _, _ :: q => fun _ e _ => ⟨fun _ _ _ _ _ => trivial, argsG_true A n e.lists q⟩

theorem argsG_congr (G : Ent → Prop) (A B : List Value) (n : Nat)
    (hab : ∀ k, k < n → Run.arg A k = Run.arg B k) :
    ∀ (ls : List (Nat × REntity)) (q : List Nat), ArgsG G B n ls q → ArgsG G A n ls q
  | _, [], _ => trivial
  | _, _ :: q, h => fun f e hl =>
    ⟨fun k hk ch x hx => (h f e hl).1 k hk ch x (by rw [← hab k hk]; exact hx),
      argsG_congr G A B n hab e.lists q (h f e hl).2⟩

theorem sel_entAt {us : List (Nat × LUse)} {A : List Value} :
    ∀ (dep : Nat) (ls : List (Nat × REntity)) (b : Ent) (q ch : List Nat),
      SelFrom us A dep ls b q ch → ∃ x, entAt ls b q ch = some x
  | _, _, b, [], [], _ => ⟨b, rfl⟩
  | dep, ls, b, l :: q, i :: ch, h => by
    obtain ⟨f, e, v, hl, hv, _, h'⟩ := h
    obtain ⟨x, hx⟩ := sel_entAt (dep + 1) e.lists v.toEnt q ch h'
    exact ⟨x, by rw [entAt_cons _ _ _ _ _ _ f e hl, hv]; exact hx⟩
  | _, _, _, [], _ :: _, h => h.elim
  | _, _, _, _ :: _, [], h => h.elim

theorem evalOn_plain (r : RAggregate) (a b : AggVal) (dims : Nat) (tag : Nat → Expr)
    (hab : ∀ i, i < dims → stateOf a.dims i = stateOf b.dims i) :
    ∀ (t : LExpr), (testExpr dims tag t).isSome = true → evalOn r a none t = evalOn r b none t
  | .is d ss, h => by
    simp only [testExpr] at h
    split at h
    · rename_i hd; simp [evalOn, hab d hd]
    · cases h
  | .not t, h => by
    simp only [testExpr, Option.isSome_map] at h
    simp [evalOn, evalOn_plain r a b dims tag hab t h]
  | .and t u, h => by
    simp only [testExpr] at h
    split at h
    · rename_i x y hx hy
      simp [evalOn, evalOn_plain r a b dims tag hab t (by simp [hx]),
        evalOn_plain r a b dims tag hab u (by simp [hy])]
    · cases h
  | .or t u, h => by
    simp only [testExpr] at h
    split at h
    · rename_i x y hx hy
      simp [evalOn, evalOn_plain r a b dims tag hab t (by simp [hx]),
        evalOn_plain r a b dims tag hab u (by simp [hy])]
    · cases h
  | .lit _, _ => rfl
  | .all _ _ _, h => by simp [testExpr] at h
  | .any _ _ _, h => by simp [testExpr] at h
  | .each _ _, h => by simp [testExpr] at h
  | .line _ _, h => by simp [testExpr] at h

/-- The statements an entity step starts with. -/
theorem estart_run (evalI : List Value → List Value → Expr → Option Value) (P : List Value)
    (c : ECtx) (base m : Nat) (fieldVals tagVals : List Value)
    (hf : ∀ k, k < c.fields.length → ∀ L', evalI P L' (.param (base + k)) =
      some (fieldVals.getD k .none))
    (hfl : fieldVals.length = c.fields.length)
    (ht : ∀ i, i < m → ∀ L', evalI P L' (c.eTag i) = some (tagVals.getD i .none))
    (htl : tagVals.length = m)
    (htrue : ∀ L', evalI P L' (.bool true) = some (.bool true)) :
    runSs evalI P []
      ([.letS c.ok (.bool true)] ++
        (List.range c.fields.length).map (fun k => SStmt.letS (c.fieldSlot k) (.param (base + k))) ++
        (List.range m).map (fun i => SStmt.letS (c.tagSlot i) (c.eTag i))) =
      some (List.replicate c.ok .none ++ [.bool true] ++ fieldVals ++ tagVals) := by
  rw [runSs_append, runSs_append, runSs_let _ _ _ _ _ _ _ (htrue _)]
  have h0 : setSlot [] c.ok (Value.bool true) = List.replicate c.ok .none ++ [.bool true] := by
    simp [setSlot]
  simp only [runSs, h0]
  rw [runSs_range evalI P (c.ok + 1) c.fieldSlot _ (fun k => fieldVals.getD k .none)
    (fun i => by simp [ECtx.fieldSlot]) c.fields.length hf _ (by simp)]
  simp only
  rw [runSs_range evalI P (c.ok + 1 + c.fields.length) c.tagSlot _ (fun i => tagVals.getD i .none)
    (fun i => by simp [ECtx.tagSlot]) m ht _ (by simp; omega)]
  rw [map_getD_range fieldVals _ hfl, map_getD_range tagVals _ htl]


/-- The entity at one position of a top-level list is one of that list's
entities, when they are entities. -/
theorem entAt_top (r : RAggregate) (a : AggVal) (l : Nat) (ch : List Nat) (x : Ent)
    (hents : ∀ l v, v ∈ r.entities a l → v.toEnt.toValue = v)
    (h : entAt r.lists (aggEnt a) [l] ch = some x) : x.toValue ∈ r.entities a l := by
  rcases ch with _ | ⟨i, _ | ⟨j, ch⟩⟩
  · simp [entAt] at h
  · unfold entAt at h
    cases hr : r.lists[l]? with
    | none => simp [hr] at h
    | some p =>
      obtain ⟨f, e'⟩ := p
      simp only [hr] at h
      cases hv : ((aggEnt a).items f)[i]? with
      | none => simp [hv] at h
      | some v =>
        simp only [hv, entAt, Option.some.injEq] at h
        subst h
        have hmem : v ∈ r.entities a l := by
          simp only [RAggregate.entities, hr]
          exact List.mem_of_getElem? hv
        rw [hents l v hmem]
        exact hmem
  · unfold entAt at h
    split at h
    · split at h
      · simp [entAt] at h
      · cases h
    · cases h

/-- The entity at one position of a list at path `q` below entity `w` of
type `e` is one of the entities at that path below it (§7.12.13), when
they are entities. -/
theorem entAt_under : ∀ (q ch : List Nat) (e : REntity) (w : Value) (x : Ent),
    (∀ q' v, v ∈ e.under w q' → v.toEnt.toValue = v) →
    entAt e.lists w.toEnt q ch = some x → x.toValue ∈ e.under w q
  | [], [], e, w, x, hwf, h => by
    simp only [entAt, Option.some.injEq] at h
    subst h
    rw [hwf [] w (by simp [REntity.under])]
    simp [REntity.under]
  | [], _ :: _, _, _, _, _, h => by simp [entAt] at h
  | _ :: _, [], _, _, _, _, h => by simp [entAt] at h
  | i :: q, c :: ch, e, w, x, hwf, h => by
    unfold entAt at h
    cases hr : e.lists[i]? with
    | none => simp [hr] at h
    | some pe =>
      obtain ⟨f, e'⟩ := pe
      simp only [hr] at h
      cases hv : (w.toEnt.items f)[c]? with
      | none => simp [hv] at h
      | some v =>
        simp only [hv] at h
        have hi : i < e.lists.length := (List.getElem?_eq_some_iff.mp hr).1
        have hle : e.list i = (f, e') := by
          simp [REntity.list, List.getD_eq_getElem?_getD, hr]
        have hin : v ∈ e.itemsOf w.toEnt i := by
          simp only [REntity.itemsOf, hi, _root_.if_true, hle]
          exact List.mem_of_getElem? hv
        have hx := entAt_under q ch e' v x (fun q' u hu => hwf (i :: q') u (by
          simp only [REntity.under, List.mem_flatMap, hle]
          exact ⟨v, hin, hu⟩)) h
        simp only [REntity.under, List.mem_flatMap, hle]
        exact ⟨v, hin, hx⟩

/-- The entity at one position of a list at path `o :: q` from the
aggregate is one of the entities at that path (§7.12.13). -/
theorem entAt_path (r : RAggregate) (a : AggVal) (o : Nat) (q ch : List Nat) (x : Ent)
    (hunder : ∀ o w q v, w ∈ r.entities a o → v ∈ (r.entity o).under w q → v.toEnt.toValue = v)
    (h : entAt r.lists (aggEnt a) (o :: q) ch = some x) : x.toValue ∈ r.pathItems a (o :: q) := by
  rcases ch with _ | ⟨c, ch⟩
  · simp [entAt] at h
  · unfold entAt at h
    cases hr : r.lists[o]? with
    | none => simp [hr] at h
    | some pe =>
      obtain ⟨f, e'⟩ := pe
      simp only [hr] at h
      cases hv : ((aggEnt a).items f)[c]? with
      | none => simp [hv] at h
      | some v =>
        simp only [hv] at h
        have hmem : v ∈ r.entities a o := by
          simp only [RAggregate.entities, hr]
          exact List.mem_of_getElem? hv
        have he : r.entity o = e' := by simp [RAggregate.entity, List.getD_eq_getElem?_getD, hr]
        have hx := entAt_under q ch e' v x (fun q' u hu => hunder o v q' u hmem (by rw [he]; exact hu)) h
        simp only [RAggregate.pathItems, List.mem_flatMap, he]
        exact ⟨v, hmem, hx⟩

/-! ## The theorem -/

/-- The invariants of entity type `rules` hold of entity `x`. -/
def EntGood (evalI : List Value → List Value → Expr → Option Value) (r : RAggregate)
    (rules : List DataRule) (x : Ent) : Prop :=
  ∀ rule, rule ∈ rules → RuleOn evalI r rule (entAgg x)

/-- `x` is an entity of `e`, with fields of types `eFields`. -/
def EntWf (eFields : List Ty) (e : REntity) (x : Ent) : Prop :=
  x.fields.length = eFields.length ∧ x.dims.length = e.dims.length ∧
    ∀ i dim, e.dims[i]? = some dim → stateOf x.dims i < dim.states.length

def eTagVals (m : Nat) (x : Ent) : List Value :=
  (List.range m).map fun i => Value.int (stateOf x.dims i)

/-- The parameters of an entity step before its unknown ones, for the
entity `x` before the action. -/
def entityParams (r : RAggregate) (a : AggVal) (args : List Value) (d : DAction) (m : Nat)
    (x : Ent) : List Value :=
  stepParams r a args d ++ x.fields ++ eTagVals m x ++ [x.toValue]

/-- **A proved change action keeps the invariants of the entities of an
owned list** (§7.45.7). When the step of the action for the list at `path`
is valid (what the prover proves), and every entity of that list before
the action and inside the arguments keeps the invariants, then so does
every entity of that list after the action, as `execD` runs it.

What the statement takes from elsewhere: as for `action_sound`, and
`TV t v` says what the prover assumes of an unknown parameter of type `t`;
the entities of the list after the action have fields of their types
(`hafter`). The action is one the front end and the Lean audit accept
(`hfit`, `hpf`, `hplain`). -/
theorem entity_sound (call : Nat → List Value → Except Failure Value)
    (evalI : List Value → List Value → Expr → Option Value) (hI : Agrees call evalI)
    (T : Nat → Value → Prop) (TV : Ty → Value → Prop) (r : RAggregate) (fields : List Ty)
    (ok : Nat) (act : RAction) (d : DAction) (invariants : List LExpr) (path : List Nat)
    (e : REntity) (eFields : List Ty) (rules : List DataRule)
    (a a' : AggVal) (args : List Value)
    (hdel : act.delete = false)
    (hfit : actionFits r fields args.length ok d = true)
    (hflen : a.fields.length = fields.length)
    (hpf : pathFits r path e eFields.length args.length d.body = true)
    (hpe : entityAt r.lists path = some e)
    (hplain : rulesPlain e.dims.length rules = true)
    (hwf : ∀ i dim, r.dims[i]? = some dim → stateOf a.dims i < dim.states.length)
    (hinvs : ∀ x, x ∈ invariants → evalOn r a none x = true)
    (hunder : ∀ o w q v, w ∈ r.entities a o → v ∈ (r.entity o).under w q →
      v.toEnt.toValue = v)
    (hbefore : ∀ ch x, entAt r.lists (aggEnt a) path ch = some x →
      EntGood evalI r rules x ∧ EntWf eFields e x)
    (hargs : ArgsG (EntGood evalI r rules) args args.length r.lists path)
    (hafter : ∀ ch x, entAt r.lists (aggEnt a') path ch = some x →
      ∀ f, f < eFields.length → TV (eFields.getD f .bool) (x.fields.getD f .none))
    (hTb : ∀ b, TV .bool (.bool b))
    (hTP : ∀ ch x, entAt r.lists (aggEnt a) path ch = some x →
      ∀ i v, (entityParams r a args d e.dims.length x)[i]? = some v → T i v)
    (hTU : ∀ j t v,
      (dSteps (entityCtx r args.length ok d path e eFields) d.body []).2.1[j]? = some t →
      TV t v → T ((entityCtx r args.length ok d path e eFields).unknown0 + j) v)
    (hvalid : ∀ st, entityStep r args.length ok act d invariants path e eFields rules = some st →
      StepValid evalI T rules st)
    (hrun : execD call r act d a args = .ok (some a')) :
    ∀ ch x, entAt r.lists (aggEnt a') path ch = some x → EntGood evalI r rules x := by
  have hents : ∀ l v, v ∈ r.entities a l → v.toEnt.toValue = v :=
    fun l v hv => hunder l v [] v hv (by simp [REntity.under])
  obtain ⟨guards, lets, body, hg, hh, hw, hx⟩ := execD_ok call r act d a a' args hdel hrun
  let ac := actionCtx r fields args.length ok d
  obtain ⟨next', hnext⟩ := Option.isSome_iff_exists.mp hfit
  have hle := allFit_le ac d.body 0 next' hnext (Nat.zero_le _)
  simp only [pathFits, Bool.and_eq_true] at hpf
  obtain ⟨⟨hap, hin⟩, hm⟩ := hpf
  split at hm
  case h_2 => cases hm
  rename_i us hus
  let uc : UCtx := UCtx.mk path (pathFields r.lists path) args.length r.dims.length
    e.dims.length eFields.length (pathCounts r.lists path)
  have hus' : dUsesAll uc d.body = some us := hus
  obtain ⟨l0, q, rfl⟩ : ∃ l0 q, path = l0 :: q := by
    cases path with
    | nil => simp [entityAt] at hpe
    | cons l0 q => exact ⟨l0, q, rfl⟩
  have hArg : ∀ k, k < args.length → Run.arg (args ++ lets) k = Run.arg args k := by
    intro k hk
    simp [Run.arg, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
  have hk : KCtx (EntGood evalI r rules) (args ++ lets) uc 0 r.lists (l0 :: q) (aggEnt a) :=
    { path := by simp [uc]
      pf := by simp [uc]
      counts := by simp [uc]
      apart := hap
      argsG := argsG_congr _ _ _ _ hArg _ _ hargs
      before := fun ch x h => (hbefore ch x h).1 }
  have hkept := kept_action (EntGood evalI r rules) us r a (args ++ lets) uc call _ d.body lets
    body a' hw hus' hk hx
  intro ch x hxa
  rcases hkept ch x hxa with hG | hsel
  · exact hG
  obtain ⟨x0, hx0⟩ := sel_entAt 0 r.lists (aggEnt a) (l0 :: q) ch hsel
  obtain ⟨hgood0, hfl0, hdl0, hst0⟩ := hbefore ch x0 hx0
  let c := entityCtx r args.length ok d (l0 :: q) e eFields
  let PW := before r a :: (args ++ (d.tests.map (fun c => Value.bool (evalOn r a none c)) ++
    d.reads.map (·.value a)))
  let aTagVals := (List.range r.dims.length).map fun i => Value.int (stateOf a.dims i)
  let P0 := PW ++ aTagVals ++ x0.fields ++ eTagVals e.dims.length x0 ++ [x0.toValue]
  have hP0 : entityParams r a args d e.dims.length x0 = P0 := rfl
  have hPWlen : PW.length = c.aTags := by
    simp [PW, c, entityCtx]; omega
  have hP0len : P0.length = c.unknown0 := by
    simp [P0, eTagVals, aTagVals, hfl0, c, entityCtx, PW]; omega
  let fr : EFrame := EFrame.mk call evalI r a c (args ++ lets) lets PW P0 x0 x e.dims.length TV
  have hatag : ∀ i, i < r.dims.length → P0[c.aTags + i]? = some (.int (stateOf a.dims i)) := by
    intro i hi
    simp only [P0, List.append_assoc]
    rw [List.getElem?_append_right (by omega), show c.aTags + i - PW.length = i by omega,
      List.getElem?_append_left (by simp [aTagVals]; omega)]
    simp [aTagVals, hi]
  have hfield : ∀ k, k < eFields.length →
      P0[c.aTags + r.dims.length + k]? = some (x0.fields.getD k .none) := by
    intro k hk
    simp only [P0, List.append_assoc]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by simp [aTagVals]; omega),
      List.getElem?_append_left (by simp [aTagVals]; omega)]
    have : c.aTags + r.dims.length + k - PW.length - aTagVals.length = k := by
      simp [aTagVals]; omega
    rw [this]
    simp [List.getD_eq_getElem?_getD, show k < x0.fields.length by omega]
  have hetag : ∀ i, i < e.dims.length → P0[c.eTags + i]? = some (.int (stateOf x0.dims i)) := by
    intro i hi
    simp only [P0, List.append_assoc]
    rw [List.getElem?_append_right (by simp [c, entityCtx] at hPWlen ⊢; omega),
      List.getElem?_append_right (by simp [aTagVals, c, entityCtx] at hPWlen ⊢; omega),
      List.getElem?_append_right (by simp [aTagVals, c, entityCtx] at hPWlen ⊢; omega)]
    have : c.eTags + i - PW.length - aTagVals.length - x0.fields.length = i := by
      simp [aTagVals, c, entityCtx] at hPWlen ⊢; omega
    rw [this, List.getElem?_append_left (by simp [eTagVals]; omega)]
    simp [eTagVals, hi]
  have hwhole : P0[c.whole]? = some x0.toValue := by
    have hl : (PW ++ aTagVals ++ x0.fields ++ eTagVals e.dims.length x0).length = c.whole := by
      simp [aTagVals, eTagVals, hfl0, c, entityCtx] at hPWlen ⊢; omega
    simp only [P0]
    rw [List.getElem?_append_right (by omega), hl]
    simp
  have hfr : fr.Ok := {
    agrees := hI
    pw := ⟨aTagVals ++ x0.fields ++ eTagVals e.dims.length x0 ++ [x0.toValue], by simp [fr, P0]⟩
    plen := hP0len
    arg := by
      intro p hp
      have hp' : p < args.length := hp
      simp only [fr, P0, PW, Run.arg, List.getD_eq_getElem?_getD, Nat.add_comm 1 p,
        List.cons_append, List.getElem?_cons_succ, List.append_assoc]
      rw [List.getElem?_append_left hp', List.getElem?_append_left hp']
      simp [hp']
    slot := by
      intro p hp
      have hp' : args.length ≤ p := hp
      show (args ++ lets).getD p .none = lets.getD (p - args.length) .none
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right hp']
    atag := hatag
    etag := hetag
    bool := hTb
    tvf := hafter ch x hxa
    before := rfl
    aLists := rfl
    efield := hfield
    whole := hwhole
    x0len := by rw [hfl0]; rfl
    top := by
      intro l hl
      have hl' : l0 :: q = [l] := hl
      simp only [List.cons.injEq] at hl'
      obtain ⟨rfl, rfl⟩ := hl'
      exact entAt_top r a l0 ch x0 hents hx0
    nested := by
      intro o q' hl _
      have hl' : l0 :: q = o :: q' := hl
      rw [hl'] at hx0
      exact entAt_path r a o q' ch x0 hunder hx0
    ents := hents
    under := hunder
    aRoot := rfl
    each := by
      intro _ k ex h
      exact absurd h (by simp [fr, c, entityCtx]) }
  have hs : SOk fr us uc ac e.lists :=
    { path := rfl
      n := rfl
      acn := rfl
      eF := rfl
      eDims := rfl
      aDims := rfl
      clists := rfl
      alists := rfl
      aflen := by simp [ac, actionCtx, fr, hflen]
      inF := fun p hp => by simpa using List.all_eq_true.mp hin p hp
      one := fun j hj => List.all_eq_true.mp hm j (by simpa using hj) }
  have hhere : Here fr us uc e.lists 0 r.lists (l0 :: q) ch (aggEnt a) (aggEnt a) x0 :=
    { kctx :=
        { path := by simp [uc]
          pf := by simp [uc]
          counts := by simp [uc]
          apart := hap
          argsG := argsG_true _ _ _ _
          before := fun _ _ _ => trivial }
      hdep := by simp [uc]
      lists := entityAt_lists _ _ _ hpe
      sel := hsel
      before := hx0
      now := hx0 }
  obtain ⟨E', hE', _, hstep⟩ := esim_Ds fr hfr us uc ac e.lists hs d.body 0 next' [] lets body
    l0 q ch a a' x0 us hhere hus' (List.Sublist.refl _) (fun _ => rfl) hnext (by simp) hle hw hx
  have hEx : E' = x := by rw [hxa] at hE'; exact (Option.some.inj hE').symm
  subst hEx
  let tv0 := eTagVals e.dims.length x0
  have htv0 : tv0.length = e.dims.length := by simp [tv0, eTagVals]
  let L0 := List.replicate ok Value.none ++ [Value.bool true] ++ x0.fields ++ tv0
  have hokc : fr.c.ok = ok := rfl
  have hfc : fr.c.fields = eFields := rfl
  have hL0f : ∀ f, f < eFields.length → L0[fr.c.fieldSlot f]? = some (x0.fields.getD f .none) := by
    intro f hf
    simp only [L0, List.append_assoc, ECtx.fieldSlot, hokc]
    rw [List.getElem?_append_right (by simp; omega)]
    have hfa : f < x0.fields.length := by omega
    simp only [List.length_replicate, show ok + 1 + f - ok = f + 1 by omega,
      List.singleton_append, List.getElem?_cons_succ]
    rw [List.getElem?_append_left hfa]
    simp [List.getD_eq_getElem?_getD, hfa]
  have hL0t : ∀ i, i < e.dims.length → L0[fr.c.tagSlot i]? = some (.int (stateOf x0.dims i)) := by
    intro i hi
    simp only [L0, List.append_assoc, ECtx.tagSlot, hokc, hfc]
    rw [List.getElem?_append_right (by simp; omega)]
    have hfa : x0.fields.length ≤ eFields.length + i := by omega
    simp only [List.length_replicate,
      show ok + 1 + eFields.length + i - ok = (eFields.length + i) + 1 by omega,
      List.singleton_append, List.getElem?_cons_succ]
    rw [List.getElem?_append_right hfa]
    simp [tv0, eTagVals, show eFields.length + i - x0.fields.length = i by omega, hi]
  have hinv0 : EInv fr [] x0 L0 := {
    letsLen := by simp
    sync := by
      intro j hj
      rw [hokc] at hj
      simp only [L0, List.append_assoc]
      rw [List.getElem?_append_left (by simp; omega)]
      simp [hj]
    len := by
      show (List.replicate ok Value.none ++ [Value.bool true] ++ x0.fields ++ tv0).length =
        ok + 1 + eFields.length + e.dims.length
      simp [htv0, hfl0]; omega
    ok := by
      simp only [L0, List.append_assoc, hokc]
      rw [List.getElem?_append_right (by simp)]
      simp
    field := fun f hf => .inl (hL0f f hf)
    tag := hL0t
    flen := hfl0
    dlen := hdl0 }
  obtain ⟨ks, U1, L', hk, hK, hrun, hinv', hsame⟩ := hstep [] [] L0 (fun _ _ => rfl) hinv0 rfl
  -- The slots at the end: the entity after the action.
  have hLf : ∀ f, f < eFields.length → L'[fr.c.fieldSlot f]? = some (E'.fields.getD f .none) := by
    intro f hf
    rcases hinv'.field f hf with h | h <;> exact h
  have hLt : ∀ i, i < e.dims.length → L'[fr.c.tagSlot i]? = some (.int (stateOf E'.dims i)) :=
    hinv'.tag
  have hcd : fr.c = c := rfl
  cases hch : (dSteps c d.body []).2.2 with
  | false =>
    -- Nothing in the step changes the entity: it is as it was.
    have hsm := hsame hch
    have hfeq : E'.fields = x0.fields := by
      apply List.ext_getElem (by rw [hinv'.flen, hfl0]; rfl)
      intro n h1 h2
      have hn : n < eFields.length := by omega
      have := hsm (fr.c.fieldSlot n) (by simp only [ECtx.fieldSlot]; omega)
      rw [hLf n hn, hL0f n hn] at this
      simp only [Option.some.injEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
        List.getElem?_eq_getElem h2, Option.getD_some] at this
      exact this
    have hdeq : ∀ i, i < e.dims.length → stateOf (entAgg E').dims i = stateOf (entAgg x0).dims i := by
      intro i hi
      have := hsm (fr.c.tagSlot i) (by simp [ECtx.tagSlot]; omega)
      rw [hLt i hi, hL0t i hi] at this
      simp only [Option.some.injEq, Value.int.injEq] at this
      exact Int.ofNat_inj.mp this
    intro rule hr
    have h0 := hgood0 rule hr
    simp only [RuleOn] at h0 ⊢
    have htests : rule.tests.map (fun t => Value.bool (evalOn r (entAgg E') none t)) =
        rule.tests.map (fun t => Value.bool (evalOn r (entAgg x0) none t)) := by
      apply List.map_congr_left
      intro t ht
      rw [evalOn_plain r _ _ e.dims.length (fun _ => .bool false) hdeq t
        (List.all_eq_true.mp (List.all_eq_true.mp hplain rule hr) t ht)]
    rw [htests, show (entAgg E').fields = (entAgg x0).fields from hfeq]
    exact h0
  | true =>
    have hV := hvalid _ (entityStep_some r args.length ok act d invariants (l0 :: q) e eFields
      rules hch)
    have hks : (dSteps c d.body []).2.1 = ks := by simpa using hk
    have hparams : ∀ i v, (P0 ++ U1)[i]? = some v → T i v := by
      intro i v hv
      by_cases hi : i < P0.length
      · rw [List.getElem?_append_left hi] at hv
        exact hTP ch x0 hx0 i v (hP0 ▸ hv)
      · rw [List.getElem?_append_right (by omega)] at hv
        obtain ⟨t, ht1, ht2⟩ := hK.get _ v hv
        have := hTU (i - P0.length) t v (by rw [hks]; exact ht1) ht2
        rwa [← hP0len, show P0.length + (i - P0.length) = i by omega] at this
    have htag0 : ∀ i, i < r.dims.length → ∀ L, eval call (P0 ++ U1) L (.param (c.aTags + i)) =
        .ok (.int (stateOf a.dims i)) := by
      intro i hi L
      simp only [eval, prefix_get _ U1 _ _ (hatag i hi)]
    have hetag0 : ∀ i, i < e.dims.length → ∀ L, eval call (P0 ++ U1) L (c.eTag i) =
        .ok (.int (stateOf (entAgg x0).dims i)) := by
      intro i hi L
      simp only [ECtx.eTag, eval, prefix_get _ U1 _ _ (hetag i hi)]
      rfl
    have hte : ∀ (t : LExpr) (ex : Expr),
        testExpr r.dims.length (fun i => Expr.param (c.aTags + i)) t = some ex →
        eval call (P0 ++ U1) [] ex = .ok (.bool (evalOn r a none t)) :=
      fun t ex h => testExpr_eval call (P0 ++ U1) [] r a r.dims.length _
        (fun i hi => htag0 i hi []) t ex h
    have hguard : ∀ g, g ∈ guards ++ act.guards.drop d.rules.length → evalOn r a none g = true :=
      fun g hg' => List.all_eq_true.mp hh g hg'
    have hstart : runSs evalI (P0 ++ U1) []
        ([.letS ok (.bool true)] ++
          (List.range eFields.length).map (fun k =>
            SStmt.letS (c.fieldSlot k) (.param (c.aTags + r.dims.length + k))) ++
          (List.range e.dims.length).map (fun i => SStmt.letS (c.tagSlot i) (c.eTag i))) =
        some L0 :=
      estart_run evalI (P0 ++ U1) c (c.aTags + r.dims.length) e.dims.length x0.fields tv0
        (fun k hk L' => hI.same (by
          have hk' : k < eFields.length := hk
          simp only [eval, prefix_get _ U1 _ _ (hfield k hk')]))
        hfl0
        (fun i hi L' => hI.same (by
          rw [hetag0 i hi L']
          simp [tv0, eTagVals, hi, entAgg]))
        htv0
        (fun L' => hI.same (by simp [eval]))
    have hrunall : runSs evalI (P0 ++ U1) []
        (([.letS ok (.bool true)] ++
          (List.range eFields.length).map (fun k =>
            SStmt.letS (c.fieldSlot k) (.param (c.aTags + r.dims.length + k))) ++
          (List.range e.dims.length).map (fun i => SStmt.letS (c.tagSlot i) (c.eTag i))) ++
          (dSteps c d.body []).1) = some L' := by
      rw [runSs_append, hstart]
      have h := hrun []
      simp only [List.append_nil, List.nil_append] at h
      exact h
    intro rule hrule
    obtain ⟨i, hi, hmem⟩ := rulesAt_mem e.dims.length rules
      ((List.range eFields.length).map fun k => .letVal (c.fieldSlot k))
      (fun i => .letVal (c.tagSlot i)) rule hrule
    have hcc : entityCtx r args.length ok d (l0 :: q) e eFields = c := rfl
    have hreq : ∀ ex, ex ∈ eRanges (fun i => Expr.param (c.aTags + i)) r.dims ++
        eRanges c.eTag e.dims ++
        (List.range e.dims.length).map (fun i =>
          Expr.equal (.entityState (.param c.whole) i) (c.eTag i)) ++
        d.tests.zipIdx.filterMap (fun (t, k) =>
          (testExpr r.dims.length (fun i => Expr.param (c.aTags + i)) t).map fun x =>
            Expr.equal (.param (1 + args.length + k)) x) ++
        (act.guards.zip d.rules).filterMap (fun (g, rule) =>
          match rule with
          | some x => some x
          | none => testExpr r.dims.length (fun i => Expr.param (c.aTags + i)) g) ++
        (act.guards.drop d.rules.length).filterMap
          (testExpr r.dims.length (fun i => Expr.param (c.aTags + i))) ++
        invariants.filterMap (testExpr r.dims.length (fun i => Expr.param (c.aTags + i))) →
        evalI (P0 ++ U1) [] ex = some (.bool true) := by
      intro ex he
      simp only [List.mem_append] at he
      rcases he with ((((((hr | hr) | hsm) | ht) | hg') | hl) | hk')
      · simp only [eRanges, List.mem_map] at hr
        obtain ⟨⟨dim, i⟩, hm, rfl⟩ := hr
        have hi : r.dims[i]? = some dim := by simpa [List.mk_mem_zipIdx_iff_getElem?] using hm
        have hlt : i < r.dims.length := (List.getElem?_eq_some_iff.mp hi).1
        have h1 := prefix_get _ U1 _ _ (hatag i hlt)
        have h2 := hwf i dim hi
        apply hI.same
        simp only [eval, h1, bind, Except.bind, pure, Except.pure, OrderOp.holds]
        simp
        omega
      · simp only [eRanges, List.mem_map] at hr
        obtain ⟨⟨dim, i⟩, hm, rfl⟩ := hr
        have hi : e.dims[i]? = some dim := by simpa [List.mk_mem_zipIdx_iff_getElem?] using hm
        have hlt : i < e.dims.length := (List.getElem?_eq_some_iff.mp hi).1
        have h1 := prefix_get _ U1 _ _ (hetag i hlt)
        have h2 := hst0 i dim hi
        apply hI.same
        simp only [ECtx.eTag, eval, h1, bind, Except.bind, pure, Except.pure, OrderOp.holds]
        simp
        omega
      · simp only [List.mem_map, List.mem_range] at hsm
        obtain ⟨i, hi, rfl⟩ := hsm
        have h1 := prefix_get _ U1 _ _ hwhole
        have h2 := prefix_get _ U1 _ _ (hetag i hi)
        have hte0 : x0.toValue.toEnt = x0 := by cases x0; rfl
        apply hI.same
        simp only [ECtx.eTag, eval, h1, h2, hte0, bind, Except.bind, pure, Except.pure]
        simp [Value.eq]
      · simp only [List.mem_filterMap, Option.map_eq_some_iff] at ht
        obtain ⟨⟨t, k⟩, hm, e', he', rfl⟩ := ht
        have hk : d.tests[k]? = some t := by simpa [List.mk_mem_zipIdx_iff_getElem?] using hm
        have hklt : k < d.tests.length := (List.getElem?_eq_some_iff.mp hk).1
        have hp : (P0 ++ U1)[1 + args.length + k]? = some (.bool (evalOn r a none t)) := by
          apply prefix_get
          show (PW ++ aTagVals ++ x0.fields ++ eTagVals e.dims.length x0 ++ [x0.toValue])[1 + args.length + k]? = _
          apply prefix_get
          apply prefix_get
          apply prefix_get
          apply prefix_get
          simp only [PW, show 1 + args.length + k = (args.length + k) + 1 by omega,
            List.getElem?_cons_succ]
          rw [List.getElem?_append_right (by omega),
            show args.length + k - args.length = k by omega,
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
            have := hI _ [] e0 (.bool true)
              (d.reads.map (·.value a) ++ aTagVals ++ x0.fields ++ eTagVals e.dims.length x0 ++ [x0.toValue] ++ U1)
              [] hev (fun _ _ h => h)
            simpa [P0, PW, List.append_assoc] using this
      · simp only [List.mem_filterMap] at hl
        obtain ⟨g, hgm, hge⟩ := hl
        apply hI.same
        rw [hte g ex hge, hguard g (by simp [hgm])]
      · simp only [List.mem_filterMap] at hk'
        obtain ⟨y, hym, hye⟩ := hk'
        apply hI.same
        rw [hte y ex hye, hinvs y hym]
    have hholds : ∀ g, g ∈ rulesAt e.dims.length rules
        ((List.range eFields.length).map fun k => Expr.param (c.aTags + r.dims.length + k))
        c.eTag → RuleTrue evalI rules (P0 ++ U1) [] g := by
      intro g hgm
      obtain ⟨i, rule, hrule, hi, rfl⟩ := rulesAt_inv e.dims.length rules
        ((List.range eFields.length).map fun k => Expr.param (c.aTags + r.dims.length + k))
        c.eTag g hgm
      refine ⟨x0.fields ++ rule.tests.map fun t => Value.bool (evalOn r (entAgg x0) none t), ?_, ?_⟩
      · have hf : argsI evalI (P0 ++ U1) []
            ((List.range eFields.length).map fun k => Expr.param (c.aTags + r.dims.length + k)) =
            some x0.fields := by
          have := argsI_map call evalI hI (P0 ++ U1) []
            (fun k => Expr.param (c.aTags + r.dims.length + k))
            (fun k => x0.fields.getD k .none) (List.range eFields.length) (by
              intro k hk
              have hk' : k < eFields.length := by simpa using hk
              simp only [eval, prefix_get _ U1 _ _ (hfield k hk')])
          rw [this, map_getD_range _ _ hfl0]
        have ht := tests_eval call evalI hI (P0 ++ U1) [] r (entAgg x0) e.dims.length c.eTag
          (fun i hi => hetag0 i hi []) rule.tests (List.all_eq_true.mp hplain rule hrule)
        exact argsI_append evalI _ _ _ _ _ _ hf ht
      · rw [hi]
        exact hgood0 rule hrule
    obtain ⟨vals, hvals, htrue⟩ := hV (P0 ++ U1) hparams hreq hholds L' hrunall hinv'.ok _ hmem
    have hfa : argsI evalI (P0 ++ U1) L'
        ((List.range eFields.length).map fun k => .letVal (c.fieldSlot k)) = some E'.fields := by
      have := argsI_map call evalI hI (P0 ++ U1) L' (fun k => Expr.letVal (c.fieldSlot k))
        (fun k => E'.fields.getD k .none) (List.range eFields.length) (by
          intro k hk
          have hk' : k < eFields.length := by simpa using hk
          simp only [eval]
          rw [show c.fieldSlot k = fr.c.fieldSlot k from rfl, hLf k hk'])
      rw [this, map_getD_range _ _ (show E'.fields.length = eFields.length from hinv'.flen)]
    have hta := tests_eval call evalI hI (P0 ++ U1) L' r (entAgg E') e.dims.length
      (fun i => .letVal (c.tagSlot i))
      (fun i hi => by
        simp only [eval]
        rw [show c.tagSlot i = fr.c.tagSlot i from rfl, hLt i hi]
        rfl)
      rule.tests (List.all_eq_true.mp hplain rule hrule)
    have hall := argsI_append evalI (P0 ++ U1) L' _ _ _ _ hfa hta
    dsimp only at hvals
    rw [hall] at hvals
    simp only [Option.some.injEq] at hvals
    subst hvals
    rw [hi] at htrue
    exact htrue

end Entia.Verify
