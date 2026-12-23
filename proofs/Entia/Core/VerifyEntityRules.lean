import Entia.Core.VerifyAction

/-!
# The invariants of entities at any depth (SPEC.md §7.45.3, §7.45.7)

`Entia.Verify.actionStep` proves, in the one step of a change action, the
invariants of the aggregate (`goals`) and of every entity of every owned
list at any depth (`entityGoals`) on the whole aggregate the action makes,
assuming them of the aggregate before (`entityHolds`). This file states
what that step means for entities: `entity_rules_sound`.

The step's lists agree with the run's up to what states hold
(`StepRun.field`), which no invariant reads, so an invariant proved of the
step's entity holds of the run's.

TRUSTED DEFINITIONS: `entAt`, `EntRuleOn`, `EntityRulesTrue`,
`EntityStepValid`. Review them like spec text.
-/

namespace Entia.Verify
open Entia.Core Entia.Run

/-- The entity at `chain` (a position per list, from 0) down `path`
inside entity `x`, whose owned lists are `lists`. -/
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

/-- Invariant `rule` holds for entity `x`: its fields, and the tests of
its own states (§7.45.2). -/
def EntRuleOn (evalI : List Value → List Value → Expr → Option Value) (r : RAggregate)
    (rule : DataRule) (x : Ent) : Prop :=
  evalI (x.fields ++ rule.tests.map fun t => Value.bool (evalOn r ⟨x.fields, x.dims⟩ none t)) []
    rule.expr = some (.bool true)

/-- The invariant `g` speaks of holds, with the step's parameters and let
slots: for every entity of the list `g.list` and every entity down
`g.path` (after its first list, which `g.list` is) of it. `rules` gives
the invariants of each entity type by name. -/
def EntityRulesTrue (evalI : List Value → List Value → Expr → Option Value) (r : RAggregate)
    (rules : Name → List DataRule) (params lets : List Value) (g : EntityRuleAt) : Prop :=
  ∃ list, evalI params lets g.list = some list ∧
    ∀ v ch x, v ∈ list.items →
      entAt (r.lists.getD (g.path.headD 0) default).2.lists v.toEnt g.path.tail ch = some x →
      EntRuleOn evalI r ((rules g.entity).getD g.rule default) x

/-- What the prover proves of the entity invariants of a step, beside
`StepValid`: for all parameters, when what the step requires and the
invariants before it are true, then after its body either `ok` is false
or the invariants of every entity are true. -/
def EntityStepValid (evalI : List Value → List Value → Expr → Option Value) (r : RAggregate)
    (T : Nat → Value → Prop) (rules : List DataRule) (erules : Name → List DataRule)
    (step : PStep) : Prop :=
  ∀ params : List Value, (∀ i v, params[i]? = some v → T i v) →
    (∀ e, e ∈ step.requires → evalI params [] e = some (.bool true)) →
    (∀ h, h ∈ step.holds → RuleTrue evalI rules params [] h) →
    (∀ h, h ∈ step.entityHolds → EntityRulesTrue evalI r erules params [] h) →
    ∀ lets, runSs evalI params [] step.body = some lets →
      lets[step.ok]? = some (.bool true) →
      ∀ g, g ∈ step.entityGoals → EntityRulesTrue evalI r erules params lets g

/-- Every entity at any depth inside aggregate `a` keeps the invariants
of its type. -/
def EntitiesGood (evalI : List Value → List Value → Expr → Option Value) (r : RAggregate)
    (erules : Name → List DataRule) (a : AggVal) : Prop :=
  ∀ path e ch x, entityAt r.lists path = some e →
    entAt r.lists ⟨"", a.fields, a.dims⟩ path ch = some x →
    ∀ rule, rule ∈ erules e.name → EntRuleOn evalI r rule x

/-! ## Entities that agree up to what their states hold -/

theorem entAt_same : ∀ (p ch : List Nat) (lists : List (Nat × REntity)) (x y u : Ent),
    SameE x y → entAt lists x p ch = some u → ∃ w, entAt lists y p ch = some w ∧ SameE u w
  | [], [], lists, x, y, u, h, hu => by
    simp only [entAt, Option.some.injEq] at hu
    subst hu
    exact ⟨y, by simp [entAt], h⟩
  | l :: p, i :: ch, lists, x, y, u, h, hu => by
    simp only [entAt] at hu ⊢
    cases hl : lists[l]? with
    | none => simp [hl] at hu
    | some fe =>
      obtain ⟨f, e⟩ := fe
      simp only [hl] at hu ⊢
      have hi := h.items f
      have hg := congrArg (·[i]?) hi
      simp only [List.getElem?_map] at hg
      cases hv : (x.items f)[i]? with
      | none => simp [hv] at hu
      | some v =>
        cases hw : (y.items f)[i]? with
        | none => simp [hv, hw] at hg
        | some w =>
          simp only [hv, hw, Option.map_some, Option.some.injEq] at hu hg ⊢
          exact entAt_same p ch e.lists v.toEnt w.toEnt u (Same.ent hg) hu
  | [], _ :: _, _, _, _, _, _, hu => by simp [entAt] at hu
  | _ :: _, [], _, _, _, _, _, hu => by simp [entAt] at hu

theorem entities_same {a b : AggVal} (h : a.fields.map bare = b.fields.map bare) (r : RAggregate)
    (l : Nat) : (r.entities a l).map bare = (r.entities b l).map bare := by
  unfold RAggregate.entities
  cases r.lists[l]? with
  | none => rfl
  | some p => exact (same_getD h p.1).items

theorem all_same (g : Value → Bool) (hg : ∀ v w, Same v w → g v = g w) :
    ∀ xs ys : List Value, xs.map bare = ys.map bare → xs.all g = ys.all g
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp [hg x y h.1, all_same g hg xs ys h.2]

theorem any_same (g : Value → Bool) (hg : ∀ v w, Same v w → g v = g w) :
    ∀ xs ys : List Value, xs.map bare = ys.map bare → xs.any g = ys.any g
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp [hg x y h.1, any_same g hg xs ys h.2]

theorem SameE.state {x y : Ent} (h : SameE x y) (d : Nat) : stateOf x.dims d = stateOf y.dims d := by
  rw [← stateOf_bare x, ← stateOf_bare y, show bareEnt x = bareEnt y from h]

theorem SameE.states {x y : Ent} (h : SameE x y) : x.dims.map (·.1) = y.dims.map (·.1) := by
  have := congrArg (List.map Prod.fst) h.dims
  simpa [Function.comp_def] using this

/-- No test of states sees what states hold. -/
theorem evalOn_same (r : RAggregate) {x y : Ent} (h : SameE x y) (ent : Option (List DimVal)) :
    ∀ t : LExpr, evalOn r ⟨x.fields, x.dims⟩ ent t = evalOn r ⟨y.fields, y.dims⟩ ent t
  | .is d ss => by simp only [evalOn, h.state d]
  | .not e => by simp only [evalOn, evalOn_same r h ent e]
  | .and e f => by simp only [evalOn, evalOn_same r h ent e, evalOn_same r h ent f]
  | .or e f => by simp only [evalOn, evalOn_same r h ent e, evalOn_same r h ent f]
  | .all l d ss =>
    all_same _ (fun _ _ hv => by simp only [hv.ent.state d]) _ _
      (entities_same (a := ⟨x.fields, x.dims⟩) (b := ⟨y.fields, y.dims⟩) h.fields r l)
  | .any l d ss =>
    any_same _ (fun _ _ hv => by simp only [hv.ent.state d]) _ _
      (entities_same (a := ⟨x.fields, x.dims⟩) (b := ⟨y.fields, y.dims⟩) h.fields r l)
  | .each l p =>
    all_same _ (fun _ _ hv => by simp only [hv.ent.states]) _ _
      (entities_same (a := ⟨x.fields, x.dims⟩) (b := ⟨y.fields, y.dims⟩) h.fields r l)
  | .lit _ | .line _ _ | .sub _ _ _ _ | .data _ _ | .value _ => rfl

/-- An invariant holds of an entity where it holds of one that differs only
in what states hold. -/
theorem EntRuleOn.same {evalI : List Value → List Value → Expr → Option Value} (hb : Blind evalI)
    {r : RAggregate} {rule : DataRule} {x y : Ent} (h : SameE x y) (hx : EntRuleOn evalI r rule x) :
    EntRuleOn evalI r rule y := by
  refine hb _ _ _ _ ?_ hx
  simp only [List.map_append, h.fields, evalOn_same r h]

/-! ## The entities a step speaks of -/

theorem listPaths_mem (rest : List Nat) :
    ∀ (lists : List (Nat × REntity)) (i0 k : Nat) (hk : k < lists.length),
      (rest = [] ∨ rest ∈ (lists[k]'hk).2.paths) → (i0 + k) :: rest ∈ REntity.listPaths lists i0
  | [], _, _, hk, _ => by simp at hk
  | (f, e) :: more, i0, 0, _, h => by
    simp only [REntity.listPaths, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rest, by simpa using h, rfl⟩)
  | (f, e) :: more, i0, k + 1, hk, h => by
    simp only [REntity.listPaths, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
    have := listPaths_mem rest more (i0 + 1) k (by simpa using hk) (by simpa using h)
    exact Or.inr (Or.inr (by rwa [show i0 + (k + 1) = i0 + 1 + k by omega]))

theorem entityAt_paths : ∀ (path : List Nat) (lists : List (Nat × REntity)) (e : REntity),
    entityAt lists path = some e → path ∈ REntity.listPaths lists 0
  | [], _, _, h => by simp [entityAt] at h
  | [l], lists, e, h => by
    simp only [entityAt, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, _⟩ := h
    have := listPaths_mem [] lists 0 l (List.getElem?_eq_some_iff.mp hp).1 (Or.inl rfl)
    simpa using this
  | l :: m :: rest, lists, e, h => by
    simp only [entityAt, Option.bind_eq_some_iff] at h
    obtain ⟨⟨f, e'⟩, hp, h⟩ := h
    obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp hp
    have hin := entityAt_paths (m :: rest) e'.lists e h
    have := listPaths_mem (m :: rest) lists 0 l hl (Or.inr (by
      rw [he]; obtain ⟨n, k, d, s, ls⟩ := e'; exact hin))
    simpa using this

/-- A path to an entity starts at an owned list of the aggregate. -/
theorem entityAt_head {l : Nat} {rest : List Nat} {lists : List (Nat × REntity)} {e : REntity}
    (h : entityAt lists (l :: rest) = some e) : ∃ f e', lists[l]? = some (f, e') := by
  cases rest with
  | nil =>
    simp only [entityAt, Option.map_eq_some_iff] at h
    obtain ⟨⟨f, e'⟩, hp, _⟩ := h
    exact ⟨f, e', hp⟩
  | cons m rest =>
    simp only [entityAt, Option.bind_eq_some_iff] at h
    obtain ⟨⟨f, e'⟩, hp, _⟩ := h
    exact ⟨f, e', hp⟩

/-- **A proved change action keeps the invariants of the entities at any
depth** (§7.45.7). When the step of the action is valid for the entities'
invariants (what the prover proves), and every entity inside the aggregate
before the action keeps its invariants, then so does every entity inside
the aggregate after the action, as `execD` runs it.

What it takes from elsewhere is what `action_sound` takes; that the
entities inside the arguments keep their invariants is part of what `T`
says of a parameter (`hTP`, `hTU`), and that every owned list is a field
of the aggregate (`hlists`). -/
theorem entity_rules_sound (call : Nat → List Value → Except Failure Value)
    (evalI : List Value → List Value → Expr → Option Value) (hI : Agrees call evalI)
    (hblind : Blind evalI) (T : Nat → Value → Prop) (FO : Nat → Value → Prop) (r : RAggregate) (fields : List Ty)
    (ok : Nat) (act : RAction) (d : DAction) (invariants : List LExpr) (rules : List DataRule)
    (erules : Name → List DataRule) (a a' : AggVal) (args : List Value)
    (hdel : act.delete = false)
    (hfit : actionFits r fields args.length ok d = true)
    (hplain : rulesPlain r.dims.length rules = true)
    (hflen : a.fields.length = fields.length) (hdlen : a.dims.length = r.dims.length)
    (hwf : ∀ i dim, r.dims[i]? = some dim → stateOf a.dims i < dim.states.length)
    (hfoa : ∀ f, FO f (a.fields.getD f .none))
    (hents : AllEnts r a) (hone : OneStack r a)
    (hlists : ∀ (l f : Nat) (e : REntity), r.lists[l]? = some (f, e) → f < fields.length)
    (hpres : ∀ args' s cur cur', execS r a args' s cur = .ok cur' →
      (∀ f, FO f (cur.fields.getD f .none)) → ∀ f, FO f (cur'.fields.getD f .none))
    (hinvs : ∀ x, x ∈ invariants → evalOn r a none x = true)
    (hrules : ∀ rule, rule ∈ rules → RuleOn evalI r rule a)
    (hbefore : EntitiesGood evalI r erules a)
    (hTP : ∀ i v, (stepParams r a args d)[i]? = some v → T i v)
    (hTU : ∀ j k v, (stepDs (actionCtx r fields args.length ok d) d.body []).2[j]? = some k →
      KindOk FO k v → T ((stepParams r a args d).length + j) v)
    (hevalid : EntityStepValid evalI r T rules erules
      (actionStep r fields args.length ok act d invariants rules (fun nm => (erules nm).length)))
    (hrun : execD call r act d a args = .ok (some a')) :
    EntitiesGood evalI r erules a' := by
  obtain ⟨P, L', h⟩ := action_run call evalI hI T FO r fields ok act d invariants rules
    (fun nm => (erules nm).length) a a' args hdel hfit hplain hflen hdlen hwf hfoa hents hone
    hpres hinvs hrules hTP hTU hrun
  let c := actionCtx r fields args.length ok d
  let step := actionStep r fields args.length ok act d invariants rules
    (fun nm => (erules nm).length)
  -- What the step assumes of the entities before it holds of them.
  have hbeforeOk : ∀ g, g ∈ step.entityHolds → EntityRulesTrue evalI r erules P [] g := by
    intro g hg
    have hg' : g ∈ (entityGoals r (fun nm => (erules nm).length) (stepDs c d.body []).1 ok).1 := hg
    simp only [entityGoals, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range,
      entityPaths, List.mem_filterMap, Option.bind_eq_some_iff, Prod.exists] at hg'
    obtain ⟨path, e, ⟨⟨path', _, e', he, hpe⟩, _⟩, k, hk, rfl⟩ := hg'
    split at hpe
    · simp only [Option.some.injEq, Prod.mk.injEq] at hpe
      obtain ⟨rfl, rfl⟩ := hpe
      cases path' with
      | nil => simp [entityAt] at he
      | cons l rest =>
        obtain ⟨f, e1, hl⟩ := entityAt_head he
        have hget : r.lists.getD l default = (f, e1) := by simp [List.getD_eq_getElem?_getD, hl]
        have hf : f < a.fields.length := by rw [hflen]; exact hlists l f e1 hl
        refine ⟨a.fields.getD f .none, ?_, ?_⟩
        · apply hI.same
          simp only [List.headD_cons, hget, eval, h.before, ok_bind]
          simp [List.getD_eq_getElem?_getD, hf, pure, Except.pure]
        · intro v ch x hv hx
          obtain ⟨i, hi⟩ := List.getElem?_of_mem hv
          refine hbefore (l :: rest) e' (i :: ch) x he ?_ _ ?_
          · simp only [List.headD_cons, List.tail_cons, hget] at hx
            simp only [entAt, hl, Ent.items, hi]
            exact hx
          · simp [List.getD_eq_getElem?_getD, hk]
    · cases hpe
  have hgoals := hevalid P h.typed h.requires h.holds hbeforeOk L' h.run h.ok
  intro path e ch x he hx rule hrule
  cases path with
  | nil => simp [entityAt] at he
  | cons l rest =>
    obtain ⟨f, e1, hl⟩ := entityAt_head he
    have hget : r.lists.getD l default = (f, e1) := by simp [List.getD_eq_getElem?_getD, hl]
    have hf : f < c.fields.length := hlists l f e1 hl
    obtain ⟨w, hw, hsame⟩ := h.field f hf
    -- The entity at the same place in the list the step says.
    have hat : ∀ b : AggVal, Same (b.fields.getD f .none) w →
        ∃ y, entAt r.lists ⟨"", b.fields, b.dims⟩ (l :: rest) ch = some y ∧ SameE y x := by
      intro b hb
      cases ch with
      | nil => simp [entAt] at hx
      | cons i ch =>
        simp only [entAt, hl, Ent.items] at hx ⊢
        have hg := congrArg (·[i]?) (Same.items (hsame.symm.trans hb.symm))
        simp only [List.getElem?_map] at hg
        cases hv : (a'.fields.getD f .none).items[i]? with
        | none => simp only [hv] at hx; cases hx
        | some v =>
          cases hv' : (b.fields.getD f .none).items[i]? with
          | none => rw [hv, hv'] at hg; cases hg
          | some v' =>
            simp only [hv, hv', Option.map_some, Option.some.injEq] at hx hg ⊢
            obtain ⟨y, hy, hs⟩ := entAt_same rest ch e1.lists _ v'.toEnt x (Same.ent hg) hx
            exact ⟨y, hy, hs.symm⟩
    by_cases has : SStmt.assignsAll (c.fieldSlot f) (stepDs c d.body []).1 = true
    · -- The body changes the list: the step proves the invariant.
      obtain ⟨k, hk, hrk⟩ := List.getElem_of_mem hrule
      have hmem : EntityRuleAt.mk e.name k (l :: rest) (.letVal (ok + 1 + f)) ∈ step.entityGoals := by
        show _ ∈ (entityGoals r (fun nm => (erules nm).length) (stepDs c d.body []).1 ok).2
        simp only [entityGoals, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range,
          entityPaths, List.mem_filterMap, Option.bind_eq_some_iff, Prod.exists]
        refine ⟨l :: rest, e, ⟨⟨l :: rest, entityAt_paths _ _ _ he, e, he, ?_⟩, ?_⟩, k, hk, ?_⟩
        · have : (erules e.name).length ≠ 0 := by omega
          simp [this]
        · simp only [List.headD_cons, hget]; exact has
        · simp only [List.headD_cons, hget]
      obtain ⟨list, hlist', hall⟩ := hgoals _ hmem
      have : list = w := by
        have h1 := hI.same (params := P) (lets := L') (e := .letVal (ok + 1 + f)) (v := w) (by
          have hw' : L'[ok + 1 + f]? = some w := hw
          simp [eval, hw'])
        rw [h1] at hlist'; exact (Option.some.inj hlist').symm
      subst this
      cases ch with
      | nil => simp [entAt] at hx
      | cons i ch =>
        simp only [entAt, hl, Ent.items] at hx
        have hg := congrArg (·[i]?) (Same.items hsame)
        simp only [List.getElem?_map] at hg
        cases hv : (a'.fields.getD f .none).items[i]? with
        | none => simp only [hv] at hx; cases hx
        | some v =>
          cases hv' : list.items[i]? with
          | none => rw [hv, hv'] at hg; cases hg
          | some v' =>
            simp only [hv, hv', Option.map_some, Option.some.injEq] at hx hg
            obtain ⟨y, hy, hs⟩ := entAt_same rest ch e1.lists _ v'.toEnt x (Same.ent hg.symm) hx
            have := hall v' ch y (List.mem_of_getElem? hv') (by
              simpa only [List.headD_cons, List.tail_cons, hget] using hy)
            rw [show (erules e.name).getD k default = rule by
              simp [List.getD_eq_getElem?_getD, hk, hrk]] at this
            exact this.same hblind hs.symm
    · -- The body leaves the list: the invariant held before.
      have hk := h.kept f hf (by simpa using has)
      rw [hk] at hw
      obtain ⟨y, hy, hs⟩ := hat a (by rw [Option.some.inj hw]; rfl)
      exact (hbefore (l :: rest) e ch y he hy rule hrule).same hblind hs

end Entia.Verify
