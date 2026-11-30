import Entia.Core.Syntax

/-!
# State-graph semantics (SPEC.md §7.4–§7.8, §7.12.5)

TRUSTED DEFINITIONS: `AbsState`, `AggregateDecl.initial`, `AggregateDecl.initials`,
`TagExpr.eval`, `Action.enabled`, `Action.fire`, `AggregateDecl.changes`, `Step`,
`Reachable`, `AggregateDecl.Safe`. These are the semantics every checker is
measured against; review them like spec text.
-/

namespace Entia.Core

/-- Abstract state: one state index per dimension, in dimension order (§7.4). -/
abbrev AbsState := List Nat

/-- The default start state: every dimension in its first listed state (§7.6). -/
def AggregateDecl.initial (e : AggregateDecl) : AbsState :=
  e.dims.map fun _ => 0

/-- §7.6: the start states of the `new` actions, or the default start state
when the aggregate declares none. -/
def AggregateDecl.initials (e : AggregateDecl) : List AbsState :=
  match e.creates with
  | [] => [e.initial]
  | cs => cs.map (·.start)

/-- Well-formed abstract state: one in-range tag per dimension. -/
def AggregateDecl.WfState (e : AggregateDecl) (σ : AbsState) : Prop :=
  σ.length = e.dims.length ∧
    ∀ (i : Nat) (h : i < σ.length) (h' : i < e.dims.length),
      σ[i] < e.dims[i].states.length

/-- §7.7. Out-of-range dimensions read as tag 0; well-formedness rules them out. -/
def TagExpr.eval (σ : AbsState) : TagExpr → Bool
  | .is d ss => ss.contains (σ.getD d 0)
  | .not e => !(e.eval σ)
  | .and a b => a.eval σ && b.eval σ
  | .or a b => a.eval σ || b.eval σ
  | .lit b => b

/-- §7.12.5: enabled when every moved dimension's tag is one of its move's
sources and the guard holds. -/
def Action.enabled (a : Action) (σ : AbsState) : Bool :=
  a.moves.all (fun m => m.sources.contains (σ.getD m.dim 0)) && a.guard.eval σ

/-- §7.12.5: every moved dimension takes its target. The front end moves a
dimension at most once per action (E0222), so applying the moves in order is
the same as applying them at once. Delete actions have no moves. -/
def Action.fire (a : Action) (σ : AbsState) : AbsState :=
  a.moves.foldl (fun σ m => σ.set m.dim m.target) σ

/-- The change actions: the actions that are steps (delete actions are not, §7.12.7). -/
def AggregateDecl.changes (e : AggregateDecl) : List Action :=
  e.actions.filter fun a => !a.delete

/-- One step: exactly one enabled change action fires (§7.5, §7.12.5). -/
inductive Step (e : AggregateDecl) : AbsState → AbsState → Prop where
  | fire (a : Action) (σ : AbsState) :
      a ∈ e.changes → a.enabled σ = true → Step e σ (a.fire σ)

/-- §7.6: closure of the initial states under `Step`. -/
inductive Reachable (e : AggregateDecl) : AbsState → Prop where
  | init {σ} : σ ∈ e.initials → Reachable e σ
  | step {σ σ'} : Reachable e σ → Step e σ σ' → Reachable e σ'

/-- §7.8: every invariant holds in every reachable state. -/
def AggregateDecl.Safe (e : AggregateDecl) : Prop :=
  ∀ σ, Reachable e σ → ∀ inv ∈ e.invariants, inv.expr.eval σ = true

/-- Every dimension and state index an expression mentions is in range. -/
def TagExpr.WfIn (dims : List Dimension) : TagExpr → Prop
  | .is d ss => ∃ h : d < dims.length, ∀ s ∈ ss, s < dims[d].states.length
  | .not e => e.WfIn dims
  | .and a b => a.WfIn dims ∧ b.WfIn dims
  | .or a b => a.WfIn dims ∧ b.WfIn dims
  | .lit _ => True

/-- A move whose dimension and states are in range. -/
def Move.WfIn (dims : List Dimension) (m : Move) : Prop :=
  ∃ h : m.dim < dims.length,
    m.target < dims[m.dim].states.length ∧ ∀ s ∈ m.sources, s < dims[m.dim].states.length

/-- Well-formed aggregate: what the front end guarantees before the model
checker runs (SPEC §6.1, §7.1, §7.3, §7.12). Inputs that are not `Wf` are
out of scope for the theorems and for differential testing. -/
def AggregateDecl.Wf (e : AggregateDecl) : Prop :=
  (∀ d ∈ e.dims, d.states ≠ []) ∧
  (∀ a ∈ e.actions, (∀ m ∈ a.moves, m.WfIn e.dims) ∧ a.guard.WfIn e.dims) ∧
  (∀ c ∈ e.creates, e.WfState c.start) ∧
  (∀ inv ∈ e.invariants, inv.expr.WfIn e.dims) ∧
  (e.invariants.map (·.name)).Nodup

/-- A path is a list of actions, each enabled where it is taken. -/
def runPath : AbsState → List Action → Option AbsState
  | σ, [] => some σ
  | σ, a :: as => if a.enabled σ then runPath (a.fire σ) as else none

theorem initial_wf (e : AggregateDecl) (hw : e.Wf) {σ : AbsState} (h : σ ∈ e.initials) :
    e.WfState σ := by
  cases hc : e.creates with
  | nil =>
    simp only [AggregateDecl.initials, hc, List.mem_singleton] at h
    subst h
    refine ⟨by simp [AggregateDecl.initial], ?_⟩
    intro i h h'
    simp only [AggregateDecl.initial, List.getElem_map]
    have hne := hw.1 _ (List.getElem_mem h')
    exact List.length_pos_iff.mpr hne
  | cons c cs =>
    simp only [AggregateDecl.initials, hc] at h
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 h
    exact hw.2.2.1 c' (by rw [hc]; exact hc')

theorem fire_wf (e : AggregateDecl) :
    ∀ (ms : List Move) (σ : AbsState), (∀ m ∈ ms, m.WfIn e.dims) → e.WfState σ →
      e.WfState (ms.foldl (fun σ m => σ.set m.dim m.target) σ)
  | [], σ, _, h => h
  | m :: ms, σ, hm, hσ => by
    simp only [List.foldl_cons]
    apply fire_wf e ms _ (fun m' h' => hm m' (List.mem_cons_of_mem _ h'))
    obtain ⟨hlen, hin⟩ := hσ
    obtain ⟨hd, htgt, -⟩ := hm m (by simp)
    refine ⟨by simp [hlen], ?_⟩
    intro i h h'
    simp only [List.getElem_set]
    split
    · subst_vars; exact htgt
    · exact hin i (by simpa using h) h'

theorem step_preserves_wf (e : AggregateDecl) (hw : e.Wf) {σ σ' : AbsState}
    (hσ : e.WfState σ) (hs : Step e σ σ') : e.WfState σ' := by
  cases hs with
  | fire a _ ha _ =>
    have ha' : a ∈ e.actions := (List.mem_filter.1 ha).1
    exact fire_wf e a.moves σ (hw.2.1 a ha').1 hσ

theorem reachable_wf (e : AggregateDecl) (hw : e.Wf) {σ : AbsState}
    (hr : Reachable e σ) : e.WfState σ := by
  induction hr with
  | init h => exact initial_wf e hw h
  | step _ hs ih => exact step_preserves_wf e hw ih hs

theorem runPath_reachable (e : AggregateDecl) :
    ∀ (path : List Action) (σ σ' : AbsState),
      Reachable e σ → (∀ a ∈ path, a ∈ e.changes) →
      runPath σ path = some σ' → Reachable e σ'
  | [], σ, σ', hr, _, h => by
    simp [runPath] at h; subst h; exact hr
  | a :: as, σ, σ', hr, hmem, h => by
    simp only [runPath] at h
    split at h
    · next hen =>
      exact runPath_reachable e as _ σ' (.step hr (.fire a σ (hmem a (by simp)) hen))
        (fun a' ha' => hmem a' (by simp [ha'])) h
    · contradiction

end Entia.Core
