import Entia.Core.Syntax

/-!
# State-graph semantics (SPEC.md §7.4–§7.8)

TRUSTED DEFINITIONS: `AbsState`, `TagExpr.eval`, `Transition.enabled`,
`Transition.fire`, `Step`, `Reachable`, `EntityDecl.Safe`. These are the
semantics every checker is measured against; review them like spec text.
-/

namespace Entia.Core

/-- Abstract state: one state index per dimension, in dimension order (§7.4). -/
abbrev AbsState := List Nat

def EntityDecl.initial (e : EntityDecl) : AbsState :=
  e.dims.map fun _ => 0

/-- Well-formed abstract state: one in-range tag per dimension. -/
def EntityDecl.WfState (e : EntityDecl) (σ : AbsState) : Prop :=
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

/-- §7.5: enabled when the dimension's tag is a source and the guard holds. -/
def Transition.enabled (t : Transition) (σ : AbsState) : Bool :=
  t.sources.contains (σ.getD t.dim 0) && t.guard.eval σ

def Transition.fire (t : Transition) (σ : AbsState) : AbsState :=
  σ.set t.dim t.target

/-- One step: exactly one enabled transition fires (§7.5). -/
inductive Step (e : EntityDecl) : AbsState → AbsState → Prop where
  | fire (t : Transition) (σ : AbsState) :
      t ∈ e.transitions → t.enabled σ = true → Step e σ (t.fire σ)

/-- §7.6: reflexive-transitive closure of `Step` from the initial state. -/
inductive Reachable (e : EntityDecl) : AbsState → Prop where
  | init : Reachable e e.initial
  | step {σ σ'} : Reachable e σ → Step e σ σ' → Reachable e σ'

/-- §7.8: every invariant holds in every reachable state. -/
def EntityDecl.Safe (e : EntityDecl) : Prop :=
  ∀ σ, Reachable e σ → ∀ inv ∈ e.invariants, inv.expr.eval σ = true

/-- Every dimension and state index an expression mentions is in range. -/
def TagExpr.WfIn (dims : List Dimension) : TagExpr → Prop
  | .is d ss => ∃ h : d < dims.length, ∀ s ∈ ss, s < dims[d].states.length
  | .not e => e.WfIn dims
  | .and a b => a.WfIn dims ∧ b.WfIn dims
  | .or a b => a.WfIn dims ∧ b.WfIn dims
  | .lit _ => True

/-- Well-formed entity: what the E1 checker guarantees before E2 runs
(SPEC §6.1, §7.1, §7.3). Inputs that are not `Wf` are out of scope for the
theorems and for differential testing. -/
def EntityDecl.Wf (e : EntityDecl) : Prop :=
  (∀ d ∈ e.dims, d.states ≠ []) ∧
  (∀ t ∈ e.transitions, ∃ h : t.dim < e.dims.length,
    t.target < e.dims[t.dim].states.length ∧
    (∀ s ∈ t.sources, s < e.dims[t.dim].states.length) ∧
    t.guard.WfIn e.dims) ∧
  (∀ inv ∈ e.invariants, inv.expr.WfIn e.dims) ∧
  (e.invariants.map (·.name)).Nodup

/-- A path is a list of transitions, each enabled where it is taken. -/
def runPath : AbsState → List Transition → Option AbsState
  | σ, [] => some σ
  | σ, t :: ts => if t.enabled σ then runPath (t.fire σ) ts else none

theorem initial_wf (e : EntityDecl) (hw : e.Wf) : e.WfState e.initial := by
  refine ⟨by simp [EntityDecl.initial], ?_⟩
  intro i h h'
  simp only [EntityDecl.initial, List.getElem_map]
  have hne := hw.1 _ (List.getElem_mem h')
  exact List.length_pos_iff.mpr hne

theorem step_preserves_wf (e : EntityDecl) (hw : e.Wf) {σ σ' : AbsState}
    (hσ : e.WfState σ) (hs : Step e σ σ') : e.WfState σ' := by
  cases hs with
  | fire t _ ht _ =>
    obtain ⟨hlen, hin⟩ := hσ
    obtain ⟨hd, htgt, -⟩ := hw.2.1 t ht
    refine ⟨by simp [Transition.fire, hlen], ?_⟩
    intro i h h'
    simp only [Transition.fire, List.getElem_set]
    split
    · subst_vars; exact htgt
    · exact hin i (by simpa [Transition.fire] using h) h'

theorem reachable_wf (e : EntityDecl) (hw : e.Wf) {σ : AbsState}
    (hr : Reachable e σ) : e.WfState σ := by
  induction hr with
  | init => exact initial_wf e hw
  | step _ hs ih => exact step_preserves_wf e hw ih hs

theorem runPath_reachable (e : EntityDecl) :
    ∀ (path : List Transition) (σ σ' : AbsState),
      Reachable e σ → (∀ t ∈ path, t ∈ e.transitions) →
      runPath σ path = some σ' → Reachable e σ'
  | [], σ, σ', hr, _, h => by
    simp [runPath] at h; subst h; exact hr
  | t :: ts, σ, σ', hr, hmem, h => by
    simp only [runPath] at h
    split at h
    · next hen =>
      exact runPath_reachable e ts _ σ' (.step hr (.fire t σ (hmem t (by simp)) hen))
        (fun t' ht' => hmem t' (by simp [ht'])) h
    · contradiction

end Entia.Core
