import Entia.Core.StateGraph

/-!
# Private actions (SPEC.md §7.13, Core v2, E4)

A private action is a helper: a change action that only other actions call,
that is never a step, and after which nothing is checked. A call is pasted
into its caller ("expansion"), so a public action and everything it calls
fire as ONE step of the existing `Step` relation. This file states and proves
the three facts §7.13 relies on:

1. `fire_perm`, `moves_all_perm`: when no dimension is moved twice (E0222 on
   the expansion), the order of moves, and so of calls, does not change the
   step (§7.13.3).
2. `expand_stable`: on a call graph without cycles (E0231), expansion is
   finite: more fuel than the number of actions changes nothing (§7.13.4).
3. `step_iff`: in the flattened aggregate every step is the expansion of a
   public action; no private action is a step (§7.13.5). Because the
   flattened aggregate is an ordinary `AggregateDecl`, `check_sound`,
   `check_complete` and `counterexample_valid` apply to it unchanged.

TRUSTED DEFINITIONS (Core v2, SPEC.md §11): `PAction` (an action as
written), `expandCalls`, `Acyclic`, `flatten`, `AggregateDecl.withPrivate`.
`Action` (Syntax.lean) stays the step the model checker fires; an aggregate
with private actions means its flattened aggregate.
-/

namespace Entia.Core

/-- An action as written, before expansion (SPEC §11 `Action`): its own
moves and guard, plus the actions it calls (indices into the aggregate's action
list). A delete action has no moves and no calls. -/
structure PAction where
  name : Name := ""
  delete : Bool := false
  priv : Bool := false
  moves : List Move := []
  guard : TagExpr := .lit true
  calls : List Nat := []
  deriving Repr

/-- §7.13.3: own moves, then the expansions of the callees in call order;
the guard is the conjunction of all guards. `fuel` bounds the call depth;
`expand_stable` shows it is irrelevant once it exceeds the depth. -/
def expandCalls (acts : List PAction) : Nat → PAction → Action
  | 0, a => { name := a.name, delete := a.delete, moves := a.moves, guard := a.guard }
  | n + 1, a =>
    let subs := (a.calls.filterMap fun i => acts[i]?).map (expandCalls acts n)
    { name := a.name,
      delete := a.delete,
      moves := a.moves ++ subs.flatMap (·.moves),
      guard := subs.foldl (fun g s => .and g s.guard) a.guard }

/-! ## 1. Order does not matter (§7.13.3) -/

/-- The effect of a list of moves (the body of `Action.fire`). -/
def fireMoves (ms : List Move) (σ : AbsState) : AbsState :=
  ms.foldl (fun σ m => σ.set m.dim m.target) σ

theorem fire_eq_fireMoves (a : Action) (σ : AbsState) : a.fire σ = fireMoves a.moves σ := rfl

theorem fire_perm {ms ms' : List Move} (hp : ms.Perm ms') (hnd : (ms.map (·.dim)).Nodup)
    (σ : AbsState) : fireMoves ms σ = fireMoves ms' σ := by
  induction hp generalizing σ with
  | nil => rfl
  | cons x _ ih =>
    simp only [fireMoves, List.foldl_cons] at ih ⊢
    exact ih (List.nodup_cons.1 (by simpa using hnd)).2 _
  | swap x y l =>
    simp only [fireMoves, List.foldl_cons]
    have hxy : y.dim ≠ x.dim := by
      intro h
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map] at hnd
      exact hnd.1 (Or.inl h)
    rw [List.set_comm _ _ hxy]
  | trans h₁ _ ih₁ ih₂ =>
    rw [ih₁ hnd, ih₂ ((h₁.map _).nodup_iff.1 hnd)]

theorem moves_all_perm {ms ms' : List Move} (hp : ms.Perm ms') (p : Move → Bool) :
    ms.all p = ms'.all p := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact ⟨fun h m hm => h m (hp.mem_iff.2 hm), fun h m hm => h m (hp.mem_iff.1 hm)⟩

/-- Conjoined guards: the expansion's guard holds exactly when every
part holds, whatever the order of the parts. -/
theorem guard_and_comm (σ : AbsState) (a b : TagExpr) :
    (TagExpr.and a b).eval σ = (TagExpr.and b a).eval σ := by
  simp [TagExpr.eval, Bool.and_comm]

/-! ## 2. Expansion is finite without cycles (§7.13.4) -/

/-- §7.13.4: no cycles, stated as a topological rank below the number of
actions (what the front end's cycle check computes): every call is in range
and goes to a strictly smaller rank. -/
def Acyclic (acts : List PAction) : Prop :=
  ∃ r : Nat → Nat, ∀ (i : Nat) (h : i < acts.length),
    r i < acts.length ∧ ∀ j ∈ acts[i].calls, j < acts.length ∧ r j < r i

/-- Call depth below `k`. -/
def DepthLt (acts : List PAction) : Nat → PAction → Prop
  | 0, _ => False
  | k + 1, a => ∀ i ∈ a.calls, ∃ h : i < acts.length, DepthLt acts k acts[i]

theorem depthLt_of_rank (acts : List PAction) (r : Nat → Nat)
    (hr : ∀ (i : Nat) (h : i < acts.length),
      r i < acts.length ∧ ∀ j ∈ acts[i].calls, j < acts.length ∧ r j < r i) :
    ∀ (k i : Nat) (h : i < acts.length), r i < k → DepthLt acts k acts[i] := by
  intro k
  induction k with
  | zero => intro i _ hk; omega
  | succ k ih =>
    intro i h hk j hj
    obtain ⟨hjl, hrj⟩ := (hr i h).2 j hj
    exact ⟨hjl, ih j hjl (by omega)⟩

theorem expand_stable (acts : List PAction) :
    ∀ (k : Nat) (a : PAction), DepthLt acts k a → ∀ n, k ≤ n → expandCalls acts n a = expandCalls acts k a := by
  intro k
  induction k with
  | zero => intro a h; exact h.elim
  | succ k ih =>
    intro a ha n hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hsubs : (a.calls.filterMap fun i => acts[i]?).map (expandCalls acts n) =
        (a.calls.filterMap fun i => acts[i]?).map (expandCalls acts k) := by
      apply List.map_congr_left
      intro b hb
      obtain ⟨i, hi, hib⟩ := List.mem_filterMap.1 hb
      obtain ⟨hil, hd⟩ := ha i hi
      rw [List.getElem?_eq_getElem hil, Option.some.injEq] at hib
      subst hib
      exact ih _ hd n (by omega)
    simp only [expandCalls, hsubs]

/-- With fuel = the number of actions, every action of an acyclic aggregate is
fully expanded: more fuel gives the same action. -/
theorem expand_total (acts : List PAction) (hac : Acyclic acts) (i : Nat)
    (h : i < acts.length) (n : Nat) (hn : acts.length ≤ n) :
    expandCalls acts n acts[i] = expandCalls acts acts.length acts[i] := by
  obtain ⟨r, hr⟩ := hac
  have hd := depthLt_of_rank acts r hr acts.length i h (hr i h).1
  rw [expand_stable acts _ _ hd n hn]

/-! ## 3. Only public actions are steps (§7.13.5) -/

/-- The checker's view: one `Action` per public action, its expansion. -/
def flatten (acts : List PAction) : List Action :=
  (acts.filter (fun a => !a.priv)).map (expandCalls acts acts.length)

/-- The flattened aggregate: what the model checker of §7.6–§7.9 runs on. -/
def AggregateDecl.withPrivate (e : AggregateDecl) (acts : List PAction) : AggregateDecl :=
  { e with actions := flatten acts }

theorem expandCalls_delete (acts : List PAction) (n : Nat) (a : PAction) :
    (expandCalls acts n a).delete = a.delete := by
  cases n <;> rfl

theorem step_iff (e : AggregateDecl) (acts : List PAction) (σ σ' : AbsState) :
    Step (e.withPrivate acts) σ σ' ↔
      ∃ a ∈ acts, a.priv = false ∧ a.delete = false ∧
        (expandCalls acts acts.length a).enabled σ = true ∧
        σ' = (expandCalls acts acts.length a).fire σ := by
  constructor
  · rintro ⟨b, _, hb, hen⟩
    simp only [AggregateDecl.changes, AggregateDecl.withPrivate, flatten, List.mem_filter,
      List.mem_map] at hb
    obtain ⟨⟨a, ha, rfl⟩, hdel⟩ := hb
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at ha
    rw [expandCalls_delete] at hdel
    exact ⟨a, ha.1, ha.2, by simpa using hdel, hen, rfl⟩
  · rintro ⟨a, ha, hpriv, hdel, hen, rfl⟩
    refine .fire _ σ ?_ hen
    simp only [AggregateDecl.changes, AggregateDecl.withPrivate, flatten, List.mem_filter,
      List.mem_map]
    refine ⟨⟨a, ?_, rfl⟩, ?_⟩
    · simp [ha, hpriv]
    · simp [expandCalls_delete, hdel]

end Entia.Core
