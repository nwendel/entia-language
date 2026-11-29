import Entia.Core.StateGraph

/-!
# Reference invariant checker (SPEC.md §7.8–§7.9)

Executable breadth-first exploration of the abstract state space. This is the
reference the Rust checker is differentially tested against (E2), and later
the verified checker run by `entia build` (PLAN.md 2.8).
-/

namespace Entia.Core

/-- Enabled transitions from `σ`, in declaration order, with their results. -/
def successors (e : EntityDecl) (σ : AbsState) : List (Transition × AbsState) :=
  e.transitions.filterMap fun t => if t.enabled σ then some (t, t.fire σ) else none

/-- Upper bound on the number of abstract states: the product of dimension sizes. -/
def EntityDecl.stateSpaceSize (e : EntityDecl) : Nat :=
  e.dims.foldl (fun n d => n * d.states.length) 1

/-- BFS. Returns every discovered state with the first path that reached it,
in discovery order. `fuel` bounds the number of dequeued states. -/
def bfs (e : EntityDecl) :
    Nat → List (AbsState × List Transition) → List AbsState →
    List (AbsState × List Transition) → List (AbsState × List Transition)
  | 0, _, _, found => found
  | _ + 1, [], _, found => found
  | fuel + 1, (σ, path) :: queue, seen, found =>
    let (queue', seen') := (successors e σ).foldl
      (fun (q, s) (t, σ') =>
        if s.contains σ' then (q, s) else (q ++ [(σ', path ++ [t])], s ++ [σ']))
      (queue, seen)
    bfs e fuel queue' seen' (found ++ [(σ, path)])

def explore (e : EntityDecl) : List (AbsState × List Transition) :=
  bfs e (e.stateSpaceSize + 1) [(e.initial, [])] [e.initial] []

structure Violation where
  /-- Index into `EntityDecl.invariants`. -/
  index : Nat
  invariant : Name
  path : List Transition
  state : AbsState
  deriving Repr

structure CheckResult where
  violations : List Violation
  /-- (dimension index, state index) pairs that occur in no reachable state. -/
  unreachable : List (Nat × Nat)
  /-- Indices of transitions enabled in no reachable state. -/
  dead : List Nat
  deriving Repr

/-- `violations` is covered by `check_complete` and `counterexample_valid`.
The `unreachable` and `dead` lists (W0301, W0302) are warnings and are NOT
covered by any theorem: they are tested, not verified. -/
def check (e : EntityDecl) : CheckResult :=
  let reach := explore e
  let violations := (List.range e.invariants.length).filterMap fun i =>
    match e.invariants[i]? with
    | none => none
    | some inv =>
      (reach.find? fun (σ, _) => !inv.expr.eval σ).map fun (σ, p) => ⟨i, inv.name, p, σ⟩
  let unreachable := (List.range e.dims.length).flatMap fun i =>
    (List.range ((e.dims.getD i ⟨"", []⟩).states.length)).filterMap fun j =>
      if reach.any (fun (σ, _) => σ.getD i 0 == j) then none else some (i, j)
  let dead := (List.range e.transitions.length).filter fun k =>
    match e.transitions[k]? with
    | some t => !(reach.any fun (σ, _) => t.enabled σ)
    | none => false
  { violations, unreachable, dead }

/-! ## Rendering, for comparison with conformance expectations -/

def EntityDecl.dimName (e : EntityDecl) (i : Nat) : Name :=
  (e.dims.getD i ⟨"?", []⟩).name

def EntityDecl.stateName (e : EntityDecl) (i j : Nat) : Name :=
  ((e.dims.getD i ⟨"?", []⟩).states.getD j ⟨"?", []⟩).name

/-- Renders a path as `dimension: From -> To` steps (SPEC §7.8). -/
def EntityDecl.renderPath (e : EntityDecl) (path : List Transition) : List String :=
  (path.foldl (fun (σ, out) t =>
      (t.fire σ, out ++ [s!"{e.dimName t.dim}: {e.stateName t.dim (σ.getD t.dim 0)} -> \
        {e.stateName t.dim t.target}"]))
    (e.initial, [])).2

/-- Compact summary: violated invariants with paths, unreachable states, dead transitions. -/
def EntityDecl.summary (e : EntityDecl) : List String :=
  let r := check e
  r.violations.map (fun v => s!"E0300 {v.invariant}: {e.renderPath v.path}") ++
  r.unreachable.map (fun (i, j) => s!"W0301 {e.dimName i}.{e.stateName i j}") ++
  r.dead.map (fun k => s!"W0302 transition {k}")

/-! ## Proof obligations (E2). Tracked like failing tests until proved. -/

/-- Completeness per invariant (SPEC §7.8 "each violated invariant is
reported"): an invariant with no reported violation holds in every reachable
state. Implies `EntityDecl.Safe` when nothing is reported. -/
theorem check_complete (e : EntityDecl) (hw : e.Wf) (i : Nat) (inv : Invariant)
    (hi : e.invariants[i]? = some inv)
    (h : ∀ v ∈ (check e).violations, v.index ≠ i) :
    ∀ σ, Reachable e σ → inv.expr.eval σ = true := by
  sorry

/-- Every reported counterexample is a real path of enabled declared
transitions from the initial state, ending in a state that violates the
invariant at `v.index`, and no shorter path reaches a violating state
(SPEC §7.8 "shortest"). -/
theorem counterexample_valid (e : EntityDecl) (hw : e.Wf) (v : Violation)
    (h : v ∈ (check e).violations) :
    ∃ inv, e.invariants[v.index]? = some inv ∧ inv.name = v.invariant ∧
      (∀ t ∈ v.path, t ∈ e.transitions) ∧
      runPath e.initial v.path = some v.state ∧
      inv.expr.eval v.state = false ∧
      ∀ (p : List Transition) (σ : AbsState), (∀ t ∈ p, t ∈ e.transitions) →
        runPath e.initial p = some σ → inv.expr.eval σ = false →
        v.path.length ≤ p.length := by
  sorry

/-- Corollary of `check_complete`: nothing reported means the entity is safe. -/
theorem check_sound (e : EntityDecl) (hw : e.Wf) (h : (check e).violations = []) :
    e.Safe := by
  intro σ hr inv hinv
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hinv
  exact check_complete e hw i inv hi (by simp [h]) σ hr

end Entia.Core
