import Entia.Core.StateGraph

/-!
# Reference invariant checker (SPEC.md §7.8–§7.9)

Executable breadth-first exploration of the abstract state space, level by
level. This is the reference the Rust checker is differentially tested
against (the conformance suite runs it through `entia-ref`, see `Main.lean`),
and later the verified checker run by `entia build` (PLAN.md 2.8).

`check_complete` and `counterexample_valid` at the end are fully proved.
-/

namespace Entia.Core

/-- A discovered state, with the initial state and the first path of change
actions that reached it: `(state, start, path)`. -/
abbrev Entry := AbsState × AbsState × List Action

/-- Enabled change actions from `σ`, in action order, with their results. -/
def successors (e : AggregateDecl) (σ : AbsState) : List (Action × AbsState) :=
  e.changes.filterMap fun a => if a.enabled σ then some (a, a.fire σ) else none

/-- Every abstract state over dimensions of the given sizes. -/
def allStates : List Nat → List AbsState
  | [] => [[]]
  | n :: ns => (List.range n).flatMap fun j => (allStates ns).map (j :: ·)

/-- Upper bound on the number of abstract states: the product of dimension sizes. -/
def AggregateDecl.stateSpaceSize (e : AggregateDecl) : Nat :=
  (e.dims.map (·.states.length)).foldr (· * ·) 1

/-- The successor entries of a BFS level, in order (states may repeat). -/
def candidates (e : AggregateDecl) (frontier : List Entry) : List Entry :=
  frontier.flatMap fun x => (successors e x.1).map fun (a, σ') => (σ', x.2.1, x.2.2 ++ [a])

/-- Keeps the candidates whose state is not yet seen, first occurrence first. -/
def addNew : List AbsState → List Entry → List Entry
  | _, [] => []
  | seen, x :: xs => if x.1 ∈ seen then addNew seen xs else x :: addNew (x.1 :: seen) xs

/-- The next BFS level: successors of the frontier not visited before. -/
def expand (e : AggregateDecl) (visited frontier : List Entry) : List Entry :=
  addNew (visited.map Prod.fst) (candidates e frontier)

/-- Explores level by level. `fuel` bounds the number of levels; the proofs
show it never runs out (each level adds a new state). -/
def levels (e : AggregateDecl) : Nat → List Entry → List Entry → List Entry
  | 0, visited, _ => visited
  | _ + 1, visited, [] => visited
  | fuel + 1, visited, x :: xs =>
    let next := expand e visited (x :: xs)
    levels e fuel (visited ++ next) next

/-- Level 0: the initial states in order, each first occurrence once. -/
def startLevel (e : AggregateDecl) : List Entry :=
  addNew [] (e.initials.map fun σ => (σ, σ, []))

/-- Every reachable state with a shortest path to it, in BFS discovery order. -/
def explore (e : AggregateDecl) : List Entry :=
  levels e (e.stateSpaceSize + 1) (startLevel e) (startLevel e)

structure Violation where
  /-- Index into `AggregateDecl.invariants`. -/
  index : Nat
  invariant : Name
  /-- The initial state the counterexample starts in. -/
  start : AbsState
  path : List Action
  state : AbsState
  deriving Repr

structure CheckResult where
  violations : List Violation
  /-- (dimension index, state index) pairs that occur in no reachable state. -/
  unreachable : List (Nat × Nat)
  /-- Indices of actions (change or delete) enabled in no reachable state. -/
  dead : List Nat
  deriving Repr

/-- `violations` is covered by `check_complete` and `counterexample_valid`.
The `unreachable` and `dead` lists (W0301, W0302) are warnings and are NOT
covered by any theorem: they are tested, not verified. -/
def check (e : AggregateDecl) : CheckResult :=
  let reach := explore e
  let violations := (List.range e.invariants.length).filterMap fun i =>
    match e.invariants[i]? with
    | none => none
    | some inv =>
      (reach.find? fun x => !inv.expr.eval x.1).map fun x => ⟨i, inv.name, x.2.1, x.2.2, x.1⟩
  let unreachable := (List.range e.dims.length).flatMap fun i =>
    (List.range ((e.dims.getD i ⟨"", []⟩).states.length)).filterMap fun j =>
      if reach.any (fun x => x.1.getD i 0 == j) then none else some (i, j)
  let dead := (List.range e.actions.length).filter fun k =>
    match e.actions[k]? with
    | some a => !(reach.any fun x => a.enabled x.1)
    | none => false
  { violations, unreachable, dead }

/-! ## Rendering, for comparison with conformance expectations -/

def AggregateDecl.dimName (e : AggregateDecl) (i : Nat) : Name :=
  (e.dims.getD i ⟨"?", []⟩).name

def AggregateDecl.stateName (e : AggregateDecl) (i j : Nat) : Name :=
  ((e.dims.getD i ⟨"?", []⟩).states.getD j ⟨"?", []⟩).name

/-- Renders a path as `action { dimension: From -> To, ... }` steps (SPEC §7.8.1). -/
def AggregateDecl.renderPath (e : AggregateDecl) (start : AbsState) (path : List Action) :
    List String :=
  (path.foldl (fun (σ, out) a =>
      (a.fire σ, out ++ [s!"{a.name} " ++ toString (a.moves.map fun m =>
        s!"{e.dimName m.dim}: {e.stateName m.dim (σ.getD m.dim 0)} -> \
          {e.stateName m.dim m.target}")]))
    (start, [])).2

/-- Compact summary: violated invariants with paths, unreachable states, dead actions. -/
def AggregateDecl.summary (e : AggregateDecl) : List String :=
  let r := check e
  r.violations.map (fun v => s!"E0300 {v.invariant}: {e.renderPath v.start v.path}") ++
  r.unreachable.map (fun (i, j) => s!"W0301 {e.dimName i}.{e.stateName i j}") ++
  r.dead.map (fun k => s!"W0302 action {k}")

/-! ## Lemmas -/

section Lemmas
variable {e : AggregateDecl}

/-- Paths made of declared change actions. -/
def Declared (e : AggregateDecl) (p : List Action) : Prop := ∀ a ∈ p, a ∈ e.changes

theorem runPath_append_single (σ : AbsState) (p : List Action) (t : Action) :
    runPath σ (p ++ [t]) =
      (runPath σ p).bind fun σ₀ => if t.enabled σ₀ then some (t.fire σ₀) else none := by
  induction p generalizing σ with
  | nil => simp [runPath]
  | cons t' p ih =>
    simp only [List.cons_append, runPath]
    split
    · exact ih _
    · rfl

theorem declared_append {p q : List Action} :
    Declared e (p ++ q) ↔ Declared e p ∧ Declared e q := by
  simp [Declared, or_imp, forall_and]

theorem mem_allStates : ∀ (ns : List Nat) (σ : AbsState), σ.length = ns.length →
    (∀ (i : Nat) (h : i < σ.length) (h' : i < ns.length), σ[i] < ns[i]) → σ ∈ allStates ns
  | [], [], _, _ => by simp [allStates]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | n :: ns, j :: σ, hl, hi => by
    simp only [allStates, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨j, ?_, σ, mem_allStates ns σ (by simpa using hl) ?_, rfl⟩
    · simpa using hi 0 (by simp) (by simp)
    · intro i h h'
      simpa using hi (i + 1) (by simpa using h) (by simpa using h')

theorem length_allStates : ∀ ns : List Nat, (allStates ns).length = ns.foldr (· * ·) 1
  | [] => by simp [allStates]
  | n :: ns => by
    simp only [allStates, List.length_flatMap, List.length_map, length_allStates ns,
      List.foldr_cons]
    rw [List.map_const', List.sum_replicate_nat, List.length_range]

theorem wf_mem_allStates (σ : AbsState) (h : e.WfState σ) :
    σ ∈ allStates (e.dims.map (·.states.length)) := by
  obtain ⟨hl, hi⟩ := h
  refine mem_allStates _ σ (by simpa using hl) ?_
  intro i h h'
  simpa using hi i h (by simpa using h')

/-- Pigeonhole: a duplicate-free list inside another is no longer. -/
theorem nodup_length_le {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ a ∈ l₁, a ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => by simp
  | a :: l₁, l₂, hn, hs => by
    rw [List.nodup_cons] at hn
    have ha : a ∈ l₂ := hs a (by simp)
    have := nodup_length_le l₁ (l₂.erase a) hn.2 fun b hb =>
      (List.mem_erase_of_ne (fun (hba : b = a) => hn.1 (hba ▸ hb))).2 (hs b (by simp [hb]))
    rw [List.length_erase_of_mem ha] at this
    have : 0 < l₂.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem mem_candidates {f : List Entry} {c : Entry} :
    c ∈ candidates e f ↔ ∃ x ∈ f, ∃ t ∈ e.changes, t.enabled x.1 = true ∧
      c = (t.fire x.1, x.2.1, x.2.2 ++ [t]) := by
  simp only [candidates, successors, List.mem_flatMap, List.mem_map, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, ⟨t, σ'⟩, ⟨t', ht', hen⟩, rfl⟩
    refine ⟨x, hx, t', ht', ?_⟩
    split at hen
    · next h => cases hen; exact ⟨h, rfl⟩
    · cases hen
  · rintro ⟨x, hx, t, ht, hen, rfl⟩
    exact ⟨x, hx, (t, t.fire x.1), ⟨t, ht, by simp [hen]⟩, rfl⟩

theorem addNew_sub : ∀ (seen : List AbsState) (cs : List Entry), ∀ x ∈ addNew seen cs, x ∈ cs
  | _, [] => by simp [addNew]
  | seen, c :: cs => by
    intro x hx
    simp only [addNew] at hx
    split at hx
    · exact List.mem_cons_of_mem _ (addNew_sub seen cs x hx)
    · rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · exact List.mem_cons_of_mem _ (addNew_sub _ cs x hx)

theorem addNew_fresh : ∀ (seen : List AbsState) (cs : List Entry),
    ((addNew seen cs).map Prod.fst).Nodup ∧ ∀ x ∈ addNew seen cs, x.1 ∉ seen
  | _, [] => by simp [addNew]
  | seen, c :: cs => by
    simp only [addNew]
    split
    · exact addNew_fresh seen cs
    · next hc =>
      obtain ⟨hn, hf⟩ := addNew_fresh (c.1 :: seen) cs
      refine ⟨?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hn⟩
        intro hm
        obtain ⟨y, hy, hyc⟩ := List.mem_map.1 hm
        exact hf y hy (by simp [hyc])
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hc
        · exact fun h => hf x hx (List.mem_cons_of_mem _ h)

theorem addNew_cover : ∀ (seen : List AbsState) (cs : List Entry), ∀ c ∈ cs,
    c.1 ∈ seen ∨ c.1 ∈ (addNew seen cs).map Prod.fst
  | _, [] => by simp
  | seen, c :: cs => by
    intro d hd
    simp only [addNew]
    split
    · next hc =>
      rcases List.mem_cons.1 hd with rfl | hd
      · exact .inl hc
      · exact addNew_cover seen cs d hd
    · rcases List.mem_cons.1 hd with rfl | hd
      · exact .inr (by simp)
      · rcases addNew_cover (c.1 :: seen) cs d hd with h | h
        · rcases List.mem_cons.1 h with h | h
          · exact .inr (by simp [h])
          · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)

/-- `find?` returns an element no later than any other match. -/
theorem find?_first {α : Type} {R : α → α → Prop} {p : α → Bool} :
    ∀ {l : List α} {x y : α}, l.Pairwise R → l.find? p = some x → y ∈ l → p y = true →
      x = y ∨ R x y
  | [], _, _, _, h, _, _ => by simp at h
  | a :: l, x, y, hl, hf, hy, hp => by
    rw [List.pairwise_cons] at hl
    simp only [List.find?_cons] at hf
    split at hf
    · cases hf
      rcases List.mem_cons.1 hy with rfl | hy
      · exact .inl rfl
      · exact .inr (hl.1 y hy)
    · next hpa =>
      rcases List.mem_cons.1 hy with rfl | hy
      · exact absurd hp (by simp [hpa])
      · exact find?_first hl.2 hf hy hp

end Lemmas

/-! ## The BFS invariant -/

/-- What holds after `k` levels: `v` is everything visited, `f` the last level. -/
structure LevelInv (e : AggregateDecl) (k : Nat) (v f : List Entry) : Prop where
  valid : ∀ x ∈ v, Declared e x.2.2 ∧ x.2.1 ∈ e.initials ∧ runPath x.2.1 x.2.2 = some x.1
  nodup : (v.map Prod.fst).Nodup
  len_le : ∀ x ∈ v, x.2.2.length ≤ k
  front_sub : ∀ x ∈ f, x ∈ v
  front_len : ∀ x ∈ f, x.2.2.length = k
  len_eq_front : ∀ x ∈ v, x.2.2.length = k → x ∈ f
  shortest : ∀ x ∈ v, ∀ σ₀ ∈ e.initials, ∀ q, Declared e q → runPath σ₀ q = some x.1 →
    x.2.2.length ≤ q.length
  cover : ∀ σ₀ ∈ e.initials, ∀ q σ, Declared e q → runPath σ₀ q = some σ → q.length ≤ k →
    σ ∈ v.map Prod.fst
  sorted : v.Pairwise fun a b => a.2.2.length ≤ b.2.2.length
  size : f ≠ [] → k + 1 ≤ v.length

theorem mem_startLevel {e : AggregateDecl} {x : Entry} (hx : x ∈ startLevel e) :
    x.1 ∈ e.initials ∧ x.2.1 = x.1 ∧ x.2.2 = [] := by
  have := addNew_sub [] _ x hx
  obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 this
  exact ⟨hσ, rfl, rfl⟩

theorem levelInv_init (e : AggregateDecl) :
    LevelInv e 0 (startLevel e) (startLevel e) where
  valid := by
    intro x hx
    obtain ⟨hi, hs, hp⟩ := mem_startLevel hx
    rw [hs, hp]
    exact ⟨by simp [Declared], hi, by simp [runPath]⟩
  nodup := (addNew_fresh [] _).1
  len_le := by
    intro x hx
    simp [(mem_startLevel hx).2.2]
  front_sub := fun x hx => hx
  front_len := by
    intro x hx
    simp [(mem_startLevel hx).2.2]
  len_eq_front := fun x hx _ => hx
  shortest := by
    intro x hx
    simp [(mem_startLevel hx).2.2]
  cover := by
    intro σ₀ hσ₀ q σ _ hr hq
    have : q = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [runPath] at hr
    subst hr
    have hc : (σ₀, σ₀, ([] : List Action)) ∈ e.initials.map fun σ => (σ, σ, ([] : List Action)) :=
      List.mem_map.2 ⟨σ₀, hσ₀, rfl⟩
    rcases addNew_cover [] _ _ hc with h | h
    · simp at h
    · exact h
  sorted := by
    rw [List.pairwise_iff_forall_sublist]
    intro a b hab
    rw [(mem_startLevel (hab.subset (by simp))).2.2, (mem_startLevel (hab.subset (by simp))).2.2]
    exact Nat.le_refl _
  size := by
    intro hne
    have := List.length_pos_iff.2 hne
    omega

theorem levelInv_step {e : AggregateDecl} {k : Nat} {v f : List Entry}
    (I : LevelInv e k v f) (hf : f ≠ []) :
    LevelInv e (k + 1) (v ++ expand e v f) (expand e v f) := by
  -- Facts about the new level.
  have hsub := addNew_sub (v.map Prod.fst) (candidates e f)
  obtain ⟨hnd, hfresh⟩ := addNew_fresh (v.map Prod.fst) (candidates e f)
  have hcov := addNew_cover (v.map Prod.fst) (candidates e f)
  have hnew : ∀ x ∈ expand e v f, ∃ y ∈ f, ∃ t ∈ e.changes, t.enabled y.1 = true ∧
      x = (t.fire y.1, y.2.1, y.2.2 ++ [t]) := fun x hx => mem_candidates.1 (hsub x hx)
  have new_len : ∀ x ∈ expand e v f, x.2.2.length = k + 1 := by
    intro x hx
    obtain ⟨y, hy, t, -, -, rfl⟩ := hnew x hx
    simp [I.front_len y hy]
  have new_valid : ∀ x ∈ expand e v f,
      Declared e x.2.2 ∧ x.2.1 ∈ e.initials ∧ runPath x.2.1 x.2.2 = some x.1 := by
    intro x hx
    obtain ⟨y, hy, t, ht, hen, rfl⟩ := hnew x hx
    obtain ⟨hd, hi, hr⟩ := I.valid y (I.front_sub y hy)
    refine ⟨declared_append.2 ⟨hd, by simp [Declared, ht]⟩, hi, ?_⟩
    simp [runPath_append_single, hr, hen]
  -- Extending a covered path by one step.
  have cover_succ : ∀ σ₀ ∈ e.initials, ∀ q σ, Declared e q → runPath σ₀ q = some σ →
      q.length = k + 1 → σ ∈ (v ++ expand e v f).map Prod.fst := by
    intro σ₀ hσ₀ q σ hd hr hl
    rcases List.eq_nil_or_concat q with rfl | ⟨q₀, t, rfl⟩
    · simp at hl
    rw [List.concat_eq_append] at hd hr hl
    obtain ⟨hd₀, ht⟩ := declared_append.1 hd
    rw [runPath_append_single] at hr
    cases hr₀ : runPath σ₀ q₀ with
    | none => simp [hr₀] at hr
    | some σ₁ =>
      simp only [hr₀, Option.bind_some] at hr
      split at hr
      · next hen =>
        cases hr
        have hl₀ : q₀.length = k := by simpa using hl
        obtain ⟨y, hy, hyσ⟩ := List.mem_map.1 (I.cover σ₀ hσ₀ q₀ σ₁ hd₀ hr₀ (by omega))
        subst hyσ
        have hyk := I.len_le y hy
        rcases Nat.lt_or_eq_of_le hyk with hlt | heq
        · -- Already closed: the path through `y` is short enough.
          obtain ⟨hyd, hyi, hyr⟩ := I.valid y hy
          have := I.cover y.2.1 hyi (y.2.2 ++ [t]) (t.fire y.1)
            (declared_append.2 ⟨hyd, ht⟩) (by simp [runPath_append_single, hyr, hen])
            (by simp; omega)
          rw [List.map_append]
          exact List.mem_append_left _ this
        · have hyf := I.len_eq_front y hy heq
          have hc : (t.fire y.1, y.2.1, y.2.2 ++ [t]) ∈ candidates e f :=
            mem_candidates.2 ⟨y, hyf, t, ht _ (by simp), hen, rfl⟩
          rw [List.map_append]
          rcases hcov _ hc with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ h
      · cases hr
  refine
    { valid := ?_, nodup := ?_, len_le := ?_, front_sub := ?_, front_len := new_len,
      len_eq_front := ?_, shortest := ?_, cover := ?_, sorted := ?_, size := ?_ }
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact I.valid x hx
    · exact new_valid x hx
  · rw [List.map_append, List.nodup_append]
    refine ⟨I.nodup, hnd, ?_⟩
    intro a ha b hb hab
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
    exact hfresh y hy (hab ▸ ha)
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact Nat.le_succ_of_le (I.len_le x hx)
    · exact Nat.le_of_eq (new_len x hx)
  · exact fun x hx => List.mem_append_right _ hx
  · intro x hx hl
    rcases List.mem_append.1 hx with hx | hx
    · have := I.len_le x hx; omega
    · exact hx
  · intro x hx σ₀ hσ₀ q hd hr
    rcases List.mem_append.1 hx with hx | hx
    · exact I.shortest x hx σ₀ hσ₀ q hd hr
    · rw [new_len x hx]
      apply Nat.not_lt.1
      intro hq
      exact hfresh x hx (I.cover σ₀ hσ₀ q x.1 hd hr (by omega))
  · intro σ₀ hσ₀ q σ hd hr hl
    rcases Nat.lt_or_eq_of_le hl with hlt | heq
    · rw [List.map_append]
      exact List.mem_append_left _ (I.cover σ₀ hσ₀ q σ hd hr (by omega))
    · exact cover_succ σ₀ hσ₀ q σ hd hr heq
  · rw [List.pairwise_append]
    refine ⟨I.sorted, ?_, ?_⟩
    · rw [List.pairwise_iff_forall_sublist]
      intro a b hab
      rw [new_len a (hab.subset (by simp)), new_len b (hab.subset (by simp))]
      exact Nat.le_refl _
    · intro a ha b hb
      rw [new_len b hb]
      exact Nat.le_succ_of_le (I.len_le a ha)
  · intro hne
    have h1 := I.size hf
    have h2 : 0 < (expand e v f).length := List.length_pos_iff.2 hne
    simp only [List.length_append]
    omega

/-- Visited states are well-formed, so there are at most `stateSpaceSize`. -/
theorem visited_le {e : AggregateDecl} (hw : e.Wf) {k : Nat} {v f : List Entry}
    (I : LevelInv e k v f) : v.length ≤ e.stateSpaceSize := by
  have h := nodup_length_le (v.map Prod.fst) (allStates (e.dims.map (·.states.length)))
    I.nodup fun σ hσ => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hσ
      obtain ⟨hd, hi, hr⟩ := I.valid x hx
      exact wf_mem_allStates _
        (reachable_wf e hw (runPath_reachable e x.2.2 _ _ (.init hi) hd hr))
  rw [List.length_map, length_allStates] at h
  exact h

/-- The result of `levels` satisfies the invariant with an empty last level. -/
theorem levels_inv {e : AggregateDecl} (hw : e.Wf) :
    ∀ (n k : Nat) (v f : List Entry), LevelInv e k v f → n + k = e.stateSpaceSize + 1 →
      ∃ k', LevelInv e k' (levels e n v f) []
  | 0, k, v, f, I, hn => by
    refine ⟨k, ?_⟩
    have hf : f = [] := by
      apply Classical.byContradiction
      intro hf
      have := I.size hf
      have := visited_le hw I
      omega
    subst hf
    simpa [levels] using I
  | n + 1, k, v, [], I, _ => ⟨k, by simpa [levels] using I⟩
  | n + 1, k, v, x :: xs, I, hn => by
    simp only [levels]
    exact levels_inv hw n (k + 1) _ _ (levelInv_step I (by simp)) (by omega)

theorem explore_inv (e : AggregateDecl) (hw : e.Wf) : ∃ k, LevelInv e k (explore e) [] :=
  levels_inv hw _ 0 _ _ (levelInv_init e) (by omega)

/-- Every reachable state is explored. -/
theorem explore_complete (e : AggregateDecl) (hw : e.Wf) {σ : AbsState} (hr : Reachable e σ) :
    σ ∈ (explore e).map Prod.fst := by
  obtain ⟨k, I⟩ := explore_inv e hw
  induction hr with
  | init h => exact I.cover _ h [] _ (by simp [Declared]) rfl (by simp)
  | step _ hs ih =>
    cases hs with
    | fire t σ ht hen =>
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ih
      obtain ⟨hyd, hyi, hyr⟩ := I.valid y hy
      have hlt : y.2.2.length < k := by
        rcases Nat.lt_or_eq_of_le (I.len_le y hy) with h | h
        · exact h
        · exact absurd (I.len_eq_front y hy h) (by simp)
      exact I.cover _ hyi (y.2.2 ++ [t]) _ (declared_append.2 ⟨hyd, by simp [Declared, ht]⟩)
        (by simp [runPath_append_single, hyr, hen]) (by simp; omega)

theorem mem_violations {e : AggregateDecl} {v : Violation} :
    v ∈ (check e).violations ↔ ∃ inv, e.invariants[v.index]? = some inv ∧
      inv.name = v.invariant ∧
      (explore e).find? (fun x => !inv.expr.eval x.1) = some (v.state, v.start, v.path) := by
  simp only [check, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨i, -, h⟩
    split at h
    · cases h
    · next inv hinv =>
      obtain ⟨⟨σ, σ₀, p⟩, hf, hv⟩ := Option.map_eq_some_iff.1 h
      subst hv
      exact ⟨inv, hinv, rfl, hf⟩
  · rintro ⟨inv, hinv, hname, hf⟩
    refine ⟨v.index, (List.getElem?_eq_some_iff.1 hinv).1, ?_⟩
    rw [hinv]
    simp only
    rw [hf]
    cases v
    simp_all

/-! ## Proof obligations (E2, generalized to actions in E3) -/

/-- Completeness per invariant (SPEC §7.8 "each violated invariant is
reported"): an invariant with no reported violation holds in every reachable
state. Implies `AggregateDecl.Safe` when nothing is reported. -/
theorem check_complete (e : AggregateDecl) (hw : e.Wf) (i : Nat) (inv : Invariant)
    (hi : e.invariants[i]? = some inv)
    (h : ∀ v ∈ (check e).violations, v.index ≠ i) :
    ∀ σ, Reachable e σ → inv.expr.eval σ = true := by
  intro σ hr
  cases hf : (explore e).find? (fun x => !inv.expr.eval x.1) with
  | some x =>
    exact absurd rfl
      (h ⟨i, inv.name, x.2.1, x.2.2, x.1⟩ (mem_violations.2 ⟨inv, hi, rfl, by simp [hf]⟩))
  | none =>
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (explore_complete e hw hr)
    have := List.find?_eq_none.1 hf y hy
    simpa using this

/-- Every reported counterexample starts in an initial state and is a real
path of enabled declared change actions, ending in a state that violates the
invariant at `v.index`, and no path from any initial state reaches a
violating state in fewer steps (SPEC §7.8 "shortest"). -/
theorem counterexample_valid (e : AggregateDecl) (hw : e.Wf) (v : Violation)
    (h : v ∈ (check e).violations) :
    ∃ inv, e.invariants[v.index]? = some inv ∧ inv.name = v.invariant ∧
      v.start ∈ e.initials ∧
      (∀ a ∈ v.path, a ∈ e.changes) ∧
      runPath v.start v.path = some v.state ∧
      inv.expr.eval v.state = false ∧
      ∀ σ₀ ∈ e.initials, ∀ (p : List Action) (σ : AbsState), (∀ a ∈ p, a ∈ e.changes) →
        runPath σ₀ p = some σ → inv.expr.eval σ = false →
        v.path.length ≤ p.length := by
  obtain ⟨inv, hinv, hname, hf⟩ := mem_violations.1 h
  obtain ⟨k, I⟩ := explore_inv e hw
  have hmem := List.mem_of_find?_eq_some hf
  obtain ⟨hd, hi, hr⟩ := I.valid _ hmem
  have hbad : inv.expr.eval v.state = false := by simpa using List.find?_some hf
  refine ⟨inv, hinv, hname, hi, hd, hr, hbad, ?_⟩
  intro σ₀ hσ₀ p σ hp hpr hσ
  obtain ⟨y, hy, rfl⟩ :=
    List.mem_map.1 (explore_complete e hw (runPath_reachable e p _ _ (.init hσ₀) hp hpr))
  have hys := I.shortest y hy σ₀ hσ₀ p hp hpr
  rcases find?_first I.sorted hf hy (by simpa using hσ) with heq | hle
  · rw [← heq] at hys; exact hys
  · exact Nat.le_trans hle hys

/-- Corollary of `check_complete`: nothing reported means the aggregate is safe. -/
theorem check_sound (e : AggregateDecl) (hw : e.Wf) (h : (check e).violations = []) :
    e.Safe := by
  intro σ hr inv hinv
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hinv
  exact check_complete e hw i inv hi (by simp [h]) σ hr

end Entia.Core
