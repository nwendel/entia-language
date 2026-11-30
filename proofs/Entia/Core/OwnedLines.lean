/-!
# Owned entities with states (SPEC.md §7.14, E5)

An aggregate may own a list of entities (keyed parts with state dimensions,
§7.14.1); this file calls one entity of such a list a "line", after the
order lines the design started from.
The model checker does not track each line. For every **line tag** (the
tuple of a line's dimension tags) it keeps a count capped at `many` (2 or
more): `alpha` below. This file proves that the capped counts are a sound
abstraction of every line operation of §7.14 and that the quantifiers of
§7.14.5 are exact on it:

1. `alpha_append`: `lines.append(p)` adds one line in its start tag.
2. `LineOp.sim`: each line operation (append, remove by key, a move of the
   line with a key, a `for each` over all lines) is matched by the abstract
   operation on the counts. A `for each` is exact (`alpha_map`).
3. `all_iff`, `any_iff`: `all` / `any` / `no` read the counts exactly.
4. `reach_sim`, `safe_transfer`: a simulation maps every reachable concrete
   state into the abstract reachable states, so an invariant that holds on
   every abstract reachable state holds on every concrete one. A violation
   is never missed; an abstract counterexample may be spurious (it may need
   more lines than any real run has), SPEC §7.14.7.

Failure (§7.15) needs no extra proof: a failing action is no step, so it
removes edges from both systems alike, and "some line would fail" is an
`any` test (`any_iff`).

These are the counted semantics per operation. The model checker runs on
the lowering of `Lines.lean`; that the lowering's steps are exactly these
operations, for whole actions, is an open obligation (PLAN.md E5).
-/

namespace Entia.Owned

/-! ## Capped counts -/

/-- A count capped at two: none, one, or two or more. -/
inductive Cnt where
  | zero
  | one
  | many
  deriving DecidableEq, Repr

def cap (n : Nat) : Cnt :=
  if n = 0 then .zero else if n = 1 then .one else .many

def Cnt.inc : Cnt → Cnt
  | .zero => .one
  | _ => .many

def Cnt.add : Cnt → Cnt → Cnt
  | .zero, c => c
  | c, .zero => c
  | _, _ => .many

theorem cap_zero : cap 0 = .zero := rfl

theorem cap_eq_zero {n : Nat} : cap n = .zero ↔ n = 0 := by
  unfold cap; by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;> simp [h0, h1]

theorem cap_succ (n : Nat) : cap (n + 1) = (cap n).inc := by
  unfold cap
  by_cases h0 : n = 0
  · subst h0; rfl
  · by_cases h1 : n = 1
    · subst h1; rfl
    · simp [h0, h1, Cnt.inc]

theorem cap_add (a b : Nat) : cap (a + b) = (cap a).add (cap b) := by
  unfold cap
  by_cases ha0 : a = 0 <;> by_cases ha1 : a = 1 <;> by_cases hb0 : b = 0 <;>
    by_cases hb1 : b = 1 <;> simp [ha0, ha1, hb0, hb1, Cnt.add] <;> omega

/-! ## The abstraction -/

variable {β : Type} [DecidableEq β]

/-- Capped number of lines per line tag. -/
def alpha (xs : List β) : β → Cnt := fun b => cap (xs.count b)

/-- One more line with tag `s`. -/
def incAt (c : β → Cnt) (s : β) : β → Cnt := fun b => if b = s then (c b).inc else c b

theorem alpha_mid (l r : List β) (x : β) :
    alpha (l ++ x :: r) = incAt (alpha (l ++ r)) x := by
  funext b
  simp only [alpha, incAt, List.count_append, List.count_cons]
  by_cases h : b = x
  · subst h; simp [← Nat.add_assoc, cap_succ]
  · have : ¬ (x = b) := fun e => h e.symm
    simp [h, this]

/-- `lines.append(p)`: the new line starts in start tag `s` (§7.14.3). -/
theorem alpha_append (xs : List β) (s : β) : alpha (xs ++ [s]) = incAt (alpha xs) s := by
  simpa using alpha_mid xs [] s

/-! ## Sums over a finite enumeration of line tags -/

def sumBy (L : List β) (h : β → Nat) : Nat := L.foldr (fun u acc => h u + acc) 0

omit [DecidableEq β] in
theorem sumBy_zero (L : List β) : sumBy L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp [sumBy] at *; exact ih

omit [DecidableEq β] in
theorem sumBy_add (L : List β) (g k : β → Nat) :
    sumBy L (fun u => g u + k u) = sumBy L g + sumBy L k := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp only [sumBy, List.foldr_cons] at *; rw [ih]; omega

theorem sumBy_indicator (L : List β) (x : β) :
    sumBy L (fun u => if x = u then 1 else 0) = L.count x := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    simp only [sumBy, List.foldr_cons, List.count_cons] at *
    rw [ih]
    by_cases h : x = u
    · subst h; simp; omega
    · have : ¬ (u = x) := fun e => h e.symm
      simp [h, this]

theorem count_filter_eq (l : List β) (q : β → Bool) (x : β) :
    (l.filter q).count x = if q x then l.count x else 0 := by
  induction l with
  | nil => simp
  | cons u l ih =>
    by_cases hu : q u = true
    · rw [List.filter_cons_of_pos hu, List.count_cons, List.count_cons, ih]
      by_cases hux : u = x
      · subst hux; simp [hu]
      · by_cases hq : q x = true <;> simp [hq, hux]
    · rw [List.filter_cons_of_neg hu, List.count_cons, ih]
      by_cases hux : u = x
      · subst hux; simp [hu]
      · by_cases hq : q x = true <;> simp [hq, hux]

theorem count_univ (univ : List β) (hnd : univ.Nodup) (x : β) (hx : x ∈ univ) :
    univ.count x = 1 := by
  induction univ with
  | nil => simp at hx
  | cons u l ih =>
    rw [List.nodup_cons] at hnd
    rw [List.count_cons]
    by_cases h : u = x
    · subst h
      have : l.count u = 0 := List.count_eq_zero.2 hnd.1
      simp [this]
    · have hx' : x ∈ l := by
        rcases List.mem_cons.1 hx with e | e
        · exact absurd e.symm h
        · exact e
      simp [ih hnd.2 hx', h]

/-- Lines after a `for each` that maps line tag `u` to `f u`: the number with
tag `b` is the sum over the tags `f` sends to `b`. -/
theorem count_map (univ : List β) (hnd : univ.Nodup) (hall : ∀ b, b ∈ univ)
    (f : β → β) (xs : List β) (b : β) :
    (xs.map f).count b = sumBy (univ.filter (fun u => f u = b)) (fun u => xs.count u) := by
  induction xs with
  | nil => simp [sumBy_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons]
    have hfun : (fun u => xs.count u + if (x == u) = true then 1 else 0)
        = (fun u => xs.count u + if x = u then 1 else 0) := by
      funext u; simp
    rw [hfun, sumBy_add, sumBy_indicator, count_filter_eq, count_univ univ hnd x (hall x), ← ih]
    by_cases h : f x = b <;> simp [h]

/-- The abstract `for each`: add up the capped counts of the preimage. -/
def amap (univ : List β) (f : β → β) (c : β → Cnt) : β → Cnt :=
  fun b => (univ.filter (fun u => f u = b)).foldr (fun u acc => (c u).add acc) .zero

omit [DecidableEq β] in
theorem cap_sumBy (L : List β) (h : β → Nat) :
    cap (sumBy L h) = L.foldr (fun u acc => (cap (h u)).add acc) .zero := by
  induction L with
  | nil => rfl
  | cons u L ih => simp only [sumBy, List.foldr_cons] at *; rw [cap_add, ih]

/-- A `for each` is exact on capped counts. -/
theorem alpha_map (univ : List β) (hnd : univ.Nodup) (hall : ∀ b, b ∈ univ)
    (f : β → β) (xs : List β) : alpha (xs.map f) = amap univ f (alpha xs) := by
  funext b
  simp only [alpha, amap]
  rw [count_map univ hnd hall f xs b, cap_sumBy]

/-! ## Quantifiers (§7.14.5) are exact -/

theorem all_iff (p : β → Bool) (xs : List β) :
    xs.all p = true ↔ ∀ b, p b = false → alpha xs b = .zero := by
  simp only [List.all_eq_true, alpha, cap_eq_zero, List.count_eq_zero]
  constructor
  · intro h b hb hm; have := h b hm; simp [hb] at this
  · intro h x hx
    cases hp : p x
    · exact absurd hx (h x hp)
    · rfl

theorem any_iff (p : β → Bool) (xs : List β) :
    xs.any p = true ↔ ∃ b, p b = true ∧ alpha xs b ≠ .zero := by
  simp only [List.any_eq_true, alpha, ne_eq, cap_eq_zero, List.count_eq_zero, Classical.not_not]
  constructor
  · rintro ⟨x, hx, hp⟩; exact ⟨x, hp, hx⟩
  · rintro ⟨x, hp, hx⟩; exact ⟨x, hx, hp⟩

/-! ## Line operations and their abstract counterparts -/

/-- What one action can do to one owned list (§7.14.3–§7.14.4). -/
inductive LineOp (β : Type) where
  /-- `lines.append(p)`: a new line in start tag `s`. -/
  | append (s : β)
  /-- `lines.remove(key)`: one line, in any tag, goes away. -/
  | remove
  /-- `lines[key].d: S -> T`: one line whose tag satisfies `p` gets tag `g`. -/
  | updOne (p : β → Bool) (g : β → β)
  /-- `for each line in lines { ... }`: every line's tag `u` becomes `f u`. -/
  | map (f : β → β)

/-- Concrete semantics on the list of line tags. Keys are not tracked: any
line may be the one the key names, which over-approximates the real run. -/
def LineOp.CStep : LineOp β → List β → List β → Prop
  | .append s, xs, ys => ys = xs ++ [s]
  | .remove, xs, ys => ∃ l r x, xs = l ++ x :: r ∧ ys = l ++ r
  | .updOne p g, xs, ys => ∃ l r x, p x = true ∧ xs = l ++ x :: r ∧ ys = l ++ g x :: r
  | .map f, xs, ys => ys = xs.map f

/-- Abstract semantics on capped counts. `remove` and `updOne` choose the
tag of the line they touch and a predecessor count, so `many` minus one is
`one` or `many`. -/
def LineOp.AStep (univ : List β) : LineOp β → (β → Cnt) → (β → Cnt) → Prop
  | .append s, c, c' => c' = incAt c s
  | .remove, c, c' => ∃ s, c = incAt c' s
  | .updOne p g, c, c' => ∃ s c0, p s = true ∧ c = incAt c0 s ∧ c' = incAt c0 (g s)
  | .map f, c, c' => c' = amap univ f c

theorem LineOp.sim (univ : List β) (hnd : univ.Nodup) (hall : ∀ b, b ∈ univ)
    (op : LineOp β) (xs ys : List β) (h : op.CStep xs ys) :
    op.AStep univ (alpha xs) (alpha ys) := by
  cases op with
  | append s => subst h; exact alpha_append xs s
  | remove =>
    obtain ⟨l, r, x, rfl, rfl⟩ := h
    exact ⟨x, alpha_mid l r x⟩
  | updOne p g =>
    obtain ⟨l, r, x, hp, rfl, rfl⟩ := h
    exact ⟨x, alpha (l ++ r), hp, alpha_mid l r x, alpha_mid l r (g x)⟩
  | map f => subst h; exact alpha_map univ hnd hall f xs

/-- A move of one line is enabled exactly when the counts say some line
is in a source tag (§7.14.3). -/
theorem updOne_enabled_iff (p : β → Bool) (xs : List β) :
    (∃ x ∈ xs, p x = true) ↔ ∃ b, p b = true ∧ alpha xs b ≠ .zero := by
  rw [← any_iff, List.any_eq_true]

/-! ## Soundness of checking the abstract system -/

inductive Reach {S : Type} (init : S → Prop) (step : S → S → Prop) : S → Prop where
  | init {s} : init s → Reach init step s
  | step {s t} : Reach init step s → step s t → Reach init step t

/-- A simulation maps every reachable concrete state into the abstract
reachable states. The concrete state of an aggregate with owned lines is its
tags plus its lists of line tags; the abstract one replaces each list by
`alpha` of it, and `LineOp.sim` gives the step condition per list. -/
theorem reach_sim {S A : Type} (α : S → A) (ci : S → Prop) (cs : S → S → Prop)
    (ai : A → Prop) (as : A → A → Prop)
    (hi : ∀ s, ci s → ai (α s)) (hs : ∀ s t, cs s t → as (α s) (α t)) :
    ∀ s, Reach ci cs s → Reach ai as (α s) := by
  intro s hr
  induction hr with
  | init h => exact .init (hi _ h)
  | step _ hst ih => exact .step ih (hs _ _ hst)

/-- If the abstract checker accepts an invariant that the abstraction reads
exactly (tags, `all`, `any`, `no`), it holds on every concrete run. -/
theorem safe_transfer {S A : Type} (α : S → A) (ci : S → Prop) (cs : S → S → Prop)
    (ai : A → Prop) (as : A → A → Prop)
    (hi : ∀ s, ci s → ai (α s)) (hs : ∀ s t, cs s t → as (α s) (α t))
    (inv : S → Prop) (ainv : A → Prop) (hexact : ∀ s, ainv (α s) → inv s)
    (hsafe : ∀ a, Reach ai as a → ainv a) :
    ∀ s, Reach ci cs s → inv s :=
  fun s hr => hexact s (hsafe _ (reach_sim α ci cs ai as hi hs s hr))

end Entia.Owned
