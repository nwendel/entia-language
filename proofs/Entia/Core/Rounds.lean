/-!
# What a loop leaves (SPEC.md §7.46.10, §7.46.26)

The prover reads a loop that changes the entity of its round, and values
that some rounds set, without knowing how many rounds there are: it reads
one round, for any position, and says from that what holds after the loop
(`crates/entia_prove/src/changes.rs`, `walk`, `written` and `left_before`).
That is what these theorems say.
-/

namespace Entia.Rounds

/-- The rounds `0` to `n - 1`, one after another. -/
def rounds {α : Type} (step : Nat → α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => step n (rounds step n x)

/-- **Each round changes only its own item, so the item at a position is what
the round at that position made of the one that was there**: `change i` is
what round `i` makes of its item, whatever the others hold. -/
theorem walk_items {α : Type} {step : Nat → List α → List α} {change : Nat → α → α}
    (h : ∀ i (xs : List α) j,
      (step i xs)[j]? = if j = i then xs[j]?.map (change i) else xs[j]?)
    (xs : List α) (n j : Nat) :
    (rounds step n xs)[j]? = if j < n then xs[j]?.map (change j) else xs[j]? := by
  induction n with
  | zero => simp [rounds]
  | succ n ih =>
    rw [rounds, h, ih]
    by_cases hj : j = n
    · subst hj; simp
    · have : j < n + 1 ↔ j < n := by omega
      simp [hj, this]

/-- **A place that a round puts a value in that hangs on no other round**
holds what the last round that did so put there, else what it held. -/
theorem written {α : Type} {step : Nat → α → α} {puts : Nat → Prop} [DecidablePred puts]
    {value : Nat → α} (h : ∀ i x, step i x = if puts i then value i else x) (x : α) (n : Nat) :
    (∀ last, last < n → puts last → (∀ i, last < i → i < n → ¬puts i) →
        rounds step n x = value last) ∧
      ((¬∃ i, i < n ∧ puts i) → rounds step n x = x) := by
  induction n with
  | zero => simp [rounds]
  | succ n ih =>
    rw [rounds, h]
    by_cases hp : puts n
    · simp only [hp, if_true]
      refine ⟨fun last hl _ hno => ?_, fun hno => absurd ⟨n, by omega, hp⟩ hno⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
      · exact absurd hp (hno n hl (by omega))
      · rfl
    · simp only [hp, if_false]
      refine ⟨fun last hl hpl hno => ih.1 last ?_ hpl fun i hi hn => hno i hi (by omega),
        fun hno => ih.2 fun ⟨i, hi, hpi⟩ => hno ⟨i, by omega, hpi⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
      · exact hl
      · exact absurd hpl hp

/-- The rounds `0` to `n - 1` of a loop that may return: where `ret i` of what the rounds before
`i` left gives something, the loop ends there with it. -/
def returning {α β : Type} (step : Nat → α → α) (ret : Nat → α → Option β) : Nat → α → Option β
  | 0, _ => none
  | n + 1, x => (returning step ret n x).or (ret n (rounds step n x))

/-- **What the rounds before a round left is known (SPEC.md §7.46.26).** Where it is known, for any
number of rounds, what they leave in the places that a round reads (`known`), it is known what the
loop returns: what the first round that returns gives, each reading what is known; and nothing
where none does. -/
theorem returns_known {α β : Type} {step : Nat → α → α} {ret : Nat → α → Option β} (x : α)
    (known : Nat → α) (h : ∀ n, rounds step n x = known n) (n : Nat) :
    (∀ first value, first < n → ret first (known first) = some value →
        (∀ i, i < first → ret i (known i) = none) → returning step ret n x = some value) ∧
      ((∀ i, i < n → ret i (known i) = none) → returning step ret n x = none) := by
  induction n with
  | zero => simp [returning]
  | succ n ih =>
    rw [returning, h]
    refine ⟨fun first value hl hv hno => ?_, fun hno => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
      · rw [ih.1 first value hl hv hno]; rfl
      · rw [ih.2 hno, hv]; rfl
    · rw [ih.2 fun i hi => hno i (by omega), hno n (by omega)]; rfl

end Entia.Rounds
