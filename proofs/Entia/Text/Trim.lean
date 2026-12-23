/-!
# `trim` (SPEC.md §7.23.8)

`trim` of the standard library takes the spaces, tabs, line feeds and
carriage returns away at the start and the end of a text. The prover does
not know `trim` itself: it knows three facts about it, stated for every
text (`crates/entia_prove`, `uses_trim`), and the trim of each text written
in the program, which the compiler works out with the same definition.
This file defines `trim` on the characters of a text, as the runtime
(`text_trim`) and the compiler (`run::trim`) compute it, and proves the
three facts, so that a proof that uses them is a proof about `trim`:

1. `trim_trim`: trimming twice is trimming once;
2. `length_trim_le`: trimming never makes a text longer;
3. `trim_eq_or_shorter`: a text is its own trim, or its trim is shorter;

the last two together are `trim_shorter`, as the prover states them, and
`length_nonneg` is the prover's fact that a length is never negative.
Each fact the prover states names its theorem here (`FACTS` in
`crates/entia_prove`, SPEC.md §7.59.2).

TRUSTED DEFINITIONS: `blank`, `trim` (they are SPEC.md §7.23.8 itself).
-/

namespace Entia.Text

/-- The characters `trim` takes away: space, tab, line feed, carriage
return. -/
def blank (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- The characters without those at the end that `blank` holds of. -/
def dropEnd (s : List Char) : List Char :=
  ((s.reverse).dropWhile blank).reverse

/-- `trim`: first the start, then the end. -/
def trim (s : List Char) : List Char :=
  dropEnd (s.dropWhile blank)

/-- Nothing is taken from a text whose first character is not blank. -/
theorem dropWhile_of_head (s : List Char)
    (h : ∀ c, s.head? = some c → blank c = false) : s.dropWhile blank = s := by
  cases s with
  | nil => rfl
  | cons c rest =>
    simp only [List.head?_cons, Option.some.injEq, forall_eq'] at h
    simp [h]

/-- The first character left by `dropWhile blank` is not blank. -/
theorem head_dropWhile (s : List Char) :
    ∀ c, (s.dropWhile blank).head? = some c → blank c = false := by
  induction s with
  | nil => simp
  | cons x rest ih =>
    intro c hc
    by_cases hx : blank x = true
    · simp [hx] at hc
      exact ih c hc
    · simp only [Bool.not_eq_true] at hx
      simp [hx] at hc
      subst hc
      exact hx

theorem dropWhile_idem (s : List Char) :
    (s.dropWhile blank).dropWhile blank = s.dropWhile blank :=
  dropWhile_of_head _ (head_dropWhile s)

theorem dropEnd_idem (s : List Char) : dropEnd (dropEnd s) = dropEnd s := by
  simp [dropEnd, dropWhile_idem]

/-- Taking blanks from the end keeps a non-blank first character first. -/
theorem dropEnd_head (s : List Char)
    (h : ∀ c, s.head? = some c → blank c = false) :
    ∀ c, (dropEnd s).head? = some c → blank c = false := by
  intro c hc
  -- `dropEnd s` is a prefix of `s`.
  have hp : dropEnd s <+: s := by
    have h := List.reverse_prefix.mpr (List.dropWhile_suffix (p := blank) (l := s.reverse))
    rw [List.reverse_reverse] at h
    exact h
  obtain ⟨t, ht⟩ := hp
  apply h
  rw [← ht]
  cases hd : dropEnd s with
  | nil => simp [hd] at hc
  | cons y ys => simp [hd] at hc; simp [hc]

/-- 1. Trimming twice is trimming once. -/
theorem trim_trim (s : List Char) : trim (trim s) = trim s := by
  unfold trim
  have hh := dropEnd_head (s.dropWhile blank) (head_dropWhile s)
  rw [dropWhile_of_head _ hh, dropEnd_idem]

/-- The trim of a text is a part of it. -/
theorem trim_infix (s : List Char) : trim s <:+: s := by
  have h1 : s.dropWhile blank <:+ s := List.dropWhile_suffix blank
  have h2 : dropEnd (s.dropWhile blank) <+: s.dropWhile blank := by
    have h := List.reverse_prefix.mpr
      (List.dropWhile_suffix (p := blank) (l := (s.dropWhile blank).reverse))
    rw [List.reverse_reverse] at h
    exact h
  exact h2.isInfix.trans h1.isInfix

/-- 2. Trimming never makes a text longer. -/
theorem length_trim_le (s : List Char) : (trim s).length ≤ s.length :=
  (trim_infix s).length_le

/-- 3. A text is its own trim, or its trim is shorter. -/
theorem trim_eq_or_shorter (s : List Char) :
    trim s = s ∨ (trim s).length < s.length := by
  rcases Nat.lt_or_eq_of_le (length_trim_le s) with h | h
  · exact Or.inr h
  · exact Or.inl ((trim_infix s).eq_of_length h)

/-- The second fact as the prover states it (`TRIM_SHORTER` in
`crates/entia_prove`): trimming never makes a text longer, and a text is
its own trim or its trim is shorter. -/
theorem trim_shorter (s : List Char) :
    (trim s).length ≤ s.length ∧ (trim s = s ∨ (trim s).length < s.length) :=
  ⟨length_trim_le s, trim_eq_or_shorter s⟩

/-- A text's length is never negative (SPEC.md §7.23.7), as the prover
states it of the integer it gives a length (`LENGTH_AT_LEAST_0`). -/
theorem length_nonneg (s : List Char) : (0 : Int) ≤ (s.length : Int) :=
  Int.natCast_nonneg _

/-- The facts for the texts a proof names are enough for an example
(SPEC.md §7.23.8): the prover first states the three facts, and that a
length is at least 0, only for the texts a script trims (`trimmed`) or
measures (`measured`, which holds each trimmed text and its trim), with
`trim` and `length` as functions of the integers that stand for texts.
Texts written in the program get no instances: their trim and length
are stated, and true of the real texts, so they satisfy `h0`-`h2`. The
theorem is applied with them in `trimmed` and `measured` too. Any model of
the instances and the stated facts is then one of the facts for every
text: the named texts and the texts written in the program keep what the
model gives them, every other text is its own trim, and its length is 0. -/
theorem ground_model_extends (trimmed measured : List Int) (tr len : Int → Int)
    (hm : ∀ x ∈ trimmed, x ∈ measured ∧ tr x ∈ measured)
    (h0 : ∀ x ∈ measured, 0 ≤ len x)
    (h1 : ∀ x ∈ trimmed, tr (tr x) = tr x)
    (h2 : ∀ x ∈ trimmed, len (tr x) ≤ len x ∧ (tr x = x ∨ len (tr x) < len x)) :
    ∃ tr' len' : Int → Int,
      (∀ x ∈ trimmed, tr' x = tr x) ∧ (∀ x ∈ measured, len' x = len x) ∧
      (∀ t, 0 ≤ len' t) ∧ (∀ t, tr' (tr' t) = tr' t) ∧
      (∀ t, len' (tr' t) ≤ len' t ∧ (tr' t = t ∨ len' (tr' t) < len' t)) := by
  refine ⟨fun t => if t ∈ trimmed then tr t else t,
    fun t => if t ∈ measured then len t else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; simp [hx]
  · intro x hx; simp [hx]
  · intro t; by_cases h : t ∈ measured
    · simp [h, h0 t h]
    · simp [h]
  · intro t
    by_cases h : t ∈ trimmed
    · by_cases h' : tr t ∈ trimmed
      · simp [h, h', h1 t h]
      · simp [h, h']
    · simp [h]
  · intro t
    by_cases h : t ∈ trimmed
    · have ⟨hx, htx⟩ := hm t h
      simp [h, hx, htx, h2 t h]
    · simp [h]

end Entia.Text
