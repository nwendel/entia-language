import Entia.Core.Expr

/-!
# Sums over a range of numbers (SPEC.md §7.46, V3)

The prover (`crates/entia_prove/src/sums.rs`) reads a loop whose rounds
only add to `var`s declared before it exactly: after the loop each `var`
is what it was plus the sum, over the loop's numbers, of what a round
adds (`iterate_adds`). It then writes that sum as solver terms, by the
facts below, each proved here once for every commutative ring (so for
the integers and for the numbers the prover reads decimals as):

- `sumRange_add`, `sumRange_mul`, `sumRange_neg`: what does not depend on
  the number comes out of the sum;
- `sumRange_const`: a sum of one number is that many times it;
- `sumRange_point`: `[i = k]` keeps the one number `k`;
- `sumRange_atMost`, `sumRange_atLeast`: `[i <= k]`, `[k <= i]` narrow
  the range;
- `sumRange_move`, `sumRange_back`: a sum that reads only `i + k`, or only
  `k - i`, is the sum over the range moved by `k`, or turned round; and
  `every_move`, `every_back`: so is what holds of every one of them;
- `sumRange_split`: a sum over a list that a loop appended to is the sum over
  what it had and the sum over what was appended;
- `sumRange_made`, `made_count`: a sum over the items that rounds appended is
  the sum over those rounds, and there are as many as rounds that did;
- `sumRange_steps`: for ANY function `P` with `P t - P (t - 1) = f t` for
  every `t`, the sum from `lo` to `hi` is `P hi - P (lo - 1)`; and
  `prefix_step`: such a `P` exists for every `f`. So the prover may
  declare `P` as a function of its own, state that difference at the
  numbers it uses, and write the sum with it: that assumes nothing.
- `sumRange_indicator`: a sum of 0s and 1s is between 0 and the number
  of numbers (for the integers).
- `sumRange_swap`: a sum in a sum added up in the other order, and
  `sumRange_first`: of several rounds only the first adds something, as
  `countBy` counts (SPEC.md §7.46.20).
- `sumRange_nonneg`, `sumRange_nonpos`: a sum has the sign all its terms
  have (for every ordered ring), and `sumRange_le`: it is at most another
  over the same numbers where each of its terms is; `sumRange_more`: also over
  more numbers, where what they add is not below 0; `sumRange_one`: one of
  numbers from 0 on is at least each of them.
- `part_ranks`, `sumRange_parts`: rounds that append several items each, and
  the sum over those items (SPEC.md §7.46.13);
- `same_places`, `parts_listed`, `through_places`, `backward_places`,
  `places_split`: two lists compared by the places of their items (SPEC.md
  §7.46.14);
- `ite_split`, `ind_not`, `ind_and`, `ind_sq`: an `if` is `b + [c] * (a -
  b)`, and how indicators of conditions combine; that is all the normal
  form of the prover uses besides the ring laws.
- `sumRange_last`: the last number of a range on its own (an item an
  `append` put at the end of a list);
- `sumRange_change`, `sumRange_remove`: one place that has another term, and
  an item removed from a list, which takes its term away (SPEC.md §7.46);
- `prefix_step_every`: a `P x t` with those steps for every `x` exists
  (a count read for every position of an outer reading, SPEC.md §7.46.6);
- `same_items`, `same_items_placed`, `same_items_sum`: a list with the items of
  another in some order (SPEC.md §7.46.17);
- `steps_stay`: a count is 0 up to a number unless some term up to it is
  1 (for the integers).

TRUSTED (SPEC.md §7.19.4, unchanged): that the prover's text says these
facts, and the solver.
-/

namespace Entia.Sums
open Lean.Grind

variable {α : Type} [CommRing α]

/-- The sum of `f i` for the `n` numbers `i` from `lo` on. -/
def sumN (f : Int → α) (lo : Int) : Nat → α
  | 0 => 0
  | n + 1 => sumN f lo n + f (lo + n)

/-- The sum of `f i` for `i` from `lo` to `hi`; 0 when `hi < lo`. -/
def sumRange (f : Int → α) (lo hi : Int) : α := sumN f lo (hi - lo + 1).toNat

theorem sumN_front (f : Int → α) (lo : Int) (n : Nat) :
    sumN f lo (n + 1) = f lo + sumN f (lo + 1) n := by
  induction n with
  | zero => simp [sumN]; grind
  | succ n ih =>
    rw [sumN, ih, sumN]
    have : lo + 1 + (n : Int) = lo + ((n + 1 : Nat) : Int) := by omega
    rw [this]; grind

theorem sumN_add (f g : Int → α) (lo : Int) (n : Nat) :
    sumN (fun i => f i + g i) lo n = sumN f lo n + sumN g lo n := by
  induction n with
  | zero => simp [sumN]; grind
  | succ n ih => simp only [sumN, ih]; grind

theorem sumN_mul (c : α) (f : Int → α) (lo : Int) (n : Nat) :
    sumN (fun i => c * f i) lo n = c * sumN f lo n := by
  induction n with
  | zero => simp [sumN]; grind
  | succ n ih => simp only [sumN, ih]; grind

theorem sumN_neg (f : Int → α) (lo : Int) (n : Nat) :
    sumN (fun i => - f i) lo n = - sumN f lo n := by
  induction n with
  | zero => simp [sumN]; grind
  | succ n ih => simp only [sumN, ih]; grind

theorem sumN_congr (f g : Int → α) (lo : Int) (n : Nat)
    (h : ∀ i, lo ≤ i → i < lo + n → f i = g i) : sumN f lo n = sumN g lo n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumN]
    rw [ih (fun i h1 h2 => h i h1 (by omega)), h (lo + n) (by omega) (by omega)]

theorem sumN_const (c : α) (lo : Int) (n : Nat) :
    sumN (fun _ => c) lo n = sumN (fun _ => 1) lo n * c := by
  induction n with
  | zero => simp [sumN]; grind
  | succ n ih => simp only [sumN, ih]; grind

theorem sumN_one (lo : Int) (n : Nat) : sumN (fun _ => (1 : Int)) lo n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN, ih]; omega

/-- The sum over `n` numbers from `lo`, by any `P` whose steps are `f`. -/
theorem sumN_steps (f : Int → α) (P : Int → α) (hP : ∀ t, P t - P (t - 1) = f t)
    (lo : Int) (n : Nat) : sumN f lo n = P (lo + n - 1) - P (lo - 1) := by
  induction n with
  | zero => simp [sumN]; grind
  | succ n ih =>
    simp only [sumN, ih]
    have h := hP (lo + n)
    have e : lo + ((n + 1 : Nat) : Int) - 1 = lo + n := by omega
    have e2 : lo + (n : Int) - 1 = lo + n - 1 := rfl
    rw [e]; grind

/-- The sum from `lo` to `hi`, by any `P` whose steps are `f` (SPEC.md
§7.46.2): what the prover writes. -/
theorem sumRange_steps (f : Int → α) (P : Int → α) (hP : ∀ t, P t - P (t - 1) = f t)
    (lo hi : Int) : sumRange f lo hi = if lo ≤ hi then P hi - P (lo - 1) else 0 := by
  unfold sumRange
  split
  · rw [sumN_steps f P hP]
    have e : lo + ((hi - lo + 1).toNat : Int) - 1 = hi := by omega
    rw [e]
  · have e : (hi - lo + 1).toNat = 0 := by omega
    rw [e]; rfl

/-- A function whose steps are `f`: the sum from 1 to `t`, and below 1
the sum taken away. -/
def prefixSum (f : Int → α) (t : Int) : α :=
  if 0 ≤ t then sumN f 1 t.toNat else - sumN f (t + 1) (-t).toNat

/-- Such a `P` exists for every `f`. -/
theorem prefix_step (f : Int → α) (t : Int) : prefixSum f t - prefixSum f (t - 1) = f t := by
  unfold prefixSum
  by_cases h : 1 ≤ t
  · rw [if_pos (by omega), if_pos (by omega)]
    obtain ⟨n, hn⟩ : ∃ n : Nat, t = (n : Int) + 1 := ⟨(t - 1).toNat, by omega⟩
    subst hn
    have e1 : ((n : Int) + 1).toNat = n + 1 := by omega
    have e2 : ((n : Int) + 1 - 1).toNat = n := by omega
    rw [e1, e2, sumN]
    have e3 : (1 : Int) + n = n + 1 := by omega
    rw [e3]; grind
  · by_cases h0 : t = 0
    · subst h0
      rw [if_pos (by omega), if_neg (by omega)]
      simp [sumN]
      grind
    · rw [if_neg (by omega), if_neg (by omega)]
      obtain ⟨n, hn⟩ : ∃ n : Nat, t = -((n : Int) + 1) := ⟨(-t - 1).toNat, by omega⟩
      subst hn
      have e1 : (-(-((n : Int) + 1))).toNat = n + 1 := by omega
      have e2 : (-(-((n : Int) + 1) - 1)).toNat = n + 2 := by omega
      rw [e1, e2]
      have e3 : -((n : Int) + 1) - 1 + 1 = -((n : Int) + 1) := by omega
      rw [e3, sumN_front f (-((n : Int) + 1)) (n + 1)]
      have e4 : -((n : Int) + 1) + 1 = -((n : Int) + 1) + 1 := rfl
      grind

theorem sumRange_add (f g : Int → α) (lo hi : Int) :
    sumRange (fun i => f i + g i) lo hi = sumRange f lo hi + sumRange g lo hi :=
  sumN_add f g lo _

theorem sumRange_mul (c : α) (f : Int → α) (lo hi : Int) :
    sumRange (fun i => c * f i) lo hi = c * sumRange f lo hi :=
  sumN_mul c f lo _

theorem sumRange_neg (f : Int → α) (lo hi : Int) :
    sumRange (fun i => - f i) lo hi = - sumRange f lo hi :=
  sumN_neg f lo _

/-- A sum of one number is that many times it (`sumRange_count`). -/
theorem sumRange_const (c : α) (lo hi : Int) :
    sumRange (fun _ => c) lo hi = sumRange (fun _ => 1) lo hi * c :=
  sumN_const c lo _

theorem sumRange_count (lo hi : Int) :
    sumRange (fun _ => (1 : Int)) lo hi = if lo ≤ hi then hi - lo + 1 else 0 := by
  unfold sumRange; rw [sumN_one]; split <;> omega

theorem sumN_point (g : Int → α) (k lo : Int) (n : Nat) :
    sumN (fun i => if i = k then g i else 0) lo n
      = if lo ≤ k ∧ k < lo + n then g k else 0 := by
  induction n with
  | zero => simp [sumN]; intro h1 h2; omega
  | succ n ih =>
    simp only [sumN, ih]
    by_cases hk : k = lo + n
    · subst hk
      rw [if_neg (by omega), if_pos rfl, if_pos (by omega)]; grind
    · rw [if_neg (Ne.symm hk)]
      by_cases hin : lo ≤ k ∧ k < lo + n
      · rw [if_pos hin, if_pos (by omega)]; grind
      · rw [if_neg hin, if_neg (by omega)]; grind

/-- `[i = k]` keeps the one number `k`. -/
theorem sumRange_point (g : Int → α) (k lo hi : Int) :
    sumRange (fun i => if i = k then g i else 0) lo hi
      = if lo ≤ k ∧ k ≤ hi then g k else 0 := by
  unfold sumRange
  rw [sumN_point]
  by_cases h : lo ≤ k ∧ k ≤ hi
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

/-- `[i <= k]` narrows the range to end at `k`. -/
theorem sumRange_atMost (f : Int → α) (k lo hi : Int) :
    sumRange (fun i => if i ≤ k then f i else 0) lo hi
      = sumRange f lo (if hi ≤ k then hi else k) := by
  unfold sumRange
  split
  · exact sumN_congr _ _ lo _ (fun i _ h2 => by rw [if_pos (by omega)])
  · rename_i hk
    -- The numbers above `k` add nothing.
    have split : ∀ m : Nat,
        sumN (fun i => if i ≤ k then f i else 0) lo ((k - lo + 1).toNat + m)
          = sumN f lo (k - lo + 1).toNat := by
      intro m
      induction m with
      | zero =>
        exact sumN_congr _ _ lo _ (fun i h1 h2 => by rw [if_pos (by omega)])
      | succ m ih =>
        rw [Nat.add_succ, sumN, ih, if_neg (by omega)]; grind
    have e : (hi - lo + 1).toNat = (k - lo + 1).toNat + ((hi - lo + 1).toNat - (k - lo + 1).toNat) := by
      omega
    rw [e]; exact split _

/-- `[k <= i]` narrows the range to start at `k`. -/
theorem sumRange_atLeast (f : Int → α) (k lo hi : Int) :
    sumRange (fun i => if k ≤ i then f i else 0) lo hi
      = sumRange f (if lo ≥ k then lo else k) hi := by
  unfold sumRange
  split
  · exact sumN_congr _ _ lo _ (fun i h1 _ => by rw [if_pos (by omega)])
  · rename_i hk
    -- The numbers below `k` add nothing; the rest is the sum from `k`.
    have zero : ∀ m : Nat, m ≤ (k - lo).toNat →
        sumN (fun i => if k ≤ i then f i else 0) lo m = 0 := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih => rw [sumN, ih (by omega), if_neg (by omega)]; grind
    have shift : ∀ (g : Int → α) (a : Int) (m n : Nat),
        sumN g a (m + n) = sumN g a m + sumN g (a + m) n := by
      intro g a m n
      induction n with
      | zero => simp [sumN]; grind
      | succ n ih =>
        rw [Nat.add_succ, sumN, ih, sumN]
        have : a + ((m + n : Nat) : Int) = a + (m : Int) + n := by omega
        rw [this]; grind
    by_cases hr : (hi - lo + 1).toNat ≤ (k - lo).toNat
    · rw [zero _ hr]
      have : (hi - k + 1).toNat = 0 := by omega
      rw [this]; rfl
    · have e : (hi - lo + 1).toNat = (k - lo).toNat + (hi - k + 1).toNat := by omega
      rw [e, shift, zero _ (Nat.le_refl _)]
      have e2 : lo + ((k - lo).toNat : Int) = k := by omega
      rw [e2]
      have := sumN_congr (fun i => if k ≤ i then f i else 0) f k (hi - k + 1).toNat
        (fun i h1 _ => by simp only; rw [if_pos h1])
      rw [this]; grind

/-- A sum that reads only `i + k` is the sum over the range moved by `k`. -/
theorem sumRange_move (f : Int → α) (k lo hi : Int) :
    sumRange (fun i => f (i + k)) lo hi = sumRange f (lo + k) (hi + k) := by
  unfold sumRange
  have e : hi + k - (lo + k) + 1 = hi - lo + 1 := by omega
  rw [e]
  generalize (hi - lo + 1).toNat = n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumN, ih]
    have : lo + (n : Int) + k = lo + k + n := by omega
    rw [this]

/-- What is so of the place `i + k` for every `i` of a range is so of every place of the
range moved by `k` (SPEC.md §7.46.19). -/
theorem every_move (p : Int → Prop) (k lo hi : Int) :
    (∀ i, lo ≤ i → i ≤ hi → p (i + k)) ↔ (∀ j, lo + k ≤ j → j ≤ hi + k → p j) := by
  constructor
  · intro h j a b
    have := h (j - k) (by omega) (by omega)
    rwa [show j - k + k = j by omega] at this
  · intro h i a b
    exact h (i + k) (by omega) (by omega)

/-- What is so of the place `k - i` for every `i` of a range is so of every place of the
range turned round (SPEC.md §7.46.19). -/
theorem every_back (p : Int → Prop) (k lo hi : Int) :
    (∀ i, lo ≤ i → i ≤ hi → p (k - i)) ↔ (∀ j, k - hi ≤ j → j ≤ k - lo → p j) := by
  constructor
  · intro h j a b
    have := h (k - j) (by omega) (by omega)
    rwa [show k - (k - j) = j by omega] at this
  · intro h i a b
    exact h (k - i) (by omega) (by omega)

/-- A sum that reads only `k - i` is the sum over the range turned round. -/
theorem sumRange_back (f : Int → α) (k lo hi : Int) :
    sumRange (fun i => f (k - i)) lo hi = sumRange f (k - hi) (k - lo) := by
  unfold sumRange
  have e : k - lo - (k - hi) + 1 = hi - lo + 1 := by omega
  rw [e]
  by_cases h : lo ≤ hi
  · have eh : k - hi = k - lo + 1 - ((hi - lo + 1).toNat : Int) := by omega
    rw [eh]
    generalize (hi - lo + 1).toNat = n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sumN_front f, sumN, ih]
      have a : k - lo + 1 - ((n + 1 : Nat) : Int) = k - (lo + n) := by omega
      have b : k - (lo + (n : Int)) + 1 = k - lo + 1 - n := by omega
      rw [a, b]; grind
  · have : (hi - lo + 1).toNat = 0 := by omega
    rw [this]; rfl

/-- A sum over the `k` items a list had and the `m` a loop appended is the
sum over each part, both from 0: `f` for those it had, `g` for theirs. -/
theorem sumRange_split (f g : Int → α) (k m : Int) (hk : 0 ≤ k) (hm : 0 ≤ m) :
    sumRange (fun i => if i < k then f i else g (i - k)) 0 (k + m - 1)
      = sumRange f 0 (k - 1) + sumRange g 0 (m - 1) := by
  have e (i : Int) : (if i < k then f i else g (i - k))
      = (if i ≤ k - 1 then f i else 0) + (if k ≤ i then g (i - k) else 0) := by
    by_cases h : i < k
    · rw [if_pos h, if_pos (by omega), if_neg (by omega)]; grind
    · rw [if_neg h, if_neg (by omega), if_pos (by omega)]; grind
  simp only [e]
  rw [sumRange_add, sumRange_atMost, sumRange_atLeast]
  have a : (if k + m - 1 ≤ k - 1 then k + m - 1 else k - 1) = k - 1 := by split <;> omega
  have b : (if (0 : Int) ≥ k then 0 else k) = k := by split <;> omega
  rw [a, b]
  have c := sumRange_move (fun i => g (i - k)) k 0 (m - 1)
  have d : (fun i : Int => g (i + k - k)) = g := by
    funext i; have : i + k - k = i := by omega
    rw [this]
  have e1 : 0 + k = k := by omega
  have e2 : m - 1 + k = k + m - 1 := by omega
  simp only [d, e1, e2] at c
  rw [c]

/-- Two sums, one in the other, either way round. -/
theorem sumRange_swap (f : Int → Int → α) (a b c d : Int) :
    sumRange (fun i => sumRange (fun j => f i j) c d) a b
      = sumRange (fun j => sumRange (fun i => f i j) a b) c d := by
  unfold sumRange
  generalize (b - a + 1).toNat = n
  generalize (d - c + 1).toNat = m
  induction n with
  | zero =>
    simp only [sumN]
    have := sumN_const (0 : α) c m
    rw [this]; grind
  | succ n ih => simp only [sumN, ih, sumN_add]

theorem sumRange_congr (f g : Int → α) (lo hi : Int)
    (h : ∀ i, lo ≤ i → i ≤ hi → f i = g i) : sumRange f lo hi = sumRange g lo hi :=
  sumN_congr f g lo _ (fun i a b => h i a (by omega))

theorem sumN_count_nonneg (p : Int → Prop) [DecidablePred p] (lo : Int) (n : Nat) :
    0 ≤ sumN (fun i => if p i then (1 : Int) else 0) lo n := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN]; split <;> omega

/-- Of the rounds that keep `p`, those before which none does add `c`: that is
once, where there is one (`countBy` counts a key for the first item with it;
SPEC.md §7.46.20). -/
theorem sumRange_first (p : Int → Prop) [DecidablePred p] (c : α) (lo hi : Int) :
    sumRange (fun i => if sumRange (fun j => if p j then (1 : Int) else 0) lo (i - 1) = 0
        then (if p i then c else 0) else 0) lo hi
      = if 1 ≤ sumRange (fun i => if p i then (1 : Int) else 0) lo hi then c else 0 := by
  unfold sumRange
  generalize (hi - lo + 1).toNat = n
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    have e : (lo + (n : Int) - 1 - lo + 1).toNat = n := by omega
    have pos := sumN_count_nonneg p lo n
    simp only [sumN, ih, e]
    by_cases z : sumN (fun i => if p i then (1 : Int) else 0) lo n = 0
    · by_cases h : p (lo + n) <;> simp [z, h] <;> grind
    · have one : 1 ≤ sumN (fun i => if p i then (1 : Int) else 0) lo n := by omega
      have more : 1 ≤ sumN (fun i => if p i then (1 : Int) else 0) lo n
          + (if p (lo + n) then 1 else 0) := by split <;> omega
      rw [if_pos one, if_neg z, if_pos more]; grind

/-- A sum over the `n` items that rounds `lo` to `hi` appended, of `g` of the
round that gave each, is the sum over those rounds of `g` where one appended:
for every `rank` and `place` of which the prover states what `picked_ranks`
does (SPEC.md §7.46.12). -/
theorem sumRange_made (c : Int → Prop) [DecidablePred c] (g : Int → α) (lo hi n : Int)
    (rank place : Int → Int)
    (there : ∀ j, 0 ≤ j → j ≤ n - 1 →
      lo ≤ rank j ∧ rank j ≤ hi ∧ c (rank j) ∧ place (rank j) = j)
    (back : ∀ p, lo ≤ p → p ≤ hi → c p →
      0 ≤ place p ∧ place p ≤ n - 1 ∧ rank (place p) = p) :
    sumRange (fun j => g (rank j)) 0 (n - 1)
      = sumRange (fun p => if c p then g p else 0) lo hi := by
  -- Each item's term is the one of its round; then the other way round.
  have one : sumRange (fun j => g (rank j)) 0 (n - 1)
      = sumRange (fun j => sumRange (fun p => if p = rank j then g p else 0) lo hi) 0 (n - 1) := by
    apply sumRange_congr
    intro j a b
    have := there j a b
    rw [sumRange_point, if_pos (by omega)]
  rw [one, sumRange_swap]
  apply sumRange_congr
  intro p a b
  by_cases h : c p
  · have hp := back p a b h
    rw [if_pos h]
    have two : sumRange (fun j => if p = rank j then g p else 0) 0 (n - 1)
        = sumRange (fun j => if j = place p then g p else 0) 0 (n - 1) := by
      apply sumRange_congr
      intro j a b
      have hj := there j a b
      by_cases e : p = rank j
      · rw [if_pos e, if_pos (by rw [e]; exact hj.2.2.2.symm)]
      · rw [if_neg e, if_neg (fun e' => e (by rw [e']; exact hp.2.2.symm))]
    rw [two, sumRange_point (fun _ => g p), if_pos (by omega)]
  · rw [if_neg h]
    have none : sumRange (fun j => if p = rank j then g p else 0) 0 (n - 1)
        = sumRange (fun _ => (0 : α)) 0 (n - 1) := by
      apply sumRange_congr
      intro j a b
      rw [if_neg (fun e => h (by rw [e]; exact (there j a b).2.2.1))]
    rw [none, sumRange_const]; grind

/-! ## The normal form: `if` and indicators -/

/-- `[c]`: 1 where `c` holds, 0 elsewhere. -/
def ind (c : Prop) [Decidable c] : α := if c then 1 else 0

theorem ite_split (c : Prop) [Decidable c] (a b : α) :
    (if c then a else b) = b + ind c * (a - b) := by
  unfold ind; split <;> grind

theorem ind_not (c : Prop) [Decidable c] : (ind (¬c) : α) = 1 - ind c := by
  unfold ind; by_cases h : c <;> simp [h] <;> grind

theorem ind_and (a b : Prop) [Decidable a] [Decidable b] :
    (ind (a ∧ b) : α) = ind a * ind b := by
  unfold ind; by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb] <;> grind

theorem ind_sq (c : Prop) [Decidable c] : (ind c : α) * ind c = ind c := by
  unfold ind; split <;> grind

/-- A sum of 0s and 1s is between 0 and the number of numbers. -/
theorem sumRange_indicator (f : Int → Int) (h : ∀ i, f i = 0 ∨ f i = 1) (lo hi : Int) :
    0 ≤ sumRange f lo hi ∧ sumRange f lo hi ≤ (if lo ≤ hi then hi - lo + 1 else 0) := by
  unfold sumRange
  have : ∀ n : Nat, 0 ≤ sumN f lo n ∧ sumN f lo n ≤ n := by
    intro n
    induction n with
    | zero => simp [sumN]
    | succ n ih => simp only [sumN]; have := h (lo + n); omega
  have := this (hi - lo + 1).toNat
  split <;> omega

/-- What 0 has, and an addition keeps, a sum has when every term has it.
Only the terms of the range matter: the prover knows nothing of an item at
another position. -/
theorem sumRange_keeps (good : α → Prop) (zero : good 0)
    (add : ∀ a b, good a → good b → good (a + b)) (f : Int → α) (lo hi : Int)
    (h : ∀ i, lo ≤ i → i ≤ hi → good (f i)) : good (sumRange f lo hi) := by
  unfold sumRange
  have : ∀ n : Nat, (n : Int) ≤ max 0 (hi - lo + 1) → good (sumN f lo n) := by
    intro n
    induction n with
    | zero => intro _; exact zero
    | succ n ih =>
      intro hn
      exact add _ _ (ih (by omega)) (h (lo + n) (by omega) (by omega))
  exact this _ (by omega)

theorem nonneg_add [LE α] [Std.IsPreorder α] [OrderedAdd α] (a b : α)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have := OrderedAdd.add_le_add ha hb
  rwa [Semiring.add_zero] at this

theorem nonpos_add [LE α] [Std.IsPreorder α] [OrderedAdd α] (a b : α)
    (ha : a ≤ 0) (hb : b ≤ 0) : a + b ≤ 0 := by
  have := OrderedAdd.add_le_add ha hb
  rwa [Semiring.add_zero] at this

/-- A sum of numbers from 0 on is from 0 on, in every ordered ring (the
integers, and the numbers the proofs read decimals as). -/
theorem sumRange_nonneg [LE α] [Std.IsPreorder α] [OrderedAdd α]
    (f : Int → α) (lo hi : Int)
    (h : ∀ i, lo ≤ i → i ≤ hi → 0 ≤ f i) : 0 ≤ sumRange f lo hi :=
  sumRange_keeps (fun x : α => (0 : α) ≤ x) (Std.le_refl (0 : α)) nonneg_add f lo hi h

/-- And a sum of numbers up to 0 is up to 0. -/
theorem sumRange_nonpos [LE α] [Std.IsPreorder α] [OrderedAdd α]
    (f : Int → α) (lo hi : Int)
    (h : ∀ i, lo ≤ i → i ≤ hi → f i ≤ 0) : sumRange f lo hi ≤ 0 :=
  sumRange_keeps (fun x : α => x ≤ (0 : α)) (Std.le_refl (0 : α)) nonpos_add f lo hi h

/-- A sum is at most another over the same numbers where each term is. -/
theorem sumRange_le [LE α] [Std.IsPreorder α] [OrderedAdd α]
    (f g : Int → α) (lo hi : Int)
    (h : ∀ i, lo ≤ i → i ≤ hi → f i ≤ g i) : sumRange f lo hi ≤ sumRange g lo hi := by
  unfold sumRange
  have : ∀ n : Nat, (n : Int) ≤ max 0 (hi - lo + 1) → sumN f lo n ≤ sumN g lo n := by
    intro n
    induction n with
    | zero => intro _; exact Std.le_refl _
    | succ n ih =>
      intro hn
      exact OrderedAdd.add_le_add (ih (by omega)) (h (lo + n) (by omega) (by omega))
  exact this _ (by omega)

/-- And then by no less than any one of its terms is: so where the two sums are
the same, each of their terms is. As many items that pass as there are items is
that all of them pass, and no item that passes that none does (SPEC.md §7.46.23). -/
theorem sumRange_le_by [LE α] [Std.IsPreorder α] [OrderedAdd α]
    (f g : Int → α) (lo hi k : Int)
    (h : ∀ i, lo ≤ i → i ≤ hi → f i ≤ g i) (hlo : lo ≤ k) (hhi : k ≤ hi) :
    sumRange f lo hi + (g k - f k) ≤ sumRange g lo hi := by
  have one := sumRange_le (fun i => f i + if i = k then g i - f i else 0) g lo hi (by
    intro i h1 h2
    show f i + (if i = k then g i - f i else 0) ≤ g i
    split
    · have : f i + (g i - f i) = g i := by grind
      rw [this]; exact Std.le_refl _
    · rw [Semiring.add_zero]; exact h i h1 h2)
  rwa [sumRange_add, sumRange_point (fun i => g i - f i), if_pos ⟨hlo, hhi⟩] at one

/-- As many as the rounds count: every round does. -/
theorem every_counts (p : Int → Prop) [DecidablePred p] (lo hi : Int)
    (h : sumRange (fun i => if p i then (1 : Int) else 0) lo hi = max 0 (hi - lo + 1))
    (k : Int) (hlo : lo ≤ k) (hhi : k ≤ hi) : p k := by
  have one := sumRange_le_by (fun i => if p i then (1 : Int) else 0) (fun _ => 1) lo hi k
    (fun i _ _ => by show (if p i then (1 : Int) else 0) ≤ 1; split <;> omega) hlo hhi
  rw [h, sumRange_count] at one
  by_cases hp : p k
  · exact hp
  · simp only [hp, if_false] at one
    split at one <;> omega

/-- A sum over some of the numbers of another is at most it, where each of its
terms is, and what only the other adds is not below 0 (SPEC.md §7.46.19). -/
theorem sumRange_more [LE α] [Std.IsPreorder α] [OrderedAdd α]
    (f g : Int → α) (lo hi first last : Int) (hf : first ≤ lo) (hl : hi ≤ last)
    (h : ∀ i, first ≤ i → i ≤ last → (if lo ≤ i ∧ i ≤ hi then f i else 0) ≤ g i) :
    sumRange f lo hi ≤ sumRange g first last := by
  have e : sumRange f lo hi
      = sumRange (fun i => if lo ≤ i ∧ i ≤ hi then f i else 0) first last := by
    have split (i : Int) : (if lo ≤ i ∧ i ≤ hi then f i else 0)
        = (if lo ≤ i then (if i ≤ hi then f i else 0) else 0) := by
      by_cases a : lo ≤ i <;> by_cases b : i ≤ hi <;> simp [a, b]
    simp only [split]
    rw [sumRange_atLeast (fun i => if i ≤ hi then f i else 0), sumRange_atMost]
    have a : (if first ≥ lo then first else lo) = lo := by split <;> omega
    have b : (if last ≤ hi then last else hi) = hi := by split <;> omega
    rw [a, b]
  rw [e]
  exact sumRange_le _ g first last h

/-- A sum of numbers from 0 on is at least each of them: a count is at least
1 where one of its rounds counts. -/
theorem sumRange_one [LE α] [Std.IsPreorder α] [OrderedAdd α]
    (f : Int → α) (lo hi k : Int) (h : ∀ i, lo ≤ i → i ≤ hi → 0 ≤ f i)
    (hlo : lo ≤ k) (hhi : k ≤ hi) : f k ≤ sumRange f lo hi := by
  have := sumRange_le (fun i => if i = k then f i else 0) f lo hi (by
    intro i h1 h2
    show (if i = k then f i else 0) ≤ f i
    split
    · exact Std.le_refl _
    · exact h i h1 h2)
  rwa [sumRange_point, if_pos ⟨hlo, hhi⟩] at this

/-- The rounds that appended an item are as many as the items (SPEC.md
§7.46.12). -/
theorem made_count (c : Int → Prop) [DecidablePred c] (lo hi n : Int) (hn : 0 ≤ n)
    (rank place : Int → Int)
    (there : ∀ j, 0 ≤ j → j ≤ n - 1 →
      lo ≤ rank j ∧ rank j ≤ hi ∧ c (rank j) ∧ place (rank j) = j)
    (back : ∀ p, lo ≤ p → p ≤ hi → c p →
      0 ≤ place p ∧ place p ≤ n - 1 ∧ rank (place p) = p) :
    n = sumRange (fun p => if c p then (1 : Int) else 0) lo hi := by
  have := sumRange_made c (fun _ => (1 : Int)) lo hi n rank place there back
  rw [sumRange_count] at this
  rw [← this]; split <;> omega

example (f : Int → Int) (h : ∀ i, 0 ≤ f i) : 0 ≤ sumRange f 1 9 :=
  sumRange_nonneg f 1 9 (fun i _ _ => h i)
example (f : Int → Rat) (h : ∀ i, 0 ≤ f i) : 0 ≤ sumRange f 1 9 :=
  sumRange_nonneg f 1 9 (fun i _ _ => h i)

/-! ## Sums read for every position of an outer reading (SPEC.md §7.46.6)

A count inside another reading "for every position" depends on that
position `x` too: the prover declares one function `P x t` for it and
states its steps for every `x`. Such a `P` exists for every `f`, one
`prefixSum` for each `x` (`prefix_step_every`). -/

theorem prefix_step_every {β : Type} (f : β → Int → α) (x : β) (t : Int) :
    (fun x t => prefixSum (f x) t) x t - (fun x t => prefixSum (f x) t) x (t - 1) = f x t :=
  prefix_step (f x) t

/-- One number whose term is another one: the sum of the others' terms, and
what that number has instead (a place of a list changed after the rest). -/
theorem sumRange_change (f g : Int → α) (k lo hi : Int) :
    sumRange (fun p => if p = k then g p else f p) lo hi =
      sumRange f lo hi + if lo ≤ k ∧ k ≤ hi then g k - f k else 0 := by
  have h : (fun p => if p = k then g p else f p) =
      fun p => f p + if p = k then g p - f p else 0 := by
    funext p
    split <;> grind
  rw [h, sumRange_add]
  congr 1
  exact sumRange_point (fun p => g p - f p) k lo hi

/-- An item removed from a list: the terms before place `k` stay, those after
it move down by one. The sum is the one of the list before, which has one
place more, less the term of `k`; a `k` outside the range removes its first
or its last term. The list before had an item. -/
theorem sumRange_remove (f : Int → α) (k lo hi : Int) (h : lo ≤ hi + 1) :
    sumRange (fun p => if p < k then f p else f (p + 1)) lo hi =
      sumRange f lo (hi + 1) -
        if k < lo then f lo else if hi + 1 < k then f (hi + 1) else f k := by
  have key : ∀ n : Nat, sumN (fun p => if p < k then f p else f (p + 1)) lo n =
      sumN f lo (n + 1) -
        if k < lo then f lo else if lo + n < k then f (lo + n) else f k := by
    intro n
    induction n with
    | zero =>
      simp only [sumN]
      have h0 : lo + ((0 : Nat) : Int) = lo := by omega
      rw [h0]
      split
      · grind
      · split
        · grind
        · have : k = lo := by omega
          subst this; grind
    | succ n ih =>
      rw [sumN, ih, sumN.eq_def f lo (n + 1 + 1)]
      have e : lo + ((n + 1 : Nat) : Int) = lo + n + 1 := by omega
      simp only [e]
      have : k < lo ∨ (lo ≤ k ∧ k ≤ lo + n) ∨ k = lo + n + 1 ∨ lo + n + 1 < k := by omega
      rcases this with h | h | h | h
      · rw [if_pos h, if_neg (by omega), if_pos h]; grind
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega)]
        grind
      · subst h
        rw [if_neg (show ¬lo + (n : Int) + 1 < lo by omega),
          if_pos (show lo + (n : Int) < lo + n + 1 by omega),
          if_neg (show ¬lo + (n : Int) + 1 < lo by omega),
          if_neg (show ¬lo + (n : Int) + 1 < lo + n + 1 by omega)]
        grind
      · rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega),
          if_pos h]
        grind
  unfold sumRange
  have e : (hi + 1 - lo + 1).toNat = (hi - lo + 1).toNat + 1 := by omega
  have t : lo + ((hi - lo + 1).toNat : Int) = hi + 1 := by omega
  rw [e, key, t]

/-- The last number of a range on its own: how the prover reads the item an
`append` put at the end of a list. -/
theorem sumRange_last (f : Int → α) (lo hi : Int) :
    sumRange f lo hi = sumRange f lo (hi - 1) + (if lo ≤ hi then f hi else 0) := by
  unfold sumRange
  split
  · have e : (hi - lo + 1).toNat = (hi - 1 - lo + 1).toNat + 1 := by omega
    rw [e, sumN]
    have : lo + ((hi - 1 - lo + 1).toNat : Int) = hi := by omega
    rw [this]
  · have e1 : (hi - lo + 1).toNat = 0 := by omega
    have e2 : (hi - 1 - lo + 1).toNat = 0 := by omega
    rw [e1, e2]; simp only [sumN]; grind

/-- A sum of 0s and 1s whose steps are `P`'s: from `lo - 1` on, `P` stays
where it was until a number whose term is 1. So a count is 0 when no
item counts. -/
theorem steps_stay (f : Int → Int) (P : Int → Int) (hP : ∀ t, P t - P (t - 1) = f t)
    (h : ∀ i, f i = 0 ∨ f i = 1) (lo u : Int) (hu : lo - 1 ≤ u) :
    P u = P (lo - 1) ∨ ∃ w, lo ≤ w ∧ w ≤ u ∧ f w = 1 := by
  have key : ∀ n : Nat, P (lo - 1 + n) = P (lo - 1) ∨ ∃ w, lo ≤ w ∧ w ≤ lo - 1 + n ∧ f w = 1 := by
    intro n
    induction n with
    | zero => left; simp
    | succ n ih =>
      have hs := hP (lo - 1 + ((n + 1 : Nat) : Int))
      have e : lo - 1 + ((n + 1 : Nat) : Int) - 1 = lo - 1 + n := by omega
      rw [e] at hs
      rcases h (lo - 1 + ((n + 1 : Nat) : Int)) with h0 | h1
      · rcases ih with q | ⟨w, a, b, c⟩
        · left; omega
        · right; exact ⟨w, a, by omega, c⟩
      · right; exact ⟨lo - 1 + ((n + 1 : Nat) : Int), by omega, Int.le_refl _, h1⟩
  have := key (u - (lo - 1)).toNat
  have e : lo - 1 + ((u - (lo - 1)).toNat : Int) = u := by omega
  rw [e] at this
  exact this

/-- A function whose steps are 0s and 1s does not go down. -/
theorem steps_up (f : Int → Int) (P : Int → Int) (hP : ∀ t, P t - P (t - 1) = f t)
    (h : ∀ i, f i = 0 ∨ f i = 1) (v u : Int) (hu : v ≤ u) : P v ≤ P u := by
  have key : ∀ n : Nat, P v ≤ P (v + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := hP (v + ((n + 1 : Nat) : Int))
      have e : v + ((n + 1 : Nat) : Int) - 1 = v + n := by omega
      rw [e] at hs
      rcases h (v + ((n + 1 : Nat) : Int)) with h0 | h1 <;> omega
  have := key (u - v).toNat
  have e : v + ((u - v).toNat : Int) = u := by omega
  rw [e] at this
  exact this

/-- A sum of 0s and 1s is at least 1 when some number of its range has
term 1: so an item is counted at least once by a count of the items equal
to it (SPEC.md §7.46.6). -/
theorem steps_point (f : Int → Int) (P : Int → Int) (hP : ∀ t, P t - P (t - 1) = f t)
    (h : ∀ i, f i = 0 ∨ f i = 1) (lo hi w : Int) (hlo : lo ≤ w) (hhi : w ≤ hi)
    (hw : f w = 1) : 1 ≤ P hi - P (lo - 1) := by
  have a := steps_up f P hP h w hi hhi
  have b := steps_up f P hP h (lo - 1) (w - 1) (by omega)
  have c := hP w
  omega

/-! ## The items a loop appends (SPEC.md §7.46.7)

A loop whose rounds append one item where `c` holds leaves the items of
the rounds where it holds, in order. The prover names two functions: `rank
j`, the round of the `j`th appended item, and `place p`, the place of the
item round `p` appended; it states only that they are one to one between
the rounds that append and the places 0 to their count less one (places
from 0, as positions are). Such functions exist for every `c`
(`picked_ranks`): `place` counts the rounds that append before `p`, and
`rank j` is the round before which that count is `j`. -/

/-- Every count between 1 and the count up to `lo - 1 + k` is reached at
a round that appends. -/
theorem steps_reach (f : Int → Int) (P : Int → Int) (hP : ∀ t, P t - P (t - 1) = f t)
    (h : ∀ i, f i = 0 ∨ f i = 1) (lo : Int) :
    ∀ k : Nat, ∀ j, 1 ≤ j → j ≤ P (lo - 1 + k) - P (lo - 1) →
      ∃ p, lo ≤ p ∧ p ≤ lo - 1 + k ∧ f p = 1 ∧ P p - P (lo - 1) = j := by
  intro k
  induction k with
  | zero => intro j h1 h2; simp at h2; omega
  | succ k ih =>
    intro j h1 h2
    have hs := hP (lo - 1 + ((k + 1 : Nat) : Int))
    have e : lo - 1 + ((k + 1 : Nat) : Int) - 1 = lo - 1 + k := by omega
    rw [e] at hs
    by_cases hj : j ≤ P (lo - 1 + k) - P (lo - 1)
    · obtain ⟨p, a, b, c, d⟩ := ih j h1 hj
      exact ⟨p, a, by omega, c, d⟩
    · rcases h (lo - 1 + ((k + 1 : Nat) : Int)) with h0 | h1'
      · omega
      · exact ⟨lo - 1 + ((k + 1 : Nat) : Int), by omega, Int.le_refl _, h1', by omega⟩

/-- The rounds that append and the places 0 to their count less one are
one to one: what the prover states of `rank` and `place` (SPEC.md
§7.46.7). -/
theorem picked_ranks (f : Int → Int) (P : Int → Int) (hP : ∀ t, P t - P (t - 1) = f t)
    (h : ∀ i, f i = 0 ∨ f i = 1) (lo hi : Int) :
    ∃ rank place : Int → Int,
      (∀ j, 0 ≤ j → j < P hi - P (lo - 1) →
        lo ≤ rank j ∧ rank j ≤ hi ∧ f (rank j) = 1 ∧ place (rank j) = j) ∧
      (∀ p, lo ≤ p → p ≤ hi → f p = 1 →
        0 ≤ place p ∧ place p < P hi - P (lo - 1) ∧ rank (place p) = p) := by
  classical
  let place : Int → Int := fun p => P p - P (lo - 1) - 1
  let rank : Int → Int := fun j =>
    if hj : ∃ p, lo ≤ p ∧ p ≤ hi ∧ f p = 1 ∧ place p = j then Classical.choose hj else 0
  -- Two rounds that append have other places.
  have inj : ∀ p q, lo ≤ p → p ≤ hi → f p = 1 → lo ≤ q → q ≤ hi → f q = 1 →
      place p = place q → p = q := by
    intro p q _ _ hp _ _ hq e
    rcases Int.lt_trichotomy p q with l | l | l
    · have a := steps_up f P hP h p (q - 1) (by omega)
      have b := hP q
      simp only [place] at e; omega
    · exact l
    · have a := steps_up f P hP h q (p - 1) (by omega)
      have b := hP p
      simp only [place] at e; omega
  refine ⟨rank, place, ?_, ?_⟩
  · intro j h1 h2
    have hi' : lo - 1 ≤ hi := by
      have := steps_up f P hP h hi (lo - 1)
      by_cases l : lo - 1 ≤ hi
      · exact l
      · have := this (by omega); omega
    have reach := steps_reach f P hP h lo (hi - (lo - 1)).toNat (j + 1) (by omega)
      (by have e : lo - 1 + ((hi - (lo - 1)).toNat : Int) = hi := by omega
          rw [e]; omega)
    have ex : ∃ p, lo ≤ p ∧ p ≤ hi ∧ f p = 1 ∧ place p = j := by
      obtain ⟨p, a, b, c, d⟩ := reach
      exact ⟨p, a, by omega, c, by simp only [place]; omega⟩
    simp only [rank, dif_pos ex]
    exact Classical.choose_spec ex
  · intro p a b c
    have s := hP p
    have u := steps_up f P hP h (lo - 1) (p - 1) (by omega)
    have v := steps_up f P hP h p hi b
    refine ⟨by simp only [place]; omega, by simp only [place]; omega, ?_⟩
    have ex : ∃ q, lo ≤ q ∧ q ≤ hi ∧ f q = 1 ∧ place q = place p := ⟨p, a, b, c, rfl⟩
    simp only [rank, dif_pos ex]
    obtain ⟨q1, q2, q3, q4⟩ := Classical.choose_spec ex
    exact inj _ _ q1 q2 q3 a b c q4

/-! ## Rounds that append several items (SPEC.md §7.46.13) -/

/-- A function whose steps are from 0 on does not go down. -/
theorem parts_up (size P : Int → Int) (hP : ∀ t, P t - P (t - 1) = size t)
    (h : ∀ i, 0 ≤ size i) (v u : Int) (hu : v ≤ u) : P v ≤ P u := by
  have key : ∀ n : Nat, P v ≤ P (v + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := hP (v + ((n + 1 : Nat) : Int))
      have e : v + ((n + 1 : Nat) : Int) - 1 = v + n := by omega
      rw [e] at hs
      have := h (v + ((n + 1 : Nat) : Int))
      omega
  have := key (u - v).toNat
  have e : v + ((u - v).toNat : Int) = u := by omega
  rwa [e] at this

/-- Each number below the sum of the sizes is in one round. -/
theorem parts_reach (P : Int → Int) (lo : Int) :
    ∀ (n : Nat) (j : Int), 0 ≤ j → j < P (lo - 1 + n) - P (lo - 1) →
      ∃ p, lo ≤ p ∧ p ≤ lo - 1 + n ∧ P (p - 1) - P (lo - 1) ≤ j ∧ j < P p - P (lo - 1) := by
  intro n
  induction n with
  | zero => intro j a b; simp at b; omega
  | succ n ih =>
    intro j a b
    by_cases l : j < P (lo - 1 + n) - P (lo - 1)
    · obtain ⟨p, p1, p2, p3, p4⟩ := ih j a l
      exact ⟨p, p1, by omega, p3, p4⟩
    · refine ⟨lo - 1 + ((n + 1 : Nat) : Int), by omega, by omega, ?_, b⟩
      have e : lo - 1 + ((n + 1 : Nat) : Int) - 1 = lo - 1 + n := by omega
      rw [e]; omega

/-- The rounds that each append `size` items, with the spots of those items,
and the places 0 to the sum of the sizes less one are one to one: what the
prover states of `rank`, `spot` and `place`, and that an item is after those
of the rounds before its own. -/
theorem part_ranks (size P : Int → Int) (hP : ∀ t, P t - P (t - 1) = size t)
    (h : ∀ i, 0 ≤ size i) (lo hi : Int) :
    ∃ (rank spot : Int → Int) (place : Int → Int → Int),
      (∀ j, 0 ≤ j → j < P hi - P (lo - 1) →
        lo ≤ rank j ∧ rank j ≤ hi ∧ 0 ≤ spot j ∧ spot j < size (rank j) ∧
          place (rank j) (spot j) = j ∧ P (rank j - 1) - P (lo - 1) + spot j = j) ∧
      (∀ p k, lo ≤ p → p ≤ hi → 0 ≤ k → k < size p →
        0 ≤ place p k ∧ place p k < P hi - P (lo - 1) ∧
          rank (place p k) = p ∧ spot (place p k) = k) := by
  classical
  let within : Int → Int → Prop := fun j p =>
    lo ≤ p ∧ p ≤ hi ∧ P (p - 1) - P (lo - 1) ≤ j ∧ j < P p - P (lo - 1)
  let rank : Int → Int := fun j => if hj : ∃ p, within j p then Classical.choose hj else 0
  have one : ∀ j p q, within j p → within j q → p = q := by
    intro j p q ⟨_, _, a, b⟩ ⟨_, _, c, d⟩
    rcases Int.lt_trichotomy p q with l | l | l
    · have := parts_up size P hP h p (q - 1) (by omega); omega
    · exact l
    · have := parts_up size P hP h q (p - 1) (by omega); omega
  refine ⟨rank, fun j => j - (P (rank j - 1) - P (lo - 1)),
    fun p k => P (p - 1) - P (lo - 1) + k, ?_, ?_⟩
  · intro j h1 h2
    have up : lo - 1 ≤ hi := by
      by_cases l : lo - 1 ≤ hi
      · exact l
      · have := parts_up size P hP h hi (lo - 1) (by omega); omega
    have e : lo - 1 + ((hi - (lo - 1)).toNat : Int) = hi := by omega
    have ex : ∃ p, within j p := by
      obtain ⟨p, a, b, c, d⟩ := parts_reach P lo (hi - (lo - 1)).toNat j h1 (by rw [e]; exact h2)
      exact ⟨p, a, by omega, c, d⟩
    have r : within j (rank j) := by
      simp only [rank, dif_pos ex]; exact Classical.choose_spec ex
    obtain ⟨a, b, c, d⟩ := r
    have s := hP (rank j)
    refine ⟨a, b, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
  · intro p k a b c d
    have s := hP p
    have u := parts_up size P hP h (lo - 1) (p - 1) (by omega)
    have v := parts_up size P hP h p hi b
    have w : within (P (p - 1) - P (lo - 1) + k) p := ⟨a, b, by omega, by omega⟩
    have r : rank (P (p - 1) - P (lo - 1) + k) = p := by
      have ex : ∃ q, within (P (p - 1) - P (lo - 1) + k) q := ⟨p, w⟩
      simp only [rank, dif_pos ex]
      exact one _ _ _ (Classical.choose_spec ex) w
    refine ⟨by dsimp only; omega, by dsimp only; omega, r, ?_⟩
    show P (p - 1) - P (lo - 1) + k - (P (rank (P (p - 1) - P (lo - 1) + k) - 1) - P (lo - 1)) = k
    rw [r]; omega

/-- A sum over the `n` items that rounds `lo` to `hi` appended, `size p` in
round `p`, of `g` of the round and the spot that gave each, is the sum over
those rounds of the sums over their spots: for every `rank`, `spot` and
`place` of which the prover states what `part_ranks` does. `sumRange_made` is
the case of a round that appends one item or none. -/
theorem sumRange_parts (size : Int → Int) (g : Int → Int → α) (lo hi n : Int)
    (rank spot : Int → Int) (place : Int → Int → Int)
    (there : ∀ j, 0 ≤ j → j ≤ n - 1 →
      lo ≤ rank j ∧ rank j ≤ hi ∧ 0 ≤ spot j ∧ spot j < size (rank j) ∧
        place (rank j) (spot j) = j)
    (back : ∀ p k, lo ≤ p → p ≤ hi → 0 ≤ k → k < size p →
      0 ≤ place p k ∧ place p k ≤ n - 1 ∧ rank (place p k) = p ∧ spot (place p k) = k) :
    sumRange (fun j => g (rank j) (spot j)) 0 (n - 1)
      = sumRange (fun p => sumRange (g p) 0 (size p - 1)) lo hi := by
  have one : sumRange (fun j => g (rank j) (spot j)) 0 (n - 1)
      = sumRange (fun j => sumRange (fun p => if p = rank j then g p (spot j) else 0) lo hi)
          0 (n - 1) := by
    apply sumRange_congr
    intro j a b
    have := there j a b
    rw [sumRange_point (fun p => g p (spot j)), if_pos (by omega)]
  rw [one, sumRange_swap]
  apply sumRange_congr
  intro p a b
  have two : sumRange (fun j => if p = rank j then g p (spot j) else 0) 0 (n - 1)
      = sumRange (fun j => sumRange
          (fun k => if k = spot j then (if p = rank j then g p k else 0) else 0) 0 (size p - 1))
          0 (n - 1) := by
    apply sumRange_congr
    intro j c d
    have hj := there j c d
    rw [sumRange_point (fun k => if p = rank j then g p k else 0)]
    by_cases e : p = rank j
    · subst e
      rw [if_pos rfl, if_pos (by omega)]
    · simp only [if_neg e]; split <;> rfl
  rw [two, sumRange_swap]
  apply sumRange_congr
  intro k c d
  have hp := back p k a b c (by omega)
  have three : sumRange
        (fun j => if k = spot j then (if p = rank j then g p k else 0) else 0) 0 (n - 1)
      = sumRange (fun j => if j = place p k then g p k else 0) 0 (n - 1) := by
    apply sumRange_congr
    intro j e f
    have hj := there j e f
    by_cases s : k = spot j
    · by_cases r : p = rank j
      · rw [if_pos s, if_pos r, if_pos (by rw [r, s]; exact hj.2.2.2.2.symm)]
      · rw [if_pos s, if_neg r, if_neg (fun q => r (by rw [q]; exact hp.2.2.1.symm))]
    · rw [if_neg s, if_neg (fun q => s (by rw [q]; exact hp.2.2.2.symm))]
  rw [three, sumRange_point (fun _ => g p k), if_pos ⟨hp.1, hp.2.1⟩]

/-- A rule holds of every item that was appended exactly when it holds of
what every round that appends does (SPEC.md §7.63.7): so a rule on every
item of a list that a loop made is one on its rounds. -/
theorem picked_every {f : Int → Int} {lo hi n : Int} {rank place : Int → Int}
    (ranks : ∀ j, 0 ≤ j → j < n → lo ≤ rank j ∧ rank j ≤ hi ∧ f (rank j) = 1 ∧ place (rank j) = j)
    (places : ∀ p, lo ≤ p → p ≤ hi → f p = 1 → 0 ≤ place p ∧ place p < n ∧ rank (place p) = p)
    (rule : Int → Prop) :
    (∀ j, 0 ≤ j → j < n → rule (rank j)) ↔ (∀ p, lo ≤ p → p ≤ hi → f p = 1 → rule p) := by
  constructor
  · intro h p a b c
    obtain ⟨x, y, z⟩ := places p a b c
    exact z ▸ h (place p) x y
  · intro h j a b
    obtain ⟨x, y, z, _⟩ := ranks j a b
    exact h (rank j) x y z

/-! ## The first round that counts (SPEC.md §7.46.8)

For a count of 0s and 1s that is at least 1, the prover names its first
round that counts: a round of its range whose term is 1 and before which
the count is 0. It states that only for the positions a rule's
counterexample names, as a function of that position; such a function
exists (`first_rounds`). -/

/-- A count of 0s and 1s that is at least 1 has a first round that
counts. -/
theorem first_round (f : Int → Int) (P : Int → Int) (hP : ∀ t, P t - P (t - 1) = f t)
    (h : ∀ i, f i = 0 ∨ f i = 1) (lo hi : Int) (hc : 1 ≤ P hi - P (lo - 1)) :
    ∃ w, lo ≤ w ∧ w ≤ hi ∧ f w = 1 ∧ P (w - 1) = P (lo - 1) := by
  have hi' : lo - 1 ≤ hi := by
    by_cases l : lo - 1 ≤ hi
    · exact l
    · have := steps_up f P hP h hi (lo - 1) (by omega); omega
  have reach := steps_reach f P hP h lo (hi - (lo - 1)).toNat 1 (Int.le_refl _)
    (by have e : lo - 1 + ((hi - (lo - 1)).toNat : Int) = hi := by omega
        rw [e]; exact hc)
  obtain ⟨w, a, b, c, d⟩ := reach
  have s := hP w
  exact ⟨w, a, by omega, c, by omega⟩

/-- What the prover states of `first`, for every value `x` of the outer
position (the range and the terms may read it). -/
theorem first_rounds {β : Type} (f : β → Int → Int) (P : β → Int → Int)
    (hP : ∀ x t, P x t - P x (t - 1) = f x t) (h : ∀ x i, f x i = 0 ∨ f x i = 1)
    (lo hi : β → Int) :
    ∃ first : β → Int, ∀ x, 1 ≤ P x (hi x) - P x (lo x - 1) →
      lo x ≤ first x ∧ first x ≤ hi x ∧ f x (first x) = 1 ∧
        P x (first x - 1) = P x (lo x - 1) := by
  classical
  refine ⟨fun x => if hc : 1 ≤ P x (hi x) - P x (lo x - 1) then
      Classical.choose (first_round (f x) (P x) (hP x) (h x) (lo x) (hi x) hc) else 0, ?_⟩
  intro x hc
  simp only [dif_pos hc]
  exact Classical.choose_spec (first_round (f x) (P x) (hP x) (h x) (lo x) (hi x) hc)

/-! ## Loops that pick by what came before (SPEC.md §7.46.9)

Two rounds that count give a count of at least 2 (`steps_two_points`).
A loop whose test reads its own list as it was before the round has, for
each round, the number of items `before` it: the `c` items the list
starts with at the first round, one more after each round that appends
(`picked_before`); the item a round appends is the next one. Two loops over the same rounds
that append in the same rounds append the same number of items, and their
`rank`s agree (`picked_same_rounds`), since a round's place fixes it. -/

/-- Two rounds of the range that count give a count of at least 2. -/
theorem steps_two_points (f : Int → Int) (P : Int → Int) (hP : ∀ t, P t - P (t - 1) = f t)
    (h : ∀ i, f i = 0 ∨ f i = 1) (lo hi v w : Int) (hv1 : lo ≤ v) (hv2 : v ≤ hi)
    (hw1 : lo ≤ w) (hw2 : w ≤ hi) (hne : v ≠ w) (hv : f v = 1) (hw : f w = 1) :
    2 ≤ P hi - P (lo - 1) := by
  rcases Int.lt_or_gt_of_ne hne with l | l
  · have a := steps_up f P hP h (lo - 1) (v - 1) (by omega)
    have b := steps_up f P hP h v (w - 1) (by omega)
    have c := steps_up f P hP h w hi hw2
    have d := hP v
    have e := hP w
    omega
  · have a := steps_up f P hP h (lo - 1) (w - 1) (by omega)
    have b := steps_up f P hP h w (v - 1) (by omega)
    have c := steps_up f P hP h v hi hv2
    have d := hP v
    have e := hP w
    omega

/-- What is counted before a round is at most the whole, and so is the round with it where it
counts (SPEC.md §7.46.26). -/
theorem steps_within (f : Int → Int) (P : Int → Int) (hP : ∀ t, P t - P (t - 1) = f t)
    (h : ∀ i, f i = 0 ∨ f i = 1) (lo hi : Int) :
    (∀ u, lo - 1 ≤ u → u ≤ hi → P (lo - 1) ≤ P u ∧ P u ≤ P hi) ∧
      (∀ w, lo ≤ w → w ≤ hi → f w = 1 → P (lo - 1) ≤ P (w - 1) ∧ P (w - 1) + 1 ≤ P hi) := by
  refine ⟨fun u a b => ⟨steps_up f P hP h (lo - 1) u a, steps_up f P hP h u hi b⟩, ?_⟩
  intro w a b c
  have below := steps_up f P hP h (lo - 1) (w - 1) (by omega)
  have above := steps_up f P hP h w hi b
  have here := hP w
  exact ⟨below, by omega⟩

/-- **Two rounds that count (SPEC.md §7.46.26).** A count of 0s and 1s that is at least 2 has
two: what the prover states of `one` and `other`, for every value `x` of what the sum reads from
outside (its range and its terms may read it). Where the count is at least 1, `one x` is its first
round that counts; where it is at least 2, `other x` is its second. -/
theorem two_rounds {β : Type} (f : β → Int → Int) (P : β → Int → Int)
    (hP : ∀ x t, P x t - P x (t - 1) = f x t) (h : ∀ x i, f x i = 0 ∨ f x i = 1)
    (lo hi : β → Int) :
    ∃ one other : β → Int, ∀ x,
      (1 ≤ P x (hi x) - P x (lo x - 1) →
        lo x ≤ one x ∧ one x ≤ hi x ∧ f x (one x) = 1 ∧ P x (one x - 1) = P x (lo x - 1)) ∧
      (2 ≤ P x (hi x) - P x (lo x - 1) →
        one x < other x ∧ other x ≤ hi x ∧ f x (other x) = 1 ∧
          P x (other x - 1) = P x (lo x - 1) + 1) := by
  obtain ⟨one, h1⟩ := first_rounds f P hP h lo hi
  obtain ⟨other, h2⟩ := first_rounds f P hP h (fun x => one x + 1) hi
  refine ⟨one, other, fun x => ⟨h1 x, fun two => ?_⟩⟩
  obtain ⟨_, _, c, d⟩ := h1 x (by omega)
  have s := hP x (one x)
  have e : one x + 1 - 1 = one x := by omega
  have later := h2 x (by simp only [e]; omega)
  simp only [e] at later
  exact ⟨by have := later.1; omega, later.2.1, later.2.2.1, by have := later.2.2.2; omega⟩

/-- The number of items before each round: what the prover states of
`before` (the `c` items the list starts with at the first round, one
more after each round that appends, `c` and the count after the last
round). -/
theorem picked_before (f : Int → Int) (P : Int → Int) (hP : ∀ t, P t - P (t - 1) = f t)
    (c lo hi : Int) :
    ∃ before : Int → Int, before lo = c ∧
      (∀ p, lo ≤ p → p ≤ hi → before (p + 1) = before p + f p) ∧
      before (hi + 1) = c + (P hi - P (lo - 1)) := by
  refine ⟨fun p => c + (P (p - 1) - P (lo - 1)), by simp, ?_, by simp⟩
  intro p _ _
  have := hP p
  simp only [Int.add_sub_cancel]
  omega

/-- Two `rank`s of the same rounds, each giving the round whose place
(the number before it, from 0) is `j`, agree: two loops over the same
rounds that append in the same rounds append in the same order. -/
theorem picked_same_rounds (f : Int → Int) (P : Int → Int) (hP : ∀ t, P t - P (t - 1) = f t)
    (h : ∀ i, f i = 0 ∨ f i = 1) (lo hi : Int) (r1 r2 : Int → Int)
    (h1 : ∀ j, 0 ≤ j → j < P hi - P (lo - 1) →
      lo ≤ r1 j ∧ r1 j ≤ hi ∧ f (r1 j) = 1 ∧ P (r1 j - 1) - P (lo - 1) = j)
    (h2 : ∀ j, 0 ≤ j → j < P hi - P (lo - 1) →
      lo ≤ r2 j ∧ r2 j ≤ hi ∧ f (r2 j) = 1 ∧ P (r2 j - 1) - P (lo - 1) = j) :
    ∀ j, 0 ≤ j → j < P hi - P (lo - 1) → r1 j = r2 j := by
  intro j a b
  obtain ⟨p1, p2, p3, p4⟩ := h1 j a b
  obtain ⟨q1, q2, q3, q4⟩ := h2 j a b
  rcases Int.lt_trichotomy (r1 j) (r2 j) with l | l | l
  · have u := steps_up f P hP h (r1 j) (r2 j - 1) (by omega)
    have s := hP (r1 j)
    omega
  · exact l
  · have u := steps_up f P hP h (r2 j) (r1 j - 1) (by omega)
    have s := hP (r2 j)
    omega

/-! ## Two lists compared by what made them (SPEC.md §7.46.14)

A place is a round, a spot of it, and so on: here any type with an order in
which no place is before itself. `Lists n C at` says that `at 0`, ..., `at (n -
1)` are the places of which `C` holds, in order, each once. -/

/-- `place` goes through the places of which `C` holds, in order. -/
structure Lists {β : Type} (before : β → β → Prop) (n : Int) (C : β → Prop)
    (place : Int → β) : Prop where
  count : 0 ≤ n
  up : ∀ i j, 0 ≤ i → i < j → j < n → before (place i) (place j)
  holds : ∀ j, 0 ≤ j → j < n → C (place j)
  all : ∀ x, C x → ∃ j, 0 ≤ j ∧ j < n ∧ place j = x

theorem same_until {β : Type} {before : β → β → Prop} (irrefl : ∀ x, ¬ before x x)
    (trans : ∀ x y z, before x y → before y z → before x z)
    {n m : Int} {C : β → Prop} {a b : Int → β}
    (ha : Lists before n C a) (hb : Lists before m C b) :
    ∀ k : Nat, (k : Int) < n → (k : Int) < m → a k = b k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro kn km
    obtain ⟨i, i1, i2, i3⟩ := hb.all _ (ha.holds k (by omega) kn)
    obtain ⟨j, j1, j2, j3⟩ := ha.all _ (hb.holds k (by omega) km)
    rcases Int.lt_trichotomy i k with l | l | l
    · have same := ih i.toNat (by omega) (by omega) (by omega)
      rw [Int.toNat_of_nonneg i1] at same
      have := ha.up i k i1 l kn
      rw [same, i3] at this
      exact absurd this (irrefl _)
    · rw [← i3, l]
    · have u := hb.up k i (by omega) l i2
      rw [i3] at u
      rcases Int.lt_trichotomy j k with r | r | r
      · have same := ih j.toNat (by omega) (by omega) (by omega)
        rw [Int.toNat_of_nonneg j1] at same
        have := hb.up j k j1 r km
        rw [← same, j3] at this
        exact absurd this (irrefl _)
      · rw [← j3, r]
      · have v := ha.up k j (by omega) r j2
        rw [j3] at v
        exact absurd (trans _ _ _ u v) (irrefl _)

/-- Where the same places hold an item in two lists, they hold as many, and
each item is of the same place: for places of any number of parts. -/
theorem same_places {β : Type} {before : β → β → Prop} (irrefl : ∀ x, ¬ before x x)
    (trans : ∀ x y z, before x y → before y z → before x z)
    {n m : Int} {C D : β → Prop} {a b : Int → β}
    (ha : Lists before n C a) (hb : Lists before m D b) (same : ∀ x, C x ↔ D x) :
    n = m ∧ ∀ j, 0 ≤ j → j < n → a j = b j := by
  obtain rfl : C = D := funext fun x => propext (same x)
  have no_more : ∀ {n m : Int} {a b : Int → β}, Lists before n C a → Lists before m C b →
      ¬ n < m := by
    intro n m a b ha hb l
    obtain ⟨j, j1, j2, j3⟩ := ha.all _ (hb.holds n ha.count l)
    have e := same_until irrefl trans ha hb j.toNat (by omega) (by omega)
    rw [Int.toNat_of_nonneg j1] at e
    have := hb.up j n j1 j2 l
    rw [← e, j3] at this
    exact irrefl _ this
  have e : n = m := by
    have := no_more ha hb
    have := no_more hb ha
    omega
  refine ⟨e, fun j j1 j2 => ?_⟩
  have := same_until irrefl trans ha hb j.toNat (by omega) (by omega)
  rwa [Int.toNat_of_nonneg j1] at this

/-- The items that rounds appended are in the order of their rounds, those of
one round in the order of its spots, and there is one for each spot. -/
theorem parts_listed (size P : Int → Int) (hP : ∀ t, P t - P (t - 1) = size t)
    (h : ∀ i, 0 ≤ size i) (lo hi : Int) (up : lo ≤ hi + 1) (rank spot : Int → Int)
    (at_place : ∀ j, 0 ≤ j → j < P hi - P (lo - 1) →
      lo ≤ rank j ∧ rank j ≤ hi ∧ 0 ≤ spot j ∧ spot j < size (rank j) ∧
        P (rank j - 1) - P (lo - 1) + spot j = j) :
    Lists (fun x y : Int × Int => x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2) (P hi - P (lo - 1))
      (fun x => lo ≤ x.1 ∧ x.1 ≤ hi ∧ 0 ≤ x.2 ∧ x.2 < size x.1)
      (fun j => (rank j, spot j)) := by
  have one : ∀ p k q l, 0 ≤ k → k < size p → 0 ≤ l → l < size q →
      P (p - 1) + k ≤ P (q - 1) + l → p < q ∨ p = q ∧ k ≤ l := by
    intro p k q l k1 k2 l1 l2 le
    rcases Int.lt_trichotomy p q with r | r | r
    · exact .inl r
    · subst r; exact .inr ⟨rfl, by omega⟩
    · have := parts_up size P hP h q (p - 1) (by omega)
      have := hP q
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := parts_up size P hP h (lo - 1) hi (by omega); omega
  · intro i j i1 l j2
    obtain ⟨_, _, a3, a4, a5⟩ := at_place i i1 (by omega)
    obtain ⟨_, _, b3, b4, b5⟩ := at_place j (by omega) j2
    rcases one (rank i) (spot i) (rank j) (spot j) a3 a4 b3 b4 (by omega) with r | ⟨r, _⟩
    · exact .inl r
    · refine .inr ⟨r, ?_⟩
      dsimp only
      rw [r] at a5
      omega
  · intro j j1 j2
    obtain ⟨a1, a2, a3, a4, _⟩ := at_place j j1 j2
    exact ⟨a1, a2, a3, a4⟩
  · rintro ⟨p, k⟩ ⟨p1, p2, k1, k2⟩
    dsimp only at p1 p2 k1 k2
    have u := parts_up size P hP h (lo - 1) (p - 1) (by omega)
    have v := parts_up size P hP h p hi p2
    have s := hP p
    refine ⟨P (p - 1) - P (lo - 1) + k, by omega, by omega, ?_⟩
    obtain ⟨_, _, a3, a4, a5⟩ := at_place (P (p - 1) - P (lo - 1) + k) (by omega) (by omega)
    have x := one _ _ _ _ a3 a4 k1 k2 (by omega)
    have y := one _ _ _ _ k1 k2 a3 a4 (by omega)
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

/-- A list that goes through the items of another holds an item for the places
those are of: a part of a place is replaced by the parts that it is of, which
keeps the order. -/
theorem through_places {β γ : Type} {before : β → β → Prop} {earlier : γ → γ → Prop}
    {n : Int} {C : β → Prop} {place : Int → β} (h : Lists before n C place) (g : β → γ)
    (keeps : ∀ x y, C x → C y → before x y → earlier (g x) (g y)) :
    Lists earlier n (fun y => ∃ x, C x ∧ g x = y) (fun j => g (place j)) where
  count := h.count
  up i j i1 l j2 := keeps _ _ (h.holds i i1 (by omega)) (h.holds j (by omega) j2)
    (h.up i j i1 l j2)
  holds j j1 j2 := ⟨_, h.holds j j1 j2, rfl⟩
  all := by
    rintro y ⟨x, cx, rfl⟩
    obtain ⟨j, j1, j2, rfl⟩ := h.all x cx
    exact ⟨j, j1, j2, rfl⟩

/-- The same list read from its last item: each part of a place counted from
the end as well, which turns the order round. -/
theorem backward_places {β γ : Type} {before : β → β → Prop} {earlier : γ → γ → Prop}
    {n : Int} {C : β → Prop} {place : Int → β} (h : Lists before n C place) (g : β → γ)
    (turns : ∀ x y, C x → C y → before x y → earlier (g y) (g x)) :
    Lists earlier n (fun y => ∃ x, C x ∧ g x = y) (fun j => g (place (n - 1 - j))) where
  count := h.count
  up i j i1 l j2 := turns _ _ (h.holds _ (by omega) (by omega)) (h.holds _ (by omega) (by omega))
    (h.up (n - 1 - j) (n - 1 - i) (by omega) (by omega) (by omega))
  holds j j1 j2 := ⟨_, h.holds _ (by omega) (by omega), rfl⟩
  all := by
    rintro y ⟨x, cx, rfl⟩
    obtain ⟨j, j1, j2, rfl⟩ := h.all x cx
    exact ⟨n - 1 - j, by omega, by omega, by
      show g (place (n - 1 - (n - 1 - j))) = _
      rw [show n - 1 - (n - 1 - j) = j by omega]⟩

/-- The items of the rounds before `k` are the first items: as many as those
rounds appended. -/
theorem places_split (size P : Int → Int) (hP : ∀ t, P t - P (t - 1) = size t)
    (h : ∀ i, 0 ≤ size i) (lo k j : Int) (rank spot : Int → Int)
    (at_place : 0 ≤ spot j ∧ spot j < size (rank j) ∧
      P (rank j - 1) - P (lo - 1) + spot j = j) :
    rank j < k ↔ j < P (k - 1) - P (lo - 1) := by
  obtain ⟨a, b, c⟩ := at_place
  have s := hP (rank j)
  constructor
  · intro l
    have := parts_up size P hP h (rank j) (k - 1) (by omega)
    omega
  · intro l
    refine Int.not_le.mp fun r => ?_
    have := parts_up size P hP h (k - 1) (rank j - 1) (by omega)
    omega

/-- **A name for each item (SPEC §7.46.24).** Where at every position that is there some
value is as `stated`, one function of the position names them all. A proof may so read
what every item of a list keeps as one round of a loop, with each name a function of the
position. `Position` is a pair or more where the item is in a list inside a list. -/
theorem every_item_named {Position Name : Type} [Nonempty Name] (there : Position → Prop)
    (stated : Position → Name → Prop) (each : ∀ p, there p → ∃ v, stated p v) :
    ∃ named : Position → Name, ∀ p, there p → stated p (named p) := by
  classical
  refine ⟨fun p => if h : there p then (each p h).choose else Classical.ofNonempty, ?_⟩
  intro p h
  simp only [h, dif_pos]
  exact (each p h).choose_spec

/-- **Two equal made lists (SPEC §7.46.24)** are made of as many items, with equal
results at every position, and the other way round. -/
theorem made_equal {α β γ : Type} (f : α → γ) (g : β → γ) (xs : List α) (ys : List β) :
    xs.map f = ys.map g ↔
      xs.length = ys.length ∧
        ∀ i (hx : i < xs.length) (hy : i < ys.length), f xs[i] = g ys[i] := by
  constructor
  · intro h
    refine ⟨by simpa using congrArg List.length h, ?_⟩
    intro i hx hy
    have := congrArg (fun l => l[i]?) h
    simpa [hx, hy] using this
  · intro ⟨len, each⟩
    apply List.ext_getElem
    · simpa using len
    · intro i hx hy
      simpa using each i (by simpa using hx) (by simpa using hy)

end Entia.Sums

/-! ## The loop that adds (SPEC.md §7.46.1) -/

namespace Entia.Run
open Entia.Sums

/-- A loop whose every round adds `d i` to the `Int` in slot `s` (and
keeps whatever else `Keep` says) leaves in that slot what was there plus
the sum of `d` over its rounds: `n` rounds from `i`, as `iterate` runs
them, for every way of running a round the hypothesis describes. This is
how the prover reads such a loop. -/
theorem iterate_adds (round : List Value → Int → Except Failure Flow) (s : Nat)
    (d : Int → Int) (Keep : List Value → Prop)
    (hround : ∀ lets i a lets', Keep lets → lets[s]? = some (.int a) →
      round lets i = .ok (.next lets') → Keep lets' ∧ lets'[s]? = some (.int (a + d i))) :
    ∀ (n : Nat) (i a : Int) (lets lets' : List Value), Keep lets → lets[s]? = some (.int a) →
      iterate round n i lets = .ok (.next lets') →
      lets'[s]? = some (.int (a + sumN d i n)) := by
  intro n
  induction n with
  | zero =>
    intro i a lets lets' _ ha h
    simp [iterate, pure, Except.pure] at h
    subst h; simp [sumN, ha]
  | succ n ih =>
    intro i a lets lets' hk ha h
    simp only [iterate, bind, Except.bind] at h
    cases hr : round lets i with
    | error e => rw [hr] at h; cases h
    | ok flow =>
      rw [hr] at h
      cases flow with
      | returned v => cases h
      | next mid =>
        obtain ⟨hk', hm⟩ := hround lets i a mid hk ha hr
        have := ih (i + 1) (a + d i) mid lets' hk' hm h
        rw [this, sumN_front]
        congr 2; grind

end Entia.Run

namespace Entia.Sums

/-- **The same total whatever each item counts for is the same items (SPEC
§7.46.17).** What is proved of a function nothing is known of holds of every
function `w`; so two lists that then always count for the same have the same items,
each as often, in some order. -/
theorem same_items {α : Type} (xs ys : List α)
    (h : ∀ w : α → Int, (xs.map w).sum = (ys.map w).sum) : xs.Perm ys := by
  classical
  rw [List.perm_iff_count]
  intro a
  have key : ∀ l : List α, (l.map fun x => if x = a then (1:Int) else 0).sum = l.count a := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      by_cases hx : x = a
      · simp [ih, hx]; omega
      · simp [ih, hx]
  have := h fun x => if x = a then 1 else 0
  rw [key, key] at this
  omega

/-- **Items in some order are at other places, each at one (SPEC §7.46.17).** Of
such a list the proofs say that much and no more: `place` gives where in `ys` an item
of `xs` is, `rank` where in `xs` one of `ys` is, and each undoes the other. -/
theorem same_items_placed {α : Type} {xs ys : List α} (h : xs.Perm ys) :
    xs.length = ys.length ∧ ∃ place rank : Nat → Nat,
      (∀ i, i < xs.length → place i < xs.length ∧ rank (place i) = i ∧
        ys[place i]? = xs[i]?) ∧
      ∀ j, j < xs.length → rank j < xs.length ∧ place (rank j) = j := by
  induction h with
  | nil => exact ⟨rfl, id, id, by simp, by simp⟩
  | @cons x xs ys _ ih =>
    obtain ⟨same, place, rank, there, back⟩ := ih
    refine ⟨by simp [same], fun i => match i with | 0 => 0 | i + 1 => place i + 1,
      fun j => match j with | 0 => 0 | j + 1 => rank j + 1, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simp
      | succ i => simpa using there i (by simpa using hi)
    · intro j hj
      cases j with
      | zero => simp
      | succ j => simpa using back j (by simpa using hj)
  | swap x y l =>
    let turn : Nat → Nat := fun i => match i with | 0 => 1 | 1 => 0 | i + 2 => i + 2
    refine ⟨by simp, turn, turn, ?_, ?_⟩
    · intro i hi
      match i with
      | 0 => simp [turn]
      | 1 => simp [turn]
      | i + 2 => simpa [turn] using hi
    · intro j hj
      match j with
      | 0 => simp [turn]
      | 1 => simp [turn]
      | j + 2 => simpa [turn] using hj
  | trans _ _ one two =>
    obtain ⟨same, place, rank, there, back⟩ := one
    obtain ⟨same', place', rank', there', back'⟩ := two
    refine ⟨same.trans same', place' ∘ place, rank ∘ rank', ?_, ?_⟩
    · intro i hi
      obtain ⟨a, b, c⟩ := there i hi
      obtain ⟨a', b', c'⟩ := there' (place i) (same ▸ a)
      exact ⟨same ▸ a', by simp [b', b], by simp [c', c]⟩
    · intro j hj
      obtain ⟨a, b⟩ := back' j (same ▸ hj)
      obtain ⟨c, d⟩ := back (rank' j) (same ▸ a)
      exact ⟨c, by simp [d, b]⟩

/-- And what is added up over such a list is the same, in any numbers that are added
up (SPEC §7.46.17). -/
theorem same_items_sum {α β : Type} (add : β → β → β) (zero : β)
    (comm : ∀ a b c, add a (add b c) = add b (add a c)) (f : α → β) {xs ys : List α}
    (h : xs.Perm ys) :
    (xs.map f).foldr add zero = (ys.map f).foldr add zero := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp [comm (f x)]
  | trans _ _ one two => exact one.trans two

/-- **Never more, whatever each item counts for, is only some of the items (SPEC
§7.46.19).** For every function `w` that is nowhere below 0, one list counts for at
most what the other does: then it has some of the items of the other, each at most as
often, in some order: `zs` leaves items of `ys` out and moves none. -/
theorem some_items {α : Type} (xs ys : List α)
    (h : ∀ w : α → Int, (∀ a, 0 ≤ w a) → (xs.map w).sum ≤ (ys.map w).sum) :
    ∃ zs : List α, xs.Perm zs ∧ zs.Sublist ys := by
  classical
  have key : ∀ (a : α) (l : List α),
      (l.map fun x => if x = a then (1:Int) else 0).sum = l.count a := by
    intro a l
    induction l with
    | nil => simp
    | cons x l ih =>
      by_cases hx : x = a
      · simp [ih, hx]; omega
      · simp [ih, hx]
  have counts : ∀ a, xs.count a ≤ ys.count a := by
    intro a
    have := h (fun x => if x = a then 1 else 0) (by intro x; by_cases hx : x = a <;> simp [hx])
    rw [key, key] at this
    omega
  clear h key
  induction ys generalizing xs with
  | nil =>
    refine ⟨[], ?_, List.Sublist.refl _⟩
    cases xs with
    | nil => exact List.Perm.refl _
    | cons x xs => have := counts x; simp at this
  | cons y ys ih =>
    by_cases hy : y ∈ xs
    · have split := List.perm_cons_erase hy
      obtain ⟨zs, perm, sub⟩ := ih (xs.erase y) (by
        intro a
        have now := counts a
        have same := split.count_eq a
        rw [List.count_cons] at now same
        omega)
      exact ⟨y :: zs, split.trans (perm.cons y), sub.cons₂ y⟩
    · obtain ⟨zs, perm, sub⟩ := ih xs (by
        intro a
        have now := counts a
        rw [List.count_cons] at now
        by_cases ha : y = a
        · subst ha; simp [List.count_eq_zero_of_not_mem hy]
        · simpa [ha] using now)
      exact ⟨zs, perm, sub.cons y⟩

end Entia.Sums
