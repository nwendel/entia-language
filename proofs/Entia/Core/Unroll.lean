import Entia.Core.Expr

/-! # Loops read round by round (SPEC.md §7.42.6.1, N4)

Where the numbers of a `for each` loop are literals, as a call on a
constant gives them, the prover reads the loop round by round: the first
round with the first number and the let slots before the loop, each next
round with the next number and what the round before left, the loop
returning what the first round that returns gives. These theorems say that
this is what `iterate`, the loop of the reference interpreter, does: one
round and then the rest, for any split of the rounds. -/

namespace Entia.Run

/-- One round, then the others: a round that returns ends the loop, one
that does not hands its slots and the next number to the rest. -/
theorem iterate_succ (round : List Value → Int → Except Failure Flow) (n : Nat) (i : Int)
    (lets : List Value) :
    iterate round (n + 1) i lets =
      (do
        match ← round lets i with
        | .returned v => return .returned v
        | .next lets => iterate round n (i + 1) lets) := rfl

/-- `m` rounds, then `n` more from the number after them: the loop read in
any two parts, so in parts of one round each. -/
theorem iterate_append (round : List Value → Int → Except Failure Flow) :
    ∀ (m n : Nat) (i : Int) (lets : List Value),
      iterate round (m + n) i lets =
        (do
          match ← iterate round m i lets with
          | .returned v => return .returned v
          | .next lets => iterate round n (i + m) lets) := by
  intro m
  induction m with
  | zero => intro n i lets; simp [iterate, bind, Except.bind, pure, Except.pure]
  | succ m ih =>
    intro n i lets
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [iterate, bind, Except.bind]
    cases round lets i with
    | error e => rfl
    | ok flow =>
      cases flow with
      | returned v => rfl
      | next mid =>
        simp only
        rw [ih n (i + 1) mid]
        simp only [bind, Except.bind]
        rw [show i + 1 + (m : Int) = i + ((m + 1 : Nat) : Int) by omega]

/-- No round from `0` numbers: the slots stay, nothing is returned. -/
theorem iterate_zero (round : List Value → Int → Except Failure Flow) (i : Int)
    (lets : List Value) : iterate round 0 i lets = .ok (.next lets) := rfl

end Entia.Run
