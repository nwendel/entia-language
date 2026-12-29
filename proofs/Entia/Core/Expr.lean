import Entia.Core.Syntax
import Entia.Core.Eval

/-!
# Expressions and functions: what is proved (SPEC.md §7.17, §12.8, X1)

Facts about the reference evaluator of `Entia.Core.Eval`.
-/

namespace Entia.Run
open Entia.Core

/-! ## What is proved -/

/-- Arithmetic on `Int` that succeeds gives the integer result, in range. -/
theorem arith_exact (op : ArithOp) (a b r : Int) :
    intArith op a b = .ok r ↔ r = op.apply a b ∧ inRange r = true := by
  unfold intArith checked
  by_cases h : inRange (op.apply a b) = true
  · simp only [h, if_true, Except.ok.injEq]
    constructor
    · intro e; subst e; exact ⟨rfl, h⟩
    · intro ⟨e, _⟩; exact e.symm
  · simp only [h]
    constructor
    · intro e; cases e
    · intro ⟨e, hr⟩; subst e; exact absurd hr h

/-! ## Working a value out and nothing else -/

@[simp] theorem worked_except {α : Type} (x : Except Failure α) :
    (worked x : Except Failure α) = x := rfl

@[simp] theorem made_except (v : Value) : (made v : Except Failure Value) = .ok v := rfl

@[simp] theorem asked_except {α : Type} (x : Except Failure α) :
    (asked x : Except Failure (Except Failure α)) = .ok x := rfl

/-- A call of a function gives what its body returns, of a constructor too:
nothing but `Keeping` keeps what is made. -/
theorem callFn_succ (fns : List RFunction) (depth i : Nat) (args : List Value) :
    callFn fns (depth + 1) i args =
      (match fns[i]? with
      | .some f => runBody (callFn fns depth) f args
      | .none => .error stuck : Except Failure Value) := by
  simp only [callFn]
  cases fns[i]? with
  | none => rfl
  | some f =>
    simp only [made_except]
    cases h : (runBody (callFn fns depth) f args : Except Failure Value) <;>
      simp [bind, Except.bind, pure, Except.pure]

/-- Arithmetic on `Int` fails exactly when the integer result is out of
range, and then with `Overflow`. -/
theorem arith_overflow (op : ArithOp) (a b : Int) :
    intArith op a b = .error overflow ↔ inRange (op.apply a b) = false := by
  unfold intArith checked
  by_cases h : inRange (op.apply a b) = true
  · simp [h]
  · simp [h]

/-- After `a with { f := v }`, `.f` reads `v`. -/
theorem with_same (fields : List Value) (i : Nat) (v : Value) (h : i < fields.length) :
    (replaceFields fields [(i, v)])[i]? = some v := by
  simp [replaceFields, h]

/-- After `a with { f := v }`, every other field reads as in `a`. -/
theorem with_other (fields : List Value) (i j : Nat) (v : Value) (h : i ≠ j) :
    (replaceFields fields [(i, v)])[j]? = fields[j]? := by
  simp [replaceFields, List.getElem?_set_ne h]

/-- `with` keeps the number of fields. -/
theorem with_length (fields : List Value) (changes : List (Nat × Value)) :
    (replaceFields fields changes).length = fields.length := by
  induction changes generalizing fields with
  | nil => rfl
  | cons c rest ih => obtain ⟨i, v⟩ := c; simp [replaceFields, ih]

/-- A function that takes a shape reads, in field `k` of the shape, the
field of the argument that the shape names there. -/
theorem shape_field (fields picked : List Value) (indices : List Nat) (k : Nat)
    (h : pickFields fields indices = some picked) (hk : k < indices.length) :
    picked[k]? = fields[indices[k]]? := by
  induction indices generalizing picked k with
  | nil => cases hk
  | cons i rest ih =>
    unfold pickFields at h
    split at h
    · rename_i v vs hv hrest
      cases h
      cases k with
      | zero => simp [hv]
      | succ k => simpa using ih vs k hrest (by simpa using hk)
    · cases h

/-- A shape has as many fields as it names. -/
theorem shape_length (fields picked : List Value) (indices : List Nat)
    (h : pickFields fields indices = some picked) : picked.length = indices.length := by
  induction indices generalizing picked with
  | nil => cases h; rfl
  | cons i rest ih =>
    unfold pickFields at h
    split at h
    · rename_i v vs hv hrest
      cases h
      simp [ih vs hrest]
    · cases h

/-- `and`, `or` and `implies` do not evaluate their right side when the
left side decides: whatever it is, also a failure, the result stands. -/
theorem and_short (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (left right : Expr) (h : eval call params lets left = .ok (.bool false)) :
    eval call params lets (.and left right) = .ok (.bool false) := by
  simp [eval, h, bind, Except.bind, pure, Except.pure]

theorem or_short (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (left right : Expr) (h : eval call params lets left = .ok (.bool true)) :
    eval call params lets (.or left right) = .ok (.bool true) := by
  simp [eval, h, bind, Except.bind, pure, Except.pure]

theorem implies_short (call : Nat → List Value → Except Failure Value)
    (params lets : List Value) (left right : Expr)
    (h : eval call params lets left = .ok (.bool false)) :
    eval call params lets (.implies left right) = .ok (.bool true) := by
  simp [eval, h, bind, Except.bind, pure, Except.pure]

/-- An `if` whose condition is true runs its first block, and when that
block returns, so does the `if`: what follows is not run. -/
theorem if_true (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (c : Expr) (thn els rest : Block) (v : Value)
    (hc : eval call params lets c = .ok (.bool true))
    (ht : evalBlock call params lets thn = .ok (.returned v)) :
    evalBlock call params lets (.ifS c thn els rest) = .ok (.returned v) := by
  simp [evalBlock, hc, ht, bind, Except.bind, pure, Except.pure]

/-- An `if` whose condition is false runs its `else` block, and when that
block returns, so does the `if`. -/
theorem if_false (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (c : Expr) (thn els rest : Block) (v : Value)
    (hc : eval call params lets c = .ok (.bool false))
    (he : evalBlock call params lets els = .ok (.returned v)) :
    evalBlock call params lets (.ifS c thn els rest) = .ok (.returned v) := by
  simp [evalBlock, hc, he, bind, Except.bind, pure, Except.pure]

/-- An `if` without `else` whose condition is false goes on with what
follows it, the let slots unchanged. -/
theorem if_skipped (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (c : Expr) (thn rest : Block)
    (hc : eval call params lets c = .ok (.bool false)) :
    evalBlock call params lets (.ifS c thn .done rest) = evalBlock call params lets rest := by
  simp [evalBlock, hc, bind, Except.bind, pure, Except.pure]

/-- A block that does not return hands its let slots, so also what it
assigned, to what follows the `if`. -/
theorem if_falls_through (call : Nat → List Value → Except Failure Value)
    (params lets after : List Value) (c : Expr) (thn els rest : Block)
    (hc : eval call params lets c = .ok (.bool true))
    (ht : evalBlock call params lets thn = .ok (.next after)) :
    evalBlock call params lets (.ifS c thn els rest) = evalBlock call params after rest := by
  simp [evalBlock, hc, ht, bind, Except.bind]

/-- A loop whose last number is below its first runs no round. -/
theorem loop_empty (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (k : Nat) (a b : Expr) (body rest : Block) (x y : Int)
    (ha : eval call params lets a = .ok (.int x)) (hb : eval call params lets b = .ok (.int y))
    (h : y < x) :
    evalBlock call params lets (.loop k a b body rest) = evalBlock call params lets rest := by
  have : (y - x + 1).toNat = 0 := by omega
  simp [evalBlock, ha, hb, this, iterate, bind, Except.bind, pure, Except.pure]

/-- A round that does not return is followed by the next round, with the
next integer and the let slots the round left. -/
theorem loop_round (round : List Value → Int → Except Failure Flow) (n : Nat) (i : Int)
    (lets after : List Value) (h : round lets i = .ok (.next after)) :
    iterate round (n + 1) i lets = iterate round n (i + 1) after := by
  simp [iterate, h, bind, Except.bind]

/-- A round that returns ends the loop with that value. -/
theorem loop_returns (round : List Value → Int → Except Failure Flow) (n : Nat) (i : Int)
    (lets : List Value) (v : Value) (h : round lets i = .ok (.returned v)) :
    iterate round (n + 1) i lets = .ok (.returned v) := by
  simp [iterate, h, bind, Except.bind, pure, Except.pure]

/-- **What rounds keep holds in every round and after the loop (SPEC §7.13.5,
§7.19.7, §7.46.16).** `inv k i` says what candidate `k` says after round `i`: it
may read the number of the round, so also the items walked so far. The
candidates are guesses, or every invariant of the aggregate an action changes, and
`left` those that are proved: each of them holds before the first round, and
after a round that does not return whenever all of them hold as it begins. Then all
of `left` hold after the last round. The ones left out are assumed nowhere. -/
theorem rounds_keep {ι : Type} (round : List Value → Int → Except Failure Flow)
    (inv : ι → Int → List Value → Prop) (left : ι → Prop)
    (keeps : ∀ lets i after, (∀ k, left k → inv k (i - 1) lets) →
      round lets i = .ok (.next after) → ∀ k, left k → inv k i after) :
    ∀ (n : Nat) (i : Int) (lets after : List Value), (∀ k, left k → inv k (i - 1) lets) →
      iterate round n i lets = .ok (.next after) →
      ∀ k, left k → inv k (i + n - 1) after := by
  intro n
  induction n with
  | zero =>
    intro i lets after before h
    simp only [iterate, pure, Except.pure] at h
    cases h
    simpa using before
  | succ n ih =>
    intro i lets after before h
    simp only [iterate, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i flow hr
      cases flow with
      | returned v => simp [pure, Except.pure] at h
      | next mid =>
        have now := keeps lets i mid before hr
        have all := ih (i + 1) mid after (by simpa using now) h
        have same : i + 1 + (n : Int) - 1 = i + ((n + 1 : Nat) : Int) - 1 := by omega
        rw [same] at all
        exact all

/-- **What is asked of a round is asked where the kept ones hold (SPEC
§7.46.16).** So a round that is reached, after any number of rounds that did not
return, begins with all of `left`, and what is proved of a round from them alone
holds of each. -/
theorem rounds_begin {ι : Type} (round : List Value → Int → Except Failure Flow)
    (inv : ι → Int → List Value → Prop) (left : ι → Prop) (asked : Int → List Value → Prop)
    (keeps : ∀ lets i after, (∀ k, left k → inv k (i - 1) lets) →
      round lets i = .ok (.next after) → ∀ k, left k → inv k i after)
    (proved : ∀ lets i, (∀ k, left k → inv k (i - 1) lets) → asked i lets)
    (n : Nat) (i : Int) (lets mid : List Value) (before : ∀ k, left k → inv k (i - 1) lets)
    (h : iterate round n i lets = .ok (.next mid)) : asked (i + n) mid :=
  proved mid (i + n) (rounds_keep round inv left keeps n i lets mid before h)

/-- **Guesses proved in two turns (SPEC §7.46.16).** What the first turn proved
is assumed in the second and not proved again: it needs nothing of the second. -/
theorem rounds_keep_more {ι : Type} (round : List Value → Int → Except Failure Flow)
    (inv : ι → Int → List Value → Prop) (first more : ι → Prop)
    (keeps : ∀ lets i after, (∀ k, first k → inv k (i - 1) lets) →
      round lets i = .ok (.next after) → ∀ k, first k → inv k i after)
    (also : ∀ lets i after, (∀ k, first k ∨ more k → inv k (i - 1) lets) →
      round lets i = .ok (.next after) → ∀ k, more k → inv k i after)
    (n : Nat) (i : Int) (lets after : List Value)
    (before : ∀ k, first k ∨ more k → inv k (i - 1) lets)
    (h : iterate round n i lets = .ok (.next after)) :
    ∀ k, first k ∨ more k → inv k (i + n - 1) after := by
  refine rounds_keep round inv (fun k => first k ∨ more k) ?_ n i lets after before h
  intro lets i after now hr k hk
  cases hk with
  | inl hk => exact keeps lets i after (fun k hk => now k (.inl hk)) hr k hk
  | inr hk => exact also lets i after now hr k hk

/-- Bodies run one after another, as the actions called in a row. -/
def inTurn : List (List Value → Except Failure Flow) → List Value → Except Failure Flow
  | [], lets => .ok (.next lets)
  | body :: more, lets => do
    match ← body lets with
    | .returned v => return .returned v
    | .next lets => inTurn more lets

/-- **A called action keeps what it keeps on its own (SPEC §7.13.5).** `inv k`
are the invariants of the aggregate, and each of `bodies` is a called action:
proved on its own, it leaves all of them holding whenever all of them hold as it
begins. Then they hold after any number of calls in a row, when they hold
before the first one, and nothing about the bodies is proved again. That all of
them hold at the start is asked (`all k`): a call made with one of them broken
says nothing, and is proved from its body. The second part of each body is what
its own proof takes to hold of what it is given: that the entities among its
arguments keep their invariants, and its `requires`. That is asked of every
call. -/
theorem calls_keep {ι : Type} (inv : ι → List Value → Prop) :
    ∀ (bodies : List ((List Value → Except Failure Flow) × (List Value → Prop)))
      (lets after : List Value),
      (∀ body ∈ bodies, ∀ lets after, (∀ k, inv k lets) → body.2 lets →
        body.1 lets = .ok (.next after) → ∀ k, inv k after) →
      (∀ body ∈ bodies, ∀ lets, (∀ k, inv k lets) → body.2 lets) →
      (∀ k, inv k lets) → inTurn (bodies.map (·.1)) lets = .ok (.next after) →
      ∀ k, inv k after := by
  intro bodies
  induction bodies with
  | nil =>
    intro lets after _ _ before h
    simp only [List.map_nil, inTurn] at h
    cases h
    exact before
  | cons body more ih =>
    intro lets after own given before h
    simp only [List.map_cons, inTurn, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i flow hr
      cases flow with
      | returned v => simp [pure, Except.pure] at h
      | next mid =>
        exact ih mid after (fun b hb => own b (List.mem_cons_of_mem _ hb))
          (fun b hb => given b (List.mem_cons_of_mem _ hb))
          (own body List.mem_cons_self lets mid before (given body List.mem_cons_self lets before) hr) h

/-- Each `if` of a row, or `when`, with what follows it up to the next, is proved on its own: from what
is known where it begins it leaves what is known where it ends (SPEC §7.19.8). -/
def settledEach (known : List Value → Prop) :
    List ((List Value → Except Failure Flow) × (List Value → Prop)) → Prop
  | [] => True
  | one :: more =>
    (∀ lets after, known lets → one.1 lets = .ok (.next after) → one.2 after) ∧
      settledEach one.2 more

/-- What is known at the end of a row: what is where the last of it ends. -/
def knownAfter (known : List Value → Prop) :
    List ((List Value → Except Failure Flow) × (List Value → Prop)) → List Value → Prop
  | [] => known
  | one :: more => knownAfter one.2 more

/-- **A row of `if`s is settled one at a time (SPEC §7.19.8).** What is known where a row ends holds of
every run through it, whatever each `if` did, when each was proved on its own: nothing is proved of two of
them together. What is known where one ends may be less than what is so there, and never more, since the
next proof starts from it alone. -/
theorem row_keeps :
    ∀ (row : List ((List Value → Except Failure Flow) × (List Value → Prop)))
      (known : List Value → Prop) (lets after : List Value),
      settledEach known row → known lets → inTurn (row.map (·.1)) lets = .ok (.next after) →
      knownAfter known row after := by
  intro row
  induction row with
  | nil =>
    intro known lets after _ before h
    simp only [List.map_nil, inTurn] at h
    cases h
    exact before
  | cons one more ih =>
    intro known lets after each before h
    simp only [List.map_cons, inTurn, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i flow hr
      cases flow with
      | returned v => simp [pure, Except.pure] at h
      | next mid => exact ih one.2 mid after each.2 (each.1 lets mid before hr) h

/-- A let is read back from its slot. -/
theorem slot_read (lets : List Value) (k : Nat) (v : Value) : (setSlot lets k v)[k]? = some v := by
  unfold setSlot
  split
  · rename_i h; simp [h]
  · rename_i h
    have : lets.length ≤ k := Nat.le_of_not_lt h
    simp [List.getElem?_append, this]

/-- `remainder(a, b)` for `b > 0` is the `r` with `0 <= r < b` such that
`a - r` is a multiple of `b` (SPEC §7.26.7): it is between 0 and `b`, ... -/
theorem remainder_bounds (a b : Int) (hb : 0 < b) :
    0 ≤ remainder a b ∧ remainder a b < b :=
  ⟨Int.emod_nonneg a (by omega), Int.emod_lt_of_pos a hb⟩

/-- ... `a - remainder(a, b)` is a multiple of `b`, ... -/
theorem remainder_dvd (a b : Int) : b ∣ a - remainder a b := by
  unfold remainder
  exact ⟨a / b, by rw [Int.emod_def]; omega⟩

/-- ... and it is the only such number. -/
theorem remainder_unique (a b r : Int) (h0 : 0 ≤ r) (hb : r < b) (hd : b ∣ a - r) :
    r = remainder a b := by
  obtain ⟨q, hq⟩ := hd
  unfold remainder
  have : a = r + b * q := by omega
  rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 hb]

/-- So `remainder` never leaves the range of `Int` for a divisor in it: it
never fails with `Overflow`. -/
theorem remainder_inRange (a b : Int) (hb : 0 < b) (hr : inRange b = true) :
    inRange (remainder a b) = true := by
  have := remainder_bounds a b hb
  simp [inRange] at hr ⊢
  omega

/-- `is none` of an option that holds a value is false, and `held` gives
that value (SPEC §7.27.4): after the test, the name is what it holds. -/
theorem isNone_some (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (e : Expr) (v : Value) (h : eval call params lets e = .ok (.some v)) :
    eval call params lets (.isNone e) = .ok (.bool false) ∧
      eval call params lets (.held e) = .ok v := by
  simp [eval, h, bind, Except.bind, pure, Except.pure]

/-- A case where its choice is expected becomes the choice holding it, and
a `when` (`CaseOf`) reads it back (SPEC §7.29.4, §7.29.5). -/
theorem caseOf_case (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (e : Expr) (i : Nat) (choice name : Name) (v : Value) (h : eval call params lets e = .ok v) :
    eval call params lets (.caseOf i (.inCase choice i name e)) = .ok v := by
  simp [eval, h, bind, Except.bind, pure, Except.pure]

theorem isNone_none (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (e : Expr) (h : eval call params lets e = .ok .none) :
    eval call params lets (.isNone e) = .ok (.bool true) := by
  simp [eval, h, bind, Except.bind, pure, Except.pure]

/-- `toInt` of a text that `isInt` holds of gives the number the text
says, so a call the prover allowed (its `requires`) never gets stuck. -/
theorem toInt_guarded (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (e : Expr) (s : String) (h : eval call params lets e = .ok (.text s))
    (hi : eval call params lets (.isInt e) = .ok (.bool true)) :
    eval call params lets (.toInt e) = .ok (.int (Entia.Text.toInt s.toList)) := by
  simp [eval, h, bind, Except.bind, pure, Except.pure] at hi ⊢
  rw [Entia.Text.toInt_of_isInt _ hi]

/-- A name of type `Int` inside a text is written in decimal (SPEC
§7.30.3), the text that `toInt` reads back as the same number
(`Entia.Text.readInt_decimal`). -/
theorem join_int (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (e : Expr) (n : Int) (h : eval call params lets e = .ok (.int n)) :
    eval call params lets (.join [e]) = .ok (.text (String.mk (Entia.Text.decimal n))) := by
  simp [eval, evalAll, h, joinTexts, partText, bind, Except.bind, pure, Except.pure]

/-- The parts of a text with names inside, one after the other (SPEC
§7.30.3): the sentence of examples/guess. -/
theorem join_guesses (call : Nat → List Value → Except Failure Value) (lets : List Value) :
    eval call [.int 7, .bool false] lets
        (.join [.text "It took ", .param 0, .text " guesses, ", .param 1, .text "."]) =
      .ok (.text "It took 7 guesses, false.") := by
  simp only [eval, evalAll, joinTexts, partText, bind, Except.bind, pure, Except.pure,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  rfl

/-- A call nested deeper than the depth allowed fails with `TooDeep`. -/
theorem call_too_deep (fns : List RFunction) (i : Nat) (args : List Value) :
    callFn fns 0 i args = (.error tooDeep : Except Failure Value) := rfl


/-! ## Choices (SPEC §7.29) -/

/-- Running `a`, then `rest` when `a` did not return. -/
def seqRun (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (a rest : Block) : Except Failure Flow := do
  match ← evalBlock call params lets a with
  | .returned v => return .returned v
  | .next lets => evalBlock call params lets rest

theorem seqRun_done (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (a rest : Block) :
    (do
      match ← seqRun call params lets a .done with
      | .returned v => return .returned v
      | .next lets => evalBlock call params lets rest : Except Failure Flow) =
      seqRun call params lets a rest := by
  unfold seqRun
  cases h : evalBlock call params lets a with
  | error f => simp [bind, Except.bind]
  | ok flow =>
    cases flow <;> simp [bind, Except.bind, pure, Except.pure, evalBlock]

theorem matchS_go (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (e : Expr) (name : Name) (v : Value) :
    ∀ (arms : List Block) (i j : Nat) (rest : Block),
      eval call params lets e = .ok (.case name (i + j) v) → (hj : j < arms.length) →
      evalBlock call params lets (matchS.go e i arms rest) =
        seqRun call params lets (arms[j]'hj) rest := by
  intro arms
  induction arms with
  | nil => intro i j rest _ hj; simp at hj
  | cons a more ih =>
    intro i j rest h hj
    cases more with
    | nil =>
      have : j = 0 := by simp at hj; omega
      subst this
      simp [matchS.go, evalBlock, eval, seqRun, bind, Except.bind, pure, Except.pure] <;> rfl
    | cons b more' =>
      cases j with
      | zero =>
        simp [matchS.go, evalBlock, eval, h, seqRun, bind, Except.bind, pure, Except.pure] <;> rfl
      | succ j =>
        have h' : eval call params lets e = .ok (.case name ((i + 1) + j) v) := by
          rw [h]; congr 2; omega
        have hj' : j < (b :: more').length := by simp at hj ⊢; omega
        have step := ih (i + 1) j .done h' hj'
        have hne : (i + (j + 1) == i) = false := by simp
        simp only [matchS.go, evalBlock]
        simp only [eval, h, bind, Except.bind, pure, Except.pure, hne]
        rw [← seqRun_done]
        simp only [bind, Except.bind, pure, Except.pure] at step ⊢
        rw [step]
        rfl

/-- **Exhaustive match** (SPEC §7.29.5): on a choice that holds its case
`k`, `Match` runs the block of case `k` and then what follows it. The
checker gives one block per case, so `k` is below their number. -/
theorem match_case (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (e : Expr) (arms : List Block) (rest : Block) (name : Name) (k : Nat) (v : Value)
    (h : eval call params lets e = .ok (.case name k v)) (hk : k < arms.length) :
    evalBlock call params lets (matchS e arms rest) = seqRun call params lets (arms[k]'hk) rest :=
  matchS_go call params lets e name v arms 0 k rest (by rw [h, Nat.zero_add]) hk

end Entia.Run
