import Entia.Core.Eval

/-!
# `when` on an enumeration (SPEC.md §7.53.5, N8)

An enumeration is a refinement whose one rule, `isCase`, says that the
value is one of its cases' literals (§7.53.2). Nothing new runs: the
checker writes `when answer { is AuditOption.never { ... } ... }` as `if`s
that compare the value with the cases' values, in the order the blocks are
written, the last block as the `else` (`whenChain`). This file proves that
those `if`s run the block of the case the value is, when the cases' values
differ (`E0297`, §7.53.1) and the value is one of them (its rule `isCase`,
proved where the value is made or checked at the boundary, §7.53.2):

* a value equal to the case of a block before the last runs that block
  (`when_picks_arm`);
* a value equal to none of them runs the last block (`when_picks_last`);
* together: whichever case the value is, its block runs
  (`when_picks_case`).
-/

namespace Entia.Run
open Entia.Core

/-- The literal of a case of an enumeration (§7.53.1): a text or a whole
number. -/
inductive CaseValue where
  | text (s : String)
  | int (n : Int)
  deriving DecidableEq

/-- The literal as an expression of the run form. -/
def CaseValue.expr : CaseValue → Expr
  | .text s => .text s
  | .int n => .int n

/-- The value the literal is. -/
def CaseValue.value : CaseValue → Value
  | .text s => .text s
  | .int n => .int n

/-- The `if`s the checker writes for a `when` on an enumeration (§7.53.5):
each block but the last behind the comparison of `subject` with its case's
value, the last block the `else` of the one before it. -/
def whenChain (subject : Expr) : List (CaseValue × Block) → Block → Block
  | [], last => last
  | (c, b) :: arms, last => .ifS (.equal subject c.expr) b (whenChain subject arms last) .done

theorem CaseValue.eval_expr (call : Nat → List Value → Except Failure Value)
    (params lets : List Value) (c : CaseValue) :
    eval call params lets c.expr = .ok c.value := by
  cases c <;> simp [CaseValue.expr, CaseValue.value, eval, pure, Except.pure]

/-- Two literals are equal values exactly when they are the same literal. -/
theorem CaseValue.eq_value (a b : CaseValue) : Value.eq a.value b.value = decide (a = b) := by
  cases a <;> cases b <;> simp [CaseValue.value, Value.eq, Value.eqBy] <;>
    exact Bool.eq_iff_iff.mpr (by simp)

/-- A block followed by nothing runs as the block. -/
theorem then_done (call : Nat → List Value → Except Failure Value) (params : List Value)
    (x : Except Failure Flow) :
    (do
      match ← x with
      | .returned v => return Flow.returned v
      | .next lets => evalBlock call params lets .done) = x := by
  cases x with
  | error e => rfl
  | ok f => cases f <;> rfl

/-- The comparison of the subject with a case. -/
theorem eval_compare (call : Nat → List Value → Except Failure Value)
    (params lets : List Value) (subject : Expr) (v c : CaseValue)
    (hs : eval call params lets subject = .ok v.value) :
    eval call params lets (.equal subject c.expr) = .ok (.bool (decide (v = c))) := by
  simp only [eval, hs, CaseValue.eval_expr, bind, Except.bind, pure, Except.pure,
    CaseValue.eq_value]

/-- A value that is none of the cases before the last runs the last
block. -/
theorem when_picks_last (call : Nat → List Value → Except Failure Value)
    (params lets : List Value) (subject : Expr) (v : CaseValue)
    (hs : eval call params lets subject = .ok v.value) (last : Block) :
    ∀ arms : List (CaseValue × Block), v ∉ arms.map Prod.fst →
      evalBlock call params lets (whenChain subject arms last)
        = evalBlock call params lets last
  | [], _ => rfl
  | (c, b) :: arms, hnot => by
    have hne : v ≠ c := by
      intro h
      exact hnot (by simp [h])
    have hrest : v ∉ arms.map Prod.fst := by
      intro h
      exact hnot (by simp only [List.map_cons, List.mem_cons]; exact Or.inr h)
    have ih := when_picks_last call params lets subject v hs last arms hrest
    have hc := eval_compare call params lets subject v c hs
    simp only [whenChain, evalBlock, hc, decide_eq_false hne, bind, Except.bind]
    rw [ih]
    exact then_done call params (evalBlock call params lets last)

/-- A value equal to the case of a block before the last runs that block,
when the cases' values differ. -/
theorem when_picks_arm (call : Nat → List Value → Except Failure Value)
    (params lets : List Value) (subject : Expr) (v : CaseValue)
    (hs : eval call params lets subject = .ok v.value) (last b : Block) :
    ∀ arms : List (CaseValue × Block), (arms.map Prod.fst).Nodup → (v, b) ∈ arms →
      evalBlock call params lets (whenChain subject arms last)
        = evalBlock call params lets b
  | [], _, hmem => by simp at hmem
  | (c, b') :: arms, hnd, hmem => by
    have hc := eval_compare call params lets subject v c hs
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp only [whenChain, evalBlock, hc, decide_true, bind, Except.bind]
      exact then_done call params (evalBlock call params lets b)
    · have hne : v ≠ c := by
        intro hvc
        apply hnd.1
        rw [← hvc]
        exact List.mem_map.mpr ⟨(v, b), h, rfl⟩
      have ih := when_picks_arm call params lets subject v hs last b arms hnd.2 h
      simp only [whenChain, evalBlock, hc, decide_eq_false hne, bind, Except.bind]
      rw [ih]
      exact then_done call params (evalBlock call params lets b)

/-- `when` on an enumeration (§7.53.5): for cases whose values differ, a
value that is one of them (its rule `isCase`) runs the block of its case,
whether that block is the last one or not. -/
theorem when_picks_case (call : Nat → List Value → Except Failure Value)
    (params lets : List Value) (subject : Expr) (v : CaseValue)
    (hs : eval call params lets subject = .ok v.value)
    (arms : List (CaseValue × Block)) (lastValue : CaseValue) (last b : Block)
    (hnd : ((arms ++ [(lastValue, last)]).map Prod.fst).Nodup)
    (hmem : (v, b) ∈ arms ++ [(lastValue, last)]) :
    evalBlock call params lets (whenChain subject arms last)
      = evalBlock call params lets b := by
  simp only [List.map_append, List.map_cons, List.map_nil] at hnd
  have hnd' := List.nodup_append.mp hnd
  rcases List.mem_append.mp hmem with h | h
  · exact when_picks_arm call params lets subject v hs last b arms hnd'.1 h
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    apply when_picks_last call params lets subject v hs b arms
    intro hin
    exact hnd'.2.2 v hin v (List.mem_singleton_self v) rfl

end Entia.Run
