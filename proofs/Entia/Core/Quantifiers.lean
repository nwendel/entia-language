import Entia.Core.Expr
import Entia.Core.Tags

/-!
# `all` and `any` of `standard` mean the model checker's quantifiers

The model checker reads `lines |> all(lambda line => line.d is S)` and
`any` as the quantifiers of SPEC §7.14.5 (`LExpr.all` / `LExpr.any`,
`LExpr.evalT`) instead of running `standard`'s Entia bodies (flagged
compiler knowledge, SPEC §7.7). This file proves that reading right: the
run form the compiler makes from `standard`'s

```
function all<Item: Type>(items: List<Item>, test: function(Item): Bool): Bool {
    for each position in 0 to count(items) - 1 {
        if not test(items |> at(position)) {
            return false
        }
    }
    return true
}
```

(`allBody`; `any` is `anyBody`, with `if test(...) { return true }` and
`return false`) gives `List.all` / `List.any` of the test over the items
(`all_body`, `any_body`), and so, when the test reads one dimension of an
entity, exactly what `LExpr.evalT` gives for `.all` / `.any`
(`all_body_evalT`, `any_body_evalT`). The reference executor checks that
every instance of `all` / `any` in a program has this body (`Main.lean`,
`quantifierBodyOk`), so the theorem is about the code that runs.

A lambda is given to an instance as a function of the program (SPEC
§7.39): the instance calls function `f` with the item first and then the
values `caps` it was given for the lambda's captured names.
-/

namespace Entia.Run
open Entia.Core

/-- The test in an instance: `f(items |> at(position), captures...)`. -/
def itemTest (f : Nat) (caps : List Expr) : Expr :=
  .call f (.itemAt (.param 0) (.letVal 0) :: caps)

/-- A loop over the positions of the list in parameter 0 that returns `r`
as soon as `c` is true and `!r` after the last round. -/
def scanBody (c : Expr) (r : Bool) : Block :=
  .loop 0 (.int 0) (.arith .sub false (.count (.param 0)) (.int 1))
    (.ifS c (.ret (.bool r)) .done .done) (.ret (.bool (!r)))

/-- The body of `standard`'s `all` as the compiler writes it. -/
def allBody (f : Nat) (caps : List Expr) : Block := scanBody (.not (itemTest f caps)) false

/-- The body of `standard`'s `any` as the compiler writes it. -/
def anyBody (f : Nat) (caps : List Expr) : Block := scanBody (itemTest f caps) true

section
variable (call : Nat → List Value → Except Failure Value) (params : List Value)
variable {α : Type}

/-- The rounds from position `j` on: the loop returns `r` when `p`
holds of some item from `j` on, and otherwise ends without returning. -/
theorem scan_rounds (xs : List α) (p : α → Bool) (c : Expr) (r : Bool)
    (hc : ∀ (lets : List Value) (j : Nat) (h : j < xs.length),
      lets[0]? = some (.int j) → eval call params lets c = .ok (.bool (p xs[j]))) :
    ∀ (m j : Nat) (lets : List Value), j + m = xs.length →
      ∃ l, iterate (fun lets i => evalBlock call params (setSlot lets 0 (.int i))
          (.ifS c (.ret (.bool r)) .done .done)) m (j : Int) lets =
        if (xs.drop j).any p then .ok (.returned (.bool r)) else .ok (.next l) := by
  intro m
  induction m with
  | zero =>
    intro j lets hj
    refine ⟨lets, ?_⟩
    have : xs.drop j = [] := List.drop_eq_nil_of_le (by omega)
    simp [iterate, this]
  | succ m ih =>
    intro j lets hj
    have hjl : j < xs.length := by omega
    have hread : (setSlot lets 0 (.int (j : Int)))[0]? = some (.int (j : Int)) :=
      slot_read lets 0 _
    have hcj := hc _ j hjl (by simpa using hread)
    have hdrop : xs.drop j = xs[j] :: xs.drop (j + 1) := List.drop_eq_getElem_cons hjl
    cases hp : p xs[j] with
    | true =>
      refine ⟨lets, ?_⟩
      have hround : evalBlock call params (setSlot lets 0 (.int (j : Int)))
          (.ifS c (.ret (.bool r)) .done .done) = .ok (.returned (.bool r)) :=
        if_true call params _ c _ _ _ _ (by rw [hcj, hp])
          (by simp [evalBlock, eval, pure, Except.pure, bind, Except.bind])
      rw [loop_returns _ m _ lets _ hround]
      rw [if_pos (by simp only [hdrop, List.any_cons, hp, Bool.true_or])]
    | false =>
      have hround : evalBlock call params (setSlot lets 0 (.int (j : Int)))
          (.ifS c (.ret (.bool r)) .done .done) =
          .ok (.next (setSlot lets 0 (.int (j : Int)))) := by
        rw [if_skipped call params _ c _ _ (by rw [hcj, hp])]
        simp [evalBlock]
      obtain ⟨l, hl⟩ := ih (j + 1) (setSlot lets 0 (.int (j : Int))) (by omega)
      refine ⟨l, ?_⟩
      rw [loop_round _ m _ lets _ hround]
      have : ((j : Int) + 1) = ((j + 1 : Nat) : Int) := by omega
      rw [this, hl]
      simp only [hdrop, List.any_cons, hp, Bool.false_or]

/-- The whole loop over the list `xs.map enc` in parameter 0: `r` when `p`
holds of some item, `!r` otherwise. The last position, `count - 1`, is an
`Int` of the run (it is, for every list a run can hold). -/
theorem scan_body (xs : List α) (enc : α → Value) (more : List Value) (p : α → Bool)
    (c : Expr) (r : Bool) (hlen : xs.length ≤ 9223372036854775807)
    (hc : ∀ (lets : List Value) (j : Nat) (h : j < xs.length),
      lets[0]? = some (.int j) →
        eval call (.list (xs.map enc) :: more) lets c = .ok (.bool (p xs[j]))) :
    evalBlock call (.list (xs.map enc) :: more) [] (scanBody c r) =
      .ok (.returned (.bool (if xs.any p then r else !r))) := by
  obtain ⟨l, hl⟩ := scan_rounds call (.list (xs.map enc) :: more) xs p c r hc xs.length 0 []
    (by omega)
  have h1 : ((0 : Nat) : Int) = 0 := by omega
  rw [h1, List.drop_zero] at hl
  unfold scanBody
  rw [evalBlock]
  have hsub : intArith .sub ((xs.map enc).length : Int) 1 =
      .ok (((xs.map enc).length : Int) - 1) := by
    simp only [intArith, checked, inRange, ArithOp.apply, List.length_map]
    rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
  have hn : (((xs.map enc).length : Int) - 1 - 0 + 1).toNat = xs.length := by simp
  simp only [eval, List.getElem?_cons_zero, bind, Except.bind, pure, Except.pure, hsub, hn]
  rw [hl]
  cases xs.any p <;> simp [evalBlock, eval, pure, Except.pure, bind, Except.bind]

/-- The test an instance makes reads the item at the round's position. -/
theorem itemTest_eval (xs : List α) (enc : α → Value) (more : List Value) (f : Nat)
    (caps : List Expr) (cv : List Value) (t : α → Bool)
    (hcaps : ∀ lets, evalAll call (.list (xs.map enc) :: more) lets caps = .ok cv)
    (hcall : ∀ x ∈ xs, call f (enc x :: cv) = .ok (.bool (t x)))
    (lets : List Value) (j : Nat) (h : j < xs.length) (hl : lets[0]? = some (.int j)) :
    eval call (.list (xs.map enc) :: more) lets (itemTest f caps) = .ok (.bool (t xs[j])) := by
  have hle : (0 : Int) ≤ (j : Int) := by omega
  simp [itemTest, eval, evalAll, hl, hle, h, hcaps, bind, Except.bind, pure, Except.pure,
    hcall xs[j] (List.getElem_mem h)]

/-- `standard`'s `all` gives `List.all` of the lambda over the items. -/
theorem all_body (xs : List α) (enc : α → Value) (more : List Value) (f : Nat)
    (caps : List Expr) (cv : List Value) (t : α → Bool)
    (hcaps : ∀ lets, evalAll call (.list (xs.map enc) :: more) lets caps = .ok cv)
    (hcall : ∀ x ∈ xs, call f (enc x :: cv) = .ok (.bool (t x)))
    (hlen : xs.length ≤ 9223372036854775807) :
    evalBlock call (.list (xs.map enc) :: more) [] (allBody f caps) =
      .ok (.returned (.bool (xs.all t))) := by
  have := scan_body call xs enc more (fun x => !t x) (.not (itemTest f caps)) false hlen (fun lets j h hl => by
    simp [eval, itemTest_eval call xs enc more f caps cv t hcaps hcall lets j h hl, bind,
      Except.bind, pure, Except.pure])
  rw [allBody, this]
  cases h : xs.all t <;> simp_all [List.any_eq, List.all_eq]

/-- `standard`'s `any` gives `List.any` of the lambda over the items. -/
theorem any_body (xs : List α) (enc : α → Value) (more : List Value) (f : Nat)
    (caps : List Expr) (cv : List Value) (t : α → Bool)
    (hcaps : ∀ lets, evalAll call (.list (xs.map enc) :: more) lets caps = .ok cv)
    (hcall : ∀ x ∈ xs, call f (enc x :: cv) = .ok (.bool (t x)))
    (hlen : xs.length ≤ 9223372036854775807) :
    evalBlock call (.list (xs.map enc) :: more) [] (anyBody f caps) =
      .ok (.returned (.bool (xs.any t))) := by
  rw [anyBody, scan_body call xs enc more t _ true hlen
    (itemTest_eval call xs enc more f caps cv t hcaps hcall)]
  cases xs.any t <;> rfl

/-- The model checker's `all`: when the instance gets the entities of
owned list `l` (each as the value `enc` gives it) and the lambda tests
dimension `d` against the states `ss`, `standard`'s `all` gives what
`LExpr.evalT` gives for `.all l d ss`. -/
theorem all_body_evalT (ts : TState) (line : Option (List Nat)) (l d : Nat) (ss : List Nat)
    (enc : List Nat → Value) (more : List Value) (f : Nat) (caps : List Expr) (cv : List Value)
    (hcaps : ∀ lets, evalAll call (.list ((ts.lists l).map enc) :: more) lets caps = .ok cv)
    (hcall : ∀ e ∈ ts.lists l, call f (enc e :: cv) = .ok (.bool (ss.contains (e.getD d 0))))
    (hlen : (ts.lists l).length ≤ 9223372036854775807) :
    evalBlock call (.list ((ts.lists l).map enc) :: more) [] (allBody f caps) =
      .ok (.returned (.bool ((LExpr.all l d ss).evalT ts line))) := by
  rw [all_body call (ts.lists l) enc more f caps cv _ hcaps hcall hlen]
  rfl

/-- The model checker's `any`, like `all_body_evalT`. -/
theorem any_body_evalT (ts : TState) (line : Option (List Nat)) (l d : Nat) (ss : List Nat)
    (enc : List Nat → Value) (more : List Value) (f : Nat) (caps : List Expr) (cv : List Value)
    (hcaps : ∀ lets, evalAll call (.list ((ts.lists l).map enc) :: more) lets caps = .ok cv)
    (hcall : ∀ e ∈ ts.lists l, call f (enc e :: cv) = .ok (.bool (ss.contains (e.getD d 0))))
    (hlen : (ts.lists l).length ≤ 9223372036854775807) :
    evalBlock call (.list ((ts.lists l).map enc) :: more) [] (anyBody f caps) =
      .ok (.returned (.bool ((LExpr.any l d ss).evalT ts line))) := by
  rw [any_body call (ts.lists l) enc more f caps cv _ hcaps hcall hlen]
  rfl

end

/-! ## The audit: an instance has this body -/

/-- What an instance gives the lambda after the item: its parameters
(the values of the lambda's captured names, SPEC §7.39). -/
def capOk : Expr → Bool
  | .param _ => true
  | _ => false

/-- Whether a block is `allBody f caps` for some `f` and `caps` that
`capOk` accepts. -/
def isAllBody : Block → Bool
  | .loop 0 (.int 0) (.arith .sub false (.count (.param 0)) (.int 1))
      (.ifS (.not (.call _ (.itemAt (.param 0) (.letVal 0) :: caps))) (.ret (.bool false)) .done .done)
      (.ret (.bool true)) => caps.all capOk
  | _ => false

/-- Whether a block is `anyBody f caps` for some `f` and `caps` that
`capOk` accepts. -/
def isAnyBody : Block → Bool
  | .loop 0 (.int 0) (.arith .sub false (.count (.param 0)) (.int 1))
      (.ifS (.call _ (.itemAt (.param 0) (.letVal 0) :: caps)) (.ret (.bool true)) .done .done)
      (.ret (.bool false)) => caps.all capOk
  | _ => false

theorem caps_fixed (call : Nat → List Value → Except Failure Value) (params : List Value) :
    ∀ (caps : List Expr), caps.all capOk = true →
      ∀ lets, evalAll call params lets caps = evalAll call params [] caps
  | [], _, _ => by simp [evalAll]
  | c :: rest, h, lets => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hc, hr⟩ := h
    cases c <;> simp [capOk] at hc
    simp [evalAll, eval, caps_fixed call params rest hr lets]

/-- What the audit buys: a function whose body `isAllBody` accepts gives
`List.all` of its lambda over the items. -/
theorem audited_all (call : Nat → List Value → Except Failure Value) (b : Block)
    (hb : isAllBody b = true) :
    ∃ f caps, b = allBody f caps ∧
      ∀ {α : Type} (xs : List α) (enc : α → Value) (more cv : List Value) (t : α → Bool),
        evalAll call (.list (xs.map enc) :: more) [] caps = .ok cv →
        (∀ x ∈ xs, call f (enc x :: cv) = .ok (.bool (t x))) →
        xs.length ≤ 9223372036854775807 →
        evalBlock call (.list (xs.map enc) :: more) [] b = .ok (.returned (.bool (xs.all t))) := by
  unfold isAllBody at hb
  split at hb
  · rename_i f caps
    refine ⟨f, caps, rfl, fun xs enc more cv t hcv hcall hlen => ?_⟩
    exact all_body call xs enc more f caps cv t
      (fun lets => by rw [caps_fixed call _ caps hb lets, hcv]) hcall hlen
  · simp at hb

/-- What the audit buys for `any`, like `audited_all`. -/
theorem audited_any (call : Nat → List Value → Except Failure Value) (b : Block)
    (hb : isAnyBody b = true) :
    ∃ f caps, b = anyBody f caps ∧
      ∀ {α : Type} (xs : List α) (enc : α → Value) (more cv : List Value) (t : α → Bool),
        evalAll call (.list (xs.map enc) :: more) [] caps = .ok cv →
        (∀ x ∈ xs, call f (enc x :: cv) = .ok (.bool (t x))) →
        xs.length ≤ 9223372036854775807 →
        evalBlock call (.list (xs.map enc) :: more) [] b = .ok (.returned (.bool (xs.any t))) := by
  unfold isAnyBody at hb
  split at hb
  · rename_i f caps
    refine ⟨f, caps, rfl, fun xs enc more cv t hcv hcall hlen => ?_⟩
    exact any_body call xs enc more f caps cv t
      (fun lets => by rw [caps_fixed call _ caps hb lets, hcv]) hcall hlen
  · simp at hb

end Entia.Run
