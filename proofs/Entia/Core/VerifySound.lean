import Entia.Core.Verify

/-!
# Invariants that read data: a proved step means the invariant holds (SPEC.md §7.44.7)

`Entia.Verify` states, per constructor and per change action, a step. The
prover proves every step *valid* (`StepValid`): for all parameters, when
what the step requires and the rules before it are true, then after its
body either `ok` is false or the rules are true.

This file states what a valid step means and the lemmas the proofs share;
`Entia/Core/VerifyCreate.lean` and `Entia/Core/VerifyAction.lean` prove
that a valid step means what §7.44.2 promises: the invariants hold for the
aggregate the constructor makes (`create_sound`) and for the aggregate the
action leaves (`action_sound`), as the reference executor
(`Entia.Run.prepareCreate` and `Entia.Run.create`, `Entia.Run.execD`)
makes it.

The prover reads numbers as the integers themselves (§7.44.3). So
validity is stated for an evaluator `evalI` about which one thing is
assumed (`Agrees`): where the executor's `eval` gives a value, `evalI`
gives the same value, also with more parameters after the ones `eval`
read and with let slots that hold at least what `eval` read. An
evaluator on ideal integers is one: a run of `eval` that succeeded met
no overflow.

TRUSTED DEFINITIONS: `Agrees`, `runS`, `runSs`, `RuleTrue`, `StepValid`,
`RuleOn`. Not proved here: that the prover's formulas say `StepValid`
(the translation and the solver are trusted, §7.19.4).
-/

namespace Entia.Verify
open Entia.Core Entia.Run

/-- The evaluator the proofs are about gives what the run gives. -/
def Agrees (call : Nat → List Value → Except Failure Value)
    (evalI : List Value → List Value → Expr → Option Value) : Prop :=
  ∀ params lets e v more lets', eval call params lets e = .ok v →
    (∀ (k : Nat) (w : Value), lets[k]? = some w → lets'[k]? = some w) →
    evalI (params ++ more) lets' e = some v

section
variable (evalI : List Value → List Value → Expr → Option Value)

mutual
/-- A statement of a step: the let slots after it. -/
def runS (params : List Value) : List Value → SStmt → Option (List Value)
  | lets, .letS k e =>
    match evalI params lets e with
    | some v => some (setSlot lets k v)
    | none => none
  | lets, .ifS c thn els =>
    match evalI params lets c with
    | some (.bool true) => runSs params lets thn
    | some (.bool false) => runSs params lets els
    | _ => none

def runSs (params : List Value) : List Value → List SStmt → Option (List Value)
  | lets, [] => some lets
  | lets, s :: rest =>
    match runS params lets s with
    | some lets => runSs params lets rest
    | none => none
end

/-- The values of the arguments of a rule. -/
def argsI (params lets : List Value) : List Expr → Option (List Value)
  | [] => some []
  | e :: rest =>
    match evalI params lets e, argsI params lets rest with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- The rule is true of its arguments. -/
def RuleTrue (rules : List DataRule) (params lets : List Value) (g : RuleAt) : Prop :=
  ∃ args, argsI evalI params lets g.args = some args ∧
    evalI args [] (rules.getD g.rule default).expr = some (.bool true)

/-- What the prover proves of a step (§7.44.3, §11.3). `T i v` says that
`v` is a value parameter `i` may have: one of its type that keeps the
rules of its type. -/
def StepValid (T : Nat → Value → Prop) (rules : List DataRule) (step : PStep) : Prop :=
  ∀ params : List Value, (∀ i v, params[i]? = some v → T i v) →
    (∀ e, e ∈ step.requires → evalI params [] e = some (.bool true)) →
    (∀ h, h ∈ step.holds → RuleTrue evalI rules params [] h) →
    ∀ lets, runSs evalI params [] step.body = some lets →
      lets[step.ok]? = some (.bool true) →
      ∀ g, g ∈ step.goals → RuleTrue evalI rules params lets g

/-- The invariant holds for the aggregate (§7.44.2). -/
def RuleOn (r : RAggregate) (rule : DataRule) (a : AggVal) : Prop :=
  evalI (a.fields ++ rule.tests.map fun t => Value.bool (evalOn r a none t)) [] rule.expr =
    some (.bool true)

end

/-! ## Tests of states as expressions -/

section
variable (call : Nat → List Value → Except Failure Value)

theorem natCast_beq (a b : Nat) : ((a : Int) == (b : Int)) = (a == b) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  exact Int.ofNat_inj

theorem isAny_fold (params lets : List Value) (x : Expr) (s : Nat)
    (hx : eval call params lets x = .ok (.int s)) :
    ∀ (rest : List Nat) (acc : Expr) (b : Bool), eval call params lets acc = .ok (.bool b) →
      eval call params lets (rest.foldl (fun acc (s' : Nat) => .or acc (.equal x (.int s'))) acc) =
        .ok (.bool (b || rest.contains s))
  | [], acc, b, h => by simpa using h
  | s' :: rest, acc, b, h => by
    have step : eval call params lets (.or acc (.equal x (.int s'))) =
        .ok (.bool (b || s == s')) := by
      cases b <;> simp [eval, h, hx, bind, Except.bind, pure, Except.pure, Value.eq, natCast_beq]
    have := isAny_fold params lets x s hx rest _ _ step
    simp only [List.foldl_cons, this, List.contains_cons, Bool.or_assoc]

theorem isAny_eval (params lets : List Value) (x : Expr) (s : Nat)
    (hx : eval call params lets x = .ok (.int s)) (ss : List Nat) :
    eval call params lets (isAny x ss) = .ok (.bool (ss.contains s)) := by
  cases ss with
  | nil => simp [isAny, eval]
  | cons s' rest =>
    have first : eval call params lets (.equal x (.int s')) = .ok (.bool (s == s')) := by
      simp [eval, hx, bind, Except.bind, pure, Except.pure, Value.eq, natCast_beq]
    simpa [isAny] using isAny_fold call params lets x s hx rest _ _ first

/-- A test of an entity's own states, as an expression, is the test. -/
theorem tagTest_eval (params lets : List Value) (dims : List DimVal) (tag : Nat → Expr)
    (htag : ∀ d, eval call params lets (tag d) = .ok (.int (stateOf dims d))) :
    ∀ p : TagExpr, eval call params lets (tagTest tag p) = .ok (.bool (p.eval (dims.map (·.1))))
  | .is d ss => by
    have : (dims.map (·.1)).getD d 0 = stateOf dims d := by
      simp only [stateOf, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases dims[d]? <;> rfl
    rw [tagTest, TagExpr.eval, this]
    exact isAny_eval call params lets (tag d) _ (htag d) ss
  | .not e => by
    simp [tagTest, eval, TagExpr.eval, tagTest_eval params lets dims tag htag e, bind, Except.bind,
      pure, Except.pure]
  | .and x y => by
    have h1 := tagTest_eval params lets dims tag htag x
    have h2 := tagTest_eval params lets dims tag htag y
    cases h3 : x.eval (dims.map (·.1)) <;> cases h4 : y.eval (dims.map (·.1)) <;>
      simp [tagTest, eval, TagExpr.eval, h1, h2, h3, h4, bind, Except.bind, pure, Except.pure]
  | .or x y => by
    have h1 := tagTest_eval params lets dims tag htag x
    have h2 := tagTest_eval params lets dims tag htag y
    cases h3 : x.eval (dims.map (·.1)) <;> cases h4 : y.eval (dims.map (·.1)) <;>
      simp [tagTest, eval, TagExpr.eval, h1, h2, h3, h4, bind, Except.bind, pure, Except.pure]
  | .lit b => by simp [tagTest, eval, TagExpr.eval]

/-- A test of the aggregate's own states, as an expression, is the test
(§7.7), when `tag d` is the state dimension `d` is in; its parts on data
(`.value k`, §7.7.1) are what the run fills in (`o`), when the expression
`value k` gives each. -/
theorem testExpr_fill (params lets : List Value) (r : RAggregate) (a : AggVal) (dims : Nat)
    (tag : Nat → Expr)
    (htag : ∀ d, d < dims → eval call params lets (tag d) = .ok (.int (stateOf a.dims d)))
    (value : Nat → Option Expr) (o : LExpr → Bool)
    (quant : LExpr → Option Expr)
    (hq : ∀ q x, quant q = some x → eval call params lets x = .ok (.bool (evalOn r a none q))) :
    ∀ (t : LExpr) (e : Expr),
      (∀ k x, LExpr.value k ∈ t.subs → value k = some x →
        eval call params lets x = .ok (.bool (o (.value k)))) →
      testExpr dims tag t value quant = some e →
      eval call params lets e = .ok (.bool (evalOn r a none (t.fill o)))
  | .is d ss, e, hv, h => by
    simp only [testExpr] at h
    split at h
    · rename_i hd
      simp only [Option.some.injEq] at h
      subst h
      simpa [evalOn, LExpr.fill] using isAny_eval call params lets (tag d) _ (htag d hd) ss
    · cases h
  | .not t, e, hv, h => by
    simp only [testExpr, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    simp [eval, testExpr_fill params lets r a dims tag htag value o quant hq t x (fun k x hk => hv k x (by simp [LExpr.subs, hk])) hx, evalOn, LExpr.fill,
      bind, Except.bind, pure, Except.pure]
  | .and t u, e, hv, h => by
    simp only [testExpr] at h
    split at h
    · rename_i x y hx hy
      simp only [Option.some.injEq] at h
      subst h
      have h1 := testExpr_fill params lets r a dims tag htag value o quant hq t x (fun k x hk => hv k x (by simp [LExpr.subs, hk])) hx
      have h2 := testExpr_fill params lets r a dims tag htag value o quant hq u y (fun k x hk => hv k x (by simp [LExpr.subs, hk])) hy
      cases h3 : evalOn r a none (t.fill o) <;> cases h4 : evalOn r a none (u.fill o) <;>
        simp [eval, h1, h2, h3, h4, evalOn, LExpr.fill, bind, Except.bind, pure, Except.pure]
    · cases h
  | .or t u, e, hv, h => by
    simp only [testExpr] at h
    split at h
    · rename_i x y hx hy
      simp only [Option.some.injEq] at h
      subst h
      have h1 := testExpr_fill params lets r a dims tag htag value o quant hq t x (fun k x hk => hv k x (by simp [LExpr.subs, hk])) hx
      have h2 := testExpr_fill params lets r a dims tag htag value o quant hq u y (fun k x hk => hv k x (by simp [LExpr.subs, hk])) hy
      cases h3 : evalOn r a none (t.fill o) <;> cases h4 : evalOn r a none (u.fill o) <;>
        simp [eval, h1, h2, h3, h4, evalOn, LExpr.fill, bind, Except.bind, pure, Except.pure]
    · cases h
  | .lit b, e, hv, h => by
    simp only [testExpr, Option.some.injEq] at h
    subst h
    simp [eval, evalOn, LExpr.fill]
  | .value k, e, hv, h => by
    simp only [testExpr] at h
    simpa [evalOn, LExpr.fill] using hv k e (by simp [LExpr.subs]) h
  | .all l d ss, e, _, h => by simpa [LExpr.fill] using hq _ e (by simpa [testExpr] using h)
  | .any l d ss, e, _, h => by simpa [LExpr.fill] using hq _ e (by simpa [testExpr] using h)
  | .each l p, e, _, h => by simpa [LExpr.fill] using hq _ e (by simpa [testExpr] using h)
  | .line _ _, e, hv, h => by simp [testExpr] at h
  | .sub _ _ _ _, e, hv, h => by simp [testExpr] at h
  | .data _ _, e, hv, h => by simp [testExpr] at h

/-- A test of the aggregate's own states, as an expression, is the test
(§7.7), when `tag d` is the state dimension `d` is in and `quant` gives
the tests over owned lists. -/
theorem testExpr_eval (params lets : List Value) (r : RAggregate) (a : AggVal) (dims : Nat)
    (tag : Nat → Expr)
    (htag : ∀ d, d < dims → eval call params lets (tag d) = .ok (.int (stateOf a.dims d)))
    (quant : LExpr → Option Expr)
    (hq : ∀ q x, quant q = some x → eval call params lets x = .ok (.bool (evalOn r a none q)))
    (t : LExpr) (e : Expr) (h : testExpr dims tag t (quant := quant) = some e) :
    eval call params lets e = .ok (.bool (evalOn r a none t)) := by
  have := testExpr_fill call params lets r a dims tag htag (fun _ => none) (fun _ => false)
    quant hq t e (fun _ _ _ h => by cases h) h
  rwa [evalOn_fill_false] at this

end

/-- Whether a test is one of the aggregate's own states does not depend
on how the states are read. -/
theorem testExpr_isSome (dims : Nat) (tag tag' : Nat → Expr) :
    ∀ t : LExpr, (testExpr dims tag t).isSome → (testExpr dims tag' t).isSome
  | .is d _, h => by
    simp only [testExpr] at h ⊢
    split at h
    · rename_i hd
      simp [hd]
    · cases h
  | .not t, h => by
    simp only [testExpr, Option.isSome_map] at h ⊢
    exact testExpr_isSome dims tag tag' t h
  | .and t u, h => by
    simp only [testExpr] at h ⊢
    split at h
    · rename_i x y hx hy
      have h1 := testExpr_isSome dims tag tag' t (by simp [hx])
      have h2 := testExpr_isSome dims tag tag' u (by simp [hy])
      obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp h1
      obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.mp h2
      simp [hx', hy']
    · cases h
  | .or t u, h => by
    simp only [testExpr] at h ⊢
    split at h
    · rename_i x y hx hy
      have h1 := testExpr_isSome dims tag tag' t (by simp [hx])
      have h2 := testExpr_isSome dims tag tag' u (by simp [hy])
      obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp h1
      obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.mp h2
      simp [hx', hy']
    · cases h
  | .lit _, _ => by simp [testExpr]
  | .all _ _ _, h => by simp [testExpr] at h
  | .any _ _ _, h => by simp [testExpr] at h
  | .each _ _, h => by simp [testExpr] at h
  | .line _ _, h => by simp [testExpr] at h

section
variable (call : Nat → List Value → Except Failure Value)
variable (evalI : List Value → List Value → Expr → Option Value)

/-- `Agrees` on the very parameters and let slots of the run. -/
theorem Agrees.same {call : Nat → List Value → Except Failure Value}
    {evalI : List Value → List Value → Expr → Option Value} (hI : Agrees call evalI)
    {params lets : List Value} {e : Expr} {v : Value}
    (h : eval call params lets e = .ok v) : evalI params lets e = some v := by
  have := hI params lets e v [] lets h (fun _ _ h => h)
  simpa using this

theorem argsI_map {α : Type} (hI : Agrees call evalI) (params lets : List Value)
    (f : α → Expr) (g : α → Value) :
    ∀ l : List α, (∀ x, x ∈ l → eval call params lets (f x) = .ok (g x)) →
      argsI evalI params lets (l.map f) = some (l.map g)
  | [], _ => rfl
  | x :: rest, h => by
    have h1 := hI.same (h x (by simp))
    have h2 := argsI_map hI params lets f g rest (fun y hy => h y (by simp [hy]))
    simp [argsI, h1, h2]

theorem argsI_append (params lets : List Value) :
    ∀ (es fs : List Expr) (vs ws : List Value), argsI evalI params lets es = some vs →
      argsI evalI params lets fs = some ws → argsI evalI params lets (es ++ fs) = some (vs ++ ws)
  | [], fs, vs, ws, h1, h2 => by
    simp only [argsI, Option.some.injEq] at h1
    subst h1
    simpa using h2
  | e :: es, fs, vs, ws, h1, h2 => by
    simp only [argsI] at h1
    split at h1
    · rename_i v vs' hv hvs
      simp only [Option.some.injEq] at h1
      subst h1
      have := argsI_append params lets es fs vs' ws hvs h2
      simp [argsI, hv, this]
    · cases h1

/-- The tests of a rule, as expressions, are the tests. -/
theorem tests_eval (hI : Agrees call evalI) (params lets : List Value) (r : RAggregate)
    (a : AggVal) (dims : Nat) (tag : Nat → Expr)
    (htag : ∀ d, d < dims → eval call params lets (tag d) = .ok (.int (stateOf a.dims d)))
    (tests : List LExpr)
    (hplain : tests.all (fun t => (testExpr dims (fun _ => .bool false) t).isSome) = true) :
    argsI evalI params lets (tests.map fun t => (testExpr dims tag t).getD (.bool false)) =
      some (tests.map fun t => Value.bool (evalOn r a none t)) := by
  apply argsI_map call evalI hI
  intro t ht
  have := testExpr_isSome dims _ tag t (List.all_eq_true.mp hplain t ht)
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp this
  simpa [he] using testExpr_eval call params lets r a dims tag htag _ (fun _ _ h => by cases h) t e he

/-- Rule `i` of the rules is among the rules at any place. -/
theorem rulesAt_mem (dims : Nat) (rules : List DataRule) (fields : List Expr) (tag : Nat → Expr)
    (rule : DataRule) (h : rule ∈ rules) :
    ∃ i, rules.getD i default = rule ∧
      ({ rule := i,
         args := fields ++ rule.tests.map fun t => (testExpr dims tag t).getD (.bool false) }
        : RuleAt) ∈ rulesAt dims rules fields tag := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  refine ⟨i, by simp [List.getD_eq_getElem?_getD, hi], ?_⟩
  simp only [rulesAt, List.mem_map]
  exact ⟨(rule, i), by simpa [List.mk_mem_zipIdx_iff_getElem?] using hi, rfl⟩

end

end Entia.Verify
