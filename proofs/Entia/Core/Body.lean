import Entia.Core.Expr

/-!
# An action as a body (SPEC.md §7.12.11, §12.3)

An action, a constructor and a deletion are functions whose body is the
body language of every function (`Block`): the aggregate is a value in a
let slot of its own, every change puts the changed aggregate there, and
what may refuse is a `check`. So the executor of an action is the
evaluator of functions, and what follows a change reads it.

An aggregate is a value like an entity: its fields and its dimensions
(`AggVal.toValue`), so an entity's expressions (`entityWith`,
`entityMove`, `entityState`) read and change it too.

TRUSTED DEFINITIONS: `AggVal.toValue`, `Value.toAgg`, `BodyAction`,
`runAction`. They are the meaning of §12.3; review them like spec text.
-/

namespace Entia.Run
open Entia.Core

/-- The aggregate as a value of type `name`. -/
def AggVal.toValue (name : Name) (a : AggVal) : Value := .entity name a.fields a.dims

/-- The aggregate a value is, if it is one. -/
def Value.toAgg : Value → Option AggVal
  | .entity _ fields dims => Option.some { fields, dims }
  | _ => Option.none

theorem toAgg_toValue (n : Name) (a : AggVal) : (a.toValue n).toAgg = some a := rfl

/-- A change action or a deletion as a body: parameter 0 is the aggregate
it is called on, the arguments follow, and it returns the aggregate after
it; a deletion returns the aggregate it was called on. -/
structure BodyAction where
  name : Name := ""
  delete : Bool := false
  body : Block := .done
  deriving Inhabited

/-- §12.3: runs an action on `a`. The result is the new aggregate, `none`
for a deletion, or the failure; `a` itself is never changed, so a failure
leaves the caller with it (§7.15). -/
def runAction (call : Nat → List Value → Except Failure Value) (r : RAggregate)
    (act : BodyAction) (a : AggVal) (args : List Value) : Except Failure (Option AggVal) := do
  let v ← runBody call ⟨act.name, act.body⟩ (a.toValue r.name :: args)
  if act.delete then return none
  match v.toAgg with
  | some after => finish r after
  -- Ruled out by the checker: the body returns its aggregate.
  | none => .error stuck

/-- An action that gives an aggregate gives what its body returns as a
function, so what is proved of the function is true of the action. -/
theorem runAction_ok {call : Nat → List Value → Except Failure Value} {r : RAggregate}
    {act : BodyAction} {a a' : AggVal} {args : List Value}
    (h : runAction call r act a args = .ok (some a')) :
    act.delete = false ∧ ∃ v, runBody call ⟨act.name, act.body⟩ (a.toValue r.name :: args) = .ok v ∧
      v.toAgg = some a' ∧ finish r a' = .ok (some a') := by
  unfold runAction at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i v hv
    split at h
    · cases h
    · rename_i hd
      split at h
      · rename_i after hafter
        have hr : after = a' := by
          have h' := h
          unfold finish at h'
          split at h'
          · cases h'
          · split at h'
            · cases h'
            · cases h'; rfl
        subst hr
        exact ⟨by simpa using hd, v, hv, hafter, h⟩
      · cases h

/-- A `check` whose conditions are all true is nothing. -/
theorem check_true (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (f : Name) (fields : List (Name × Expr)) (rules : List (Expr × List (Name × Expr)))
    (rest : Block) (h : ∀ c ∈ rules, eval call params lets c.1 = .ok (.bool true)) :
    evalBlock call params lets (.check f fields rules rest) = evalBlock call params lets rest := by
  have : brokenRules call params lets rules = .ok (true, []) := by
    induction rules with
    | nil => rfl
    | cons c cs ih =>
      obtain ⟨c, names⟩ := c
      simp [brokenRules, h _ (List.mem_cons_self), bind, Except.bind,
        ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
  simp [evalBlock, this, bind, Except.bind]

theorem brokenRules_true {call : Nat → List Value → Except Failure Value}
    {params lets : List Value} :
    ∀ {rules : List (Expr × List (Name × Expr))} {b : List (List (Name × Value))},
      brokenRules call params lets rules = .ok (true, b) →
      ∀ c ∈ rules, eval call params lets c.1 = .ok (.bool true)
  | [], _, _ => by simp
  | (c, names) :: rest, b, h => by
    simp only [brokenRules, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i v hv
      split at h
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hv
        · exact brokenRules_true h x hx
      · split at h
        · cases h
        · split at h
          · cases h
          · simp [pure, Except.pure] at h
      · cases h

/-- What runs after a `check` runs where its conditions are true. -/
theorem check_ok {call : Nat → List Value → Except Failure Value} {params lets : List Value}
    {f : Name} {fields : List (Name × Expr)} {rules : List (Expr × List (Name × Expr))}
    {rest : Block} {flow : Flow}
    (h : evalBlock call params lets (.check f fields rules rest) = .ok flow) :
    (∀ c ∈ rules, eval call params lets c.1 = .ok (.bool true)) ∧
      evalBlock call params lets rest = .ok flow := by
  simp only [evalBlock, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i v hv
    obtain ⟨b, l⟩ := v
    cases b with
    | true => exact ⟨brokenRules_true hv, h⟩
    | false =>
      simp only at h
      split at h <;> cases h

end Entia.Run
