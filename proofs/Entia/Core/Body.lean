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
`runAction`, `runConstructor`. They are the meaning of §12.3; review them like spec text.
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
  /-- The types its let slots are declared with. The run asks nothing of
  them; the state checker reads them as what a place expects. -/
  lets : List Ty := []
  deriving Inhabited

/-- §12.3: runs an action on `a`. The result is the new aggregate, `none`
for a deletion, or the failure; `a` itself is never changed, so a failure
leaves the caller with it (§7.15). -/
def runAction (call : Nat → List Value → Except Failure Value) (r : REntity)
    (act : BodyAction) (a : AggVal) (args : List Value) : Except Failure (Option AggVal) := do
  let v ← runBody call ⟨act.name, act.body⟩ (a.toValue r.name :: args)
  if act.delete then return none
  match v.toAgg with
  | some after => return some (← finish r after)
  -- Ruled out by the checker: the body returns its aggregate.
  | none => .error stuck

/-- §12.2: runs a constructor: what its body returns. -/
def runConstructor (call : Nat → List Value → Except Failure Value) (r : REntity)
    (f : RFunction) (args : List Value) : Except Failure AggVal := do
  match (← runBody call f args).toAgg with
  | some made => finish r made
  -- Ruled out by the checker: the body returns its aggregate or entity.
  | none => .error stuck

theorem runConstructor_ok {call : Nat → List Value → Except Failure Value} {r : REntity}
    {f : RFunction} {a : AggVal} {args : List Value} (h : runConstructor call r f args = .ok a) :
    ∃ v, runBody call f args = .ok v ∧ v.toAgg = some a ∧ clash r a = none := by
  unfold runConstructor at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i v hv
    split at h
    · rename_i made hmade
      obtain ⟨rfl, hc⟩ := finish_ok h
      exact ⟨v, hv, hmade, hc⟩
    · cases h

/-- An action that gives an aggregate gives what its body returns as a
function, so what is proved of the function is true of the action. -/
theorem runAction_ok {call : Nat → List Value → Except Failure Value} {r : REntity}
    {act : BodyAction} {a a' : AggVal} {args : List Value}
    (h : runAction call r act a args = .ok (some a')) :
    act.delete = false ∧ ∃ v, runBody call ⟨act.name, act.body⟩ (a.toValue r.name :: args) = .ok v ∧
      v.toAgg = some a' ∧ clash r a' = none := by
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
        split at h
        · cases h
        · rename_i b hb
          obtain ⟨rfl, hc⟩ := finish_ok hb
          cases h
          exact ⟨by simpa using hd, v, hv, hafter, hc⟩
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

/-! ## Bodies run top to bottom (SPEC §7.12.11)

Checked when this file is built. The aggregate `Shelf` has the fields `a`
and `b`, a list `lines` of entities `Line { sku, count }` and a dimension
whose state 1 holds one value. Slot 0 is the aggregate as it is now. -/

namespace BodyExamples

def noCalls : Nat → List Value → Except Failure Value := fun _ _ => .error stuck

def line (sku count : Int) : Value := .entity "Line" [.int sku, .int count] []

def shelf : AggVal := ⟨[.int 1, .int 2, .list [line 7 1, line 8 2]], [(0, [])]⟩

/-- Runs statements on `shelf`, with the aggregate returned at the end. -/
def run (stmts : Block → Block) (args : List Value := []) : Except Failure (Option AggVal) :=
  runAction noCalls { (default : REntity) with name := "Shelf" }
    { name := "act", body := .letS 0 (.param 0) (stmts (.ret (.letVal 0))) } shelf args

def now (f : Nat) : Expr := .field (.letVal 0) f
def set (f : Nat) (e : Expr) (rest : Block) : Block :=
  .letS 0 (.entityWith (.letVal 0) [(f, e)]) rest

def number : Value → Int
  | .int n => n
  | _ => -1

def fieldsOf : Except Failure (Option AggVal) → Option (List Int)
  | .ok (some a) => some ((a.fields.take 2).map number)
  | _ => none

def countsOf : Except Failure (Option AggVal) → Option (List Int)
  | .ok (some a) => some ((a.fields.getD 2 .none).items.map fun v => number (v.toEnt.fields.getD 1 .none))
  | _ => none

def failureOf : Except Failure (Option AggVal) → Option Name
  | .error f => some f.name
  | _ => none

-- `a := b` then `b := a`: the second line reads the new `a`.
#guard fieldsOf (run fun r => set 0 (now 1) (set 1 (now 0) r)) == some [2, 2]
-- A swap keeps one of them in a `let`.
#guard fieldsOf (run fun r => .letS 1 (now 0) (set 0 (now 1) (set 1 (.letVal 1) r))) ==
  some [2, 1]
-- A field set twice: each line reads the one before it.
#guard fieldsOf (run fun r => set 0 (.arith .add false (now 0) (.int 1))
    (set 0 (.arith .add false (now 0) (.int 1)) r)) == some [3, 2]
-- A check that is false after a change fails, and nothing is given back.
#guard failureOf (run fun r => set 0 (.int 5)
    (.check "NotEnabled" [] [(.equal (now 0) (.int 1), [])] r)) == some "NotEnabled"
-- What reads the aggregate at the start (parameter 0) is not changed.
#guard fieldsOf (run fun r => set 0 (.int 5)
    (.check "NotEnabled" [] [(.equal (.field (.param 0) 0) (.int 1), [])] r)) ==
  some [5, 2]
-- A move carries its state's field, and the next line reads it.
#guard fieldsOf (run (fun r => .letS 0 (.entityMove (.letVal 0) 0 1 [.param 1])
    (set 0 (.stateField (.letVal 0) 0 1 0) r)) [.int 9]) == some [9, 2]
-- The fields of a state it is not in are never read.
#guard failureOf (run fun r => set 0 (.stateField (.letVal 0) 0 1 0) r) == some unproved.name

/-- `for each line in lines { line.count := line.count + a; a := line.count }`:
slot 1 is the position, slot 2 the line as it is now. -/
def carry (rest : Block) : Block :=
  let changed := Expr.entityWith (.letVal 2)
    [(1, .arith .add false (.field (.letVal 2) 1) (now 0))]
  .loop 1 (.int 0) (.arith .sub false (.count (now 2)) (.int 1))
    (.letS 2 (.itemAt (now 2) (.letVal 1))
      (.letS 2 changed
        (set 2 (.listUpdate (now 2) (.letVal 1) (.letVal 2))
          (set 0 (.field (.letVal 2) 1) .done)))) rest

-- A round of a loop sees what the rounds before it changed.
#guard fieldsOf (run carry) == some [4, 2]
#guard countsOf (run carry) == some [2, 4]

end BodyExamples

end Entia.Run
