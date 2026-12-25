import Entia.Core.Body
import Entia.Core.Effects

/-!
# Aggregates and entities in a command (SPEC.md §7.16, §7.28.2, §7.54, §12.2)

There is one kind of command (PLAN.md, "one kind of command"): its body is
a block of `Entia.Run.Block`, run by `Entia.Effects.runCommand`, and its
statements about aggregates and entities (`AggStmt`) run here:

- `let x := e`, where `e` gives a new aggregate, such as
  `Order.create(args)`: the slot holds it. A constructor is a function like
  any other, whose call makes an aggregate wherever it is written
  (`Makes.made`, §12.4).
- `x.action(args)` runs the body of the action on the aggregate in `x`
  (§12.3, `runAction`); its result replaces it. After a deletion the
  aggregate is gone: the slot holds `none`
  (§12.2, §7.25.2).

An aggregate in a let slot is a `Value.entity` with the aggregate's name,
its fields and its dimensions, the shape of `AggVal`
(`AggVal.toValue`, `Value.toAgg` in `Body.lean`).

TRUSTED DEFINITIONS: `Owner`, `AggProgram`, `isNow` and `aggStep`.
They are the meaning of §12.2 for statements about aggregates and entities; review them like
spec text.
-/

namespace Entia.Run
open Entia.Core

/-- An aggregate or an entity of a program, with the bodies of its actions
and deletions. -/
structure Owner extends REntity where
  aggregate : Bool := false
  actions : List BodyAction := []
  deriving Inhabited

/-- What the statements about aggregates and entities read of the program. -/
abbrev AggProgram := List Owner

/-- The aggregate the run made with the number `made` is this one now, or gone
(§12.4). One that no constructor of the run gave has the number 0. -/
def isNow (made : Nat) (now : Option Value) : Keeping Unit := fun held =>
  .ok ((), if made = 0 then held else held.setIfInBounds (made - 1) now)

/-- One statement about aggregates or entities of a command, on its
parameters and let slots: the let slots after it, or its failure, which
ends the command (§12.2). Its arguments are worked out first, in order. -/
def aggStep (call : Nat → List Value → Keeping Value) (p : AggProgram) :
    AggStmt → List Value → List Value → Keeping (List Value)
  | .make k e, params, lets => do
    return setSlot lets k (← eval call params lets e)
  | .act k o x args, params, lets => do
    let vs ← args.mapM (eval call params lets)
    let r := p.getD o {}
    match (lets.getD k .none).toAgg with
    -- Ruled out by the checker: an action is called on a let that holds
    -- an aggregate (`E0240`, `E0244`).
    | none => stop stuck
    | some before =>
      match ← runAction call r.toREntity (r.actions.getD x {}) before vs with
      | some after =>
        isNow before.made (some (after.toValue r.name))
        return setSlot lets k (after.toValue r.name)
      | none =>
        isNow before.made none
        return setSlot lets k .none

/-- `fail_unchanged`, for one action (§7.15): an action that fails gives
the statement its failure and no let slots, so nothing it built is ever
seen. -/
theorem fail_unchanged_act (call : Nat → List Value → Keeping Value) (p : AggProgram)
    (k o x : Nat) (args : List Expr) (params lets : List Value) (vs : List Value)
    (before : AggVal) (f : Failure) (held held' : Held)
    (hargs : args.mapM (eval call params lets) held = .ok (vs, held'))
    (hk : (lets.getD k .none).toAgg = some before)
    (hf : runAction call (p.getD o {}).toREntity ((p.getD o {}).actions.getD x {}) before vs held' =
      .error f) :
    aggStep call p (.act k o x args) params lets held = .error f := by
  simp only [aggStep, hk, bind, StateT.bind, hargs, Except.bind, hf]

end Entia.Run

namespace Entia.Effects
open Entia.Core Entia.Run

/-- The statements about aggregates and entities as a command runs them:
they read and change only the let slots and what the run made, never what is
outside. -/
def aggRun (fns : List RFunction) (p : AggProgram) :
    AggStmt → List Value → List Value → ExceptT Failure (StateM World) (List Value) :=
  fun s params lets => lift worldConsole (aggStep (callFn fns (callDepth - 1)) p s params lets)

theorem aggRun_sound (fns : List RFunction) (p : AggProgram) :
    ∀ s ps ls, Sound [] (aggRun fns p s ps ls) :=
  fun _ _ _ => sound_lift [] _

/-- `fail_unchanged`, for a command (§12.2): when its body fails, the run
ends with that failure and nothing else: no aggregate is kept (the outcome
holds none) and no deferred write happens; the world is as the body left
it. -/
theorem fail_unchanged (fns : List RFunction) (p : AggProgram) (cmds : List Command)
    (c : Command) (args : List String) (values : List Value) (w w' : World) (f : Failure)
    (hb : boundary (callFn fns (callDepth - 1)) c.params args = .ok (values, []))
    (hf : (cmdBlock worldConsole (callFn fns (callDepth - 1))
        (cmdAt worldConsole (callFn fns (callDepth - 1)) (aggRun fns p) cmds cmds.length)
        (aggRun fns p) values [] c.body).run.run w = (.error f, w')) :
    (runCommand worldConsole fns (aggRun fns p) cmds c args).run w = (.failed f, w') := by
  unfold runCommand
  simp only [hb, bind, StateT.bind, StateT.run] at hf ⊢
  rw [hf]
  rfl

/-- **Effect soundness** of every command (SPEC §7.26.8), whatever it does
with aggregates and entities: every event of a run is of an effect its
`uses` block names, so a command without a `uses` block has none. -/
theorem run_effects_commands (fns : List RFunction) (p : AggProgram) (cmds : List Command)
    (c : Command) (args : List String) (hp : WellUsed cmds) (hc : c ∈ cmds) (w : World)
    (hw : w.later = []) :
    ∃ new, ((runCommand worldConsole fns (aggRun fns p) cmds c args).run w).2.events =
        w.events ++ new ∧ ∀ e ∈ new, e.effect ∈ c.uses :=
  run_effects fns (aggRun fns p) (aggRun_sound fns p) cmds c args hp hc w hw

/-! ## The result of a run (SPEC.md §12.4)

A run's result names every aggregate the run made, wherever its constructor
was called, and did not delete, in the order they were made and each as it is
now; none when the command did not end well. These are TRUSTED DEFINITIONS:
`resultOf` and `runResult`. -/

/-- The aggregates of a result (§12.4), each with its place among the
program's owners: those the run made and did not delete, in the order they
were made, when the run ended well; none otherwise. -/
def resultOf (p : AggProgram) : Outcome → Held → List (Nat × AggVal)
  | .ended, held => held.toList.filterMap fun now => do
    let v ← now
    let a ← v.toAgg
    return (← p.findIdx? fun o => o.aggregate && o.name == v.toEnt.name, a)
  | _, _ => []

/-- A run of a command and its result's aggregates (§12.4). -/
def runResult {m : Type → Type} [Monad m] (console : Console m) (fns : List RFunction)
    (p : AggProgram)
    (agg : AggStmt → List Value → List Value → ExceptT Failure m (List Value))
    (cmds : List Command) (c : Command) (args : List String) :
    m (Outcome × List (Nat × AggVal)) := do
  console.hold #[]
  let outcome ← runCommand console fns agg cmds c args
  return (outcome, resultOf p outcome (← console.held))

/-- **A run that does not end well keeps no aggregate** (§12.2, §12.4):
whatever the command made before it failed, the result names none. -/
theorem result_unchanged {m : Type → Type} [Monad m] [LawfulMonad m] (console : Console m)
    (fns : List RFunction) (p : AggProgram)
    (agg : AggStmt → List Value → List Value → ExceptT Failure m (List Value))
    (cmds : List Command) (c : Command) (args : List String) :
    (fun r : Outcome × List (Nat × AggVal) =>
      match r.1 with | .ended => True | _ => r.2 = []) <$>
        runResult console fns p agg cmds c args =
      (fun _ => True) <$> runResult console fns p agg cmds c args := by
  simp only [runResult, map_bind, map_pure]
  congr 1
  funext _
  congr 1
  funext o
  cases o <;> simp [resultOf]

/-- `fail_unchanged` for the result (§12.2): when the body of a command
fails, its result names no aggregate. -/
theorem resultOf_failed (p : AggProgram) (f : Failure) (held : Held) :
    resultOf p (.failed f) held = [] := rfl

end Entia.Effects
