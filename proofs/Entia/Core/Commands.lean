import Entia.Core.Body
import Entia.Core.Effects

/-!
# Aggregates and entities in a command (SPEC.md §7.16, §7.28.2, §7.54, §12.2)

There is one kind of command (PLAN.md, "one kind of command"): its body is
a block of `Entia.Run.Block`, run by `Entia.Effects.runCommand`, and its
statements about aggregates and entities (`AggStmt`) run here:

- `let x := e`, where `e` gives a new aggregate, such as
  `Order.create(args)`: the slot holds it, and the run's result shows it
  (§12.4). A constructor is a function like any other.
- `x.action(args)` runs the body of the action on the aggregate in `x`
  (§12.3, `runAction`); its result replaces it. After a deletion the
  aggregate is gone: the slot holds `none`
  (§12.2, §7.25.2).
- An aggregate that another name changed is dropped (§7.28.2): nothing reads
  its slot after that, and the result does not show it.

An aggregate in a let slot is a `Value.entity` with the aggregate's name,
its fields and its dimensions, the shape of `AggVal`
(`AggVal.toValue`, `Value.toAgg` in `Body.lean`).

TRUSTED DEFINITIONS: `Owner`, `AggProgram` and `aggStep`. They are the meaning
of §12.2 for statements about aggregates and entities; review them like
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

/-- One statement about aggregates or entities of a command, on its
parameters and let slots: the let slots after it, or its failure, which
ends the command (§12.2). Its arguments are worked out first, in order. -/
def aggStep (call : Nat → List Value → Except Failure Value) (p : AggProgram) :
    AggStmt → List Value → List Value → Except Failure (List Value)
  | .make k e, params, lets => do
    return setSlot lets k (← eval call params lets e)
  | .drop _, _, lets => return lets
  | .act k o x args, params, lets => do
    let vs ← args.mapM (eval call params lets)
    let r := p.getD o {}
    match (lets.getD k .none).toAgg with
    -- Ruled out by the checker: an action is called on a let that holds
    -- an aggregate (`E0240`, `E0244`).
    | none => .error stuck
    | some before =>
      match ← runAction call r.toREntity (r.actions.getD x {}) before vs with
      | some after => return setSlot lets k (after.toValue r.name)
      | none => return setSlot lets k .none

/-- `fail_unchanged`, for one action (§7.15): an action that fails gives
the statement its failure and no let slots, so nothing it built is ever
seen. -/
theorem fail_unchanged_act (call : Nat → List Value → Except Failure Value) (p : AggProgram)
    (k o x : Nat) (args : List Expr) (params lets : List Value) (vs : List Value)
    (before : AggVal) (f : Failure)
    (hargs : args.mapM (eval call params lets) = .ok vs)
    (hk : (lets.getD k .none).toAgg = some before)
    (hf : runAction call (p.getD o {}).toREntity ((p.getD o {}).actions.getD x {}) before vs =
      .error f) :
    aggStep call p (.act k o x args) params lets = .error f := by
  simp only [aggStep, hargs, hk, hf, bind, Except.bind]

end Entia.Run

namespace Entia.Effects
open Entia.Core Entia.Run

/-- The statements about aggregates and entities as a command runs them:
they read and change only the let slots, never the world. -/
def aggRun (fns : List RFunction) (p : AggProgram) :
    Bool → AggStmt → List Value → List Value → ExceptT Failure (StateM World) (List Value) :=
  fun _ s params lets => lift (aggStep (callFn fns (callDepth - 1)) p s params lets)

theorem aggRun_sound (fns : List RFunction) (p : AggProgram) :
    ∀ t s ps ls, Sound [] (aggRun fns p t s ps ls) :=
  fun _ _ _ _ => sound_lift [] _

/-- `fail_unchanged`, for a command (§12.2): when its body fails, the run
ends with that failure and nothing else: no aggregate is kept (the outcome
holds none) and no deferred write happens; the world is as the body left
it. -/
theorem fail_unchanged (fns : List RFunction) (p : AggProgram) (cmds : List Command)
    (c : Command) (args : List String) (values : List Value) (w w' : World) (f : Failure)
    (hb : boundary (callFn fns (callDepth - 1)) c.params args = .ok (values, []))
    (hf : (cmdBlock worldConsole (callFn fns (callDepth - 1))
        (cmdAt worldConsole (callFn fns (callDepth - 1)) (aggRun fns p) cmds cmds.length)
        (aggRun fns p true) values [] c.body).run.run w = (.error f, w')) :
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

A run's result names the aggregates the command that runs ends with: for
every let slot a new aggregate or an action of that command (not of a
command it calls) wrote, the aggregate the slot holds last, unless it was
deleted or dropped; none when the command did not end well. These are TRUSTED
DEFINITIONS: `Console.liftTop`, `AggStmt.slot`, `AggStmt.shown`, `tracked`, `resultOf` and
`runResult`. -/

/-- A console that runs under the slots the result keeps. -/
def Console.liftTop {m : Type → Type} [Monad m] (c : Console m) :
    Console (StateT (List Value) m) where
  write s := StateT.lift (c.write s)
  ask q := StateT.lift (c.ask q)
  later s := StateT.lift (c.later s)
  kept := StateT.lift c.kept
  forget n := StateT.lift (c.forget n)
  finish := StateT.lift c.finish

/-- The let slot a new aggregate or an action writes. -/
def _root_.Entia.Run.AggStmt.slot : AggStmt → Nat
  | .make k _ => k
  | .act k _ _ _ => k
  | .drop k => k

/-- What the result keeps of the slot a statement writes, when `lets` are
the slots after it. -/
def _root_.Entia.Run.AggStmt.shown (lets : List Value) : AggStmt → Value
  | .drop _ => .none
  | s => lets.getD s.slot .none

/-- The statements about aggregates as `agg` runs them, keeping for the
result the slot each of the running command (`top`) writes, with what it
holds after (`AggStmt.shown`). -/
def tracked {m : Type → Type} [Monad m]
    (agg : Bool → AggStmt → List Value → List Value → ExceptT Failure m (List Value)) :
    Bool → AggStmt → List Value → List Value →
      ExceptT Failure (StateT (List Value) m) (List Value) :=
  fun top s params lets => ExceptT.mk do
    match ← StateT.lift (agg top s params lets).run with
    | .error f => pure (.error f)
    | .ok after =>
      if top then modify fun kept => setSlot kept s.slot (s.shown after)
      pure (.ok after)

/-- The aggregates of a result (§12.4), each with its place among the
program's owners: those the kept slots hold, in the order of the slots,
when the run ended well; none otherwise. An entity is no part of it. -/
def resultOf (p : AggProgram) : Outcome → List Value → List (Nat × AggVal)
  | .ended, kept => kept.filterMap fun
      | .entity name fields dims =>
        (p.findIdx? fun o => o.aggregate && o.name == name).map fun a => (a, ⟨fields, dims⟩)
      | _ => none
  | _, _ => []

/-- A run of a command and its result's aggregates (§12.4). -/
def runResult {m : Type → Type} [Monad m] (console : Console m) (fns : List RFunction)
    (p : AggProgram)
    (agg : Bool → AggStmt → List Value → List Value → ExceptT Failure m (List Value))
    (cmds : List Command) (c : Command) (args : List String) :
    m (Outcome × List (Nat × AggVal)) := do
  let (outcome, kept) ← (runCommand console.liftTop fns (tracked agg) cmds c args).run []
  pure (outcome, resultOf p outcome kept)

/-- **A run that does not end well keeps no aggregate** (§12.2, §12.4):
whatever the command made before it failed, the result names none. -/
theorem result_unchanged {m : Type → Type} [Monad m] [LawfulMonad m] (console : Console m)
    (fns : List RFunction) (p : AggProgram)
    (agg : Bool → AggStmt → List Value → List Value → ExceptT Failure m (List Value))
    (cmds : List Command) (c : Command) (args : List String) :
    (fun r : Outcome × List (Nat × AggVal) =>
      match r.1 with | .ended => True | _ => r.2 = []) <$>
        runResult console fns p agg cmds c args =
      (fun _ => True) <$> runResult console fns p agg cmds c args := by
  simp only [runResult, map_bind, map_pure]
  congr 1
  funext r
  obtain ⟨o, kept⟩ := r
  cases o <;> simp [resultOf]

/-- `fail_unchanged` for the result (§12.2): when the body of a command
fails, its result names no aggregate. -/
theorem resultOf_failed (p : AggProgram) (f : Failure) (kept : List Value) :
    resultOf p (.failed f) kept = [] := rfl

end Entia.Effects
