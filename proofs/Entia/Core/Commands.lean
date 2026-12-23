import Entia.Core.ActionData
import Entia.Core.Effects

/-!
# Aggregates and entities in a command (SPEC.md §7.16, §7.28.2, §7.54, §12.2)

There is one kind of command (PLAN.md, "one kind of command"): its body is
a block of `Entia.Run.Block`, run by `Entia.Effects.runCommand`, and its
statements about aggregates and entities (`AggStmt`) run here:

- `let x := Order.create(args)` runs a constructor of the aggregate: its
  rules, then its values, along the way its conditions choose (§7.25.1,
  §7.57, as `runStepD` runs it); the aggregate is made with each dimension
  in the start state the constructor names; then two entities of one type
  with one identity are `DuplicateKey` (§7.54.4, `finish`).
- `let x := OrderLine.create(args)` makes an entity the same way, and the
  identities of the entities it owns are checked at every depth (§7.54.4).
- `x.action(args)` runs the action on the aggregate in `x` (§12.3, `execD`);
  its result replaces it. A deletion's rules are read, and when they hold
  the aggregate is gone: the slot holds `none` (§12.2, §7.25.2).

An aggregate in a let slot is a `Value.entity` with the aggregate's name,
its fields and its dimensions, the shape of `AggVal`.

TRUSTED DEFINITIONS: `AggProgram`, `AggVal.toValue`, `Value.toAgg`,
`createWith`, `createAgg`, `makeEntity` and `aggStep`. They are the meaning
of §12.2 for statements about aggregates and entities; review them like
spec text.
-/

namespace Entia.Run
open Entia.Core

/-- What the statements about aggregates and entities read of the program:
its aggregates and what their actions and constructors work out (as
`runStepD` reads them), and per entity (by its place among the entities)
what execution needs of it, its constructors and what they work out. -/
structure AggProgram where
  aggregates : List RAggregate := []
  data : List (List DAction) := []
  cdata : List (List DCreate) := []
  entities : List REntity := []
  ecreates : List (List RCreate) := []
  edata : List (List DCreate) := []
  deriving Inhabited

/-- An aggregate in a let slot. -/
def AggVal.toValue (name : Name) (a : AggVal) : Value := .entity name a.fields a.dims

/-- The aggregate a let slot holds, if it holds one. -/
def Value.toAgg : Value → Option AggVal
  | .entity _ fields dims => Option.some { fields, dims }
  | _ => Option.none

/-- §7.25.1, §7.57: constructor `c` of `creates` on `args`, what its
returns work out being `ds`: its rules once, then its returns in turn (a
constructor without `if` has one, whose way always holds), and the rules
of the return picked. -/
def createWith (call : Nat → List Value → Except Failure Value) (creates : List RCreate)
    (ds : List DCreate) (c : Nat) (args : List Value) : Except Failure AggVal :=
  let d := ds.getD c {}
  match prepareCreate call { d with lets := [] } args with
  | .error f => .error f
  | .ok _ =>
    match pickCreate call ds args (c :: d.next) with
    | .error f => .error f
    | .ok none => .error stuck
    | .ok (some (c', lets)) =>
      match prepareCreate call { ds.getD c' {} with lets := [] } args with
      | .error f => .error f
      | .ok _ => .ok (create (creates.getD c' {}) (args ++ lets))

/-- §7.54.4: an aggregate made by its constructor, unless two entities of
one type in it share an identity (`DuplicateKey`). -/
def createAgg (call : Nat → List Value → Except Failure Value) (r : RAggregate)
    (ds : List DCreate) (c : Nat) (args : List Value) : Except Failure AggVal := do
  let made ← createWith call r.creates ds c args
  match finish r made with
  | .ok (some v) => .ok v
  | .ok none => .error stuck
  | .error f => .error f

/-- §7.54.4: an entity made by its constructor, unless two entities of one
type that it owns, at any depth, share an identity (`DuplicateKey`). -/
def makeEntity (call : Nat → List Value → Except Failure Value) (e : REntity)
    (creates : List RCreate) (ds : List DCreate) (c : Nat) (args : List Value) :
    Except Failure Value := do
  let made ← createWith call creates ds c args
  match firstRepeat [] (entitiesIn e.lists made.fields) with
  | some key => .error ⟨"DuplicateKey", [("key", key)], []⟩
  | none => .ok (.entity e.name made.fields made.dims)

/-- One statement about aggregates or entities of a command, on its
parameters and let slots: the let slots after it, or its failure, which
ends the command (§12.2). Its arguments are worked out first, in order. -/
def aggStep (call : Nat → List Value → Except Failure Value) (p : AggProgram) :
    AggStmt → List Value → List Value → Except Failure (List Value)
  | .create k a c args, params, lets => do
    let vs ← args.mapM (eval call params lets)
    let r := p.aggregates.getD a {}
    let made ← createAgg call r (p.cdata.getD a []) c vs
    return setSlot lets k (made.toValue r.name)
  | .make k e c args, params, lets => do
    let vs ← args.mapM (eval call params lets)
    let made ← makeEntity call (p.entities.getD e {}) (p.ecreates.getD e [])
      (p.edata.getD e []) c vs
    return setSlot lets k made
  | .act k a x args, params, lets => do
    let vs ← args.mapM (eval call params lets)
    let r := p.aggregates.getD a {}
    match (lets.getD k .none).toAgg with
    -- Ruled out by the checker: an action is called on a let that holds
    -- an aggregate (`E0240`, `E0244`).
    | none => .error stuck
    | some before =>
      match ← execD call r (r.actions.getD x {}) ((p.data.getD a []).getD x {}) before vs with
      | some after => return setSlot lets k (after.toValue r.name)
      | none => return setSlot lets k .none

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

/-- **Effect soundness** of every command (SPEC §7.26.8), whatever it does
with aggregates and entities: every event of a run is of an effect its
`uses` block names, so a command without a `uses` block has none. -/
theorem run_effects_commands (fns : List RFunction) (p : AggProgram) (cmds : List ECommand)
    (c : ECommand) (args : List String) (hp : WellUsed cmds) (hc : c ∈ cmds) (w : World)
    (hw : w.later = []) :
    ∃ new, ((runCommand worldConsole fns (aggRun fns p) cmds c args).run w).2.events =
        w.events ++ new ∧ ∀ e ∈ new, e.effect ∈ c.uses :=
  run_effects fns (aggRun fns p) (aggRun_sound fns p) cmds c args hp hc w hw

end Entia.Effects
