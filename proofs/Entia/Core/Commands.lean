import Entia.Core.ActionData
import Entia.Core.Effects
import Entia.Core.VerifyCreate

/-!
# Aggregates and entities in a command (SPEC.md §7.16, §7.28.2, §7.54, §12.2)

There is one kind of command (PLAN.md, "one kind of command"): its body is
a block of `Entia.Run.Block`, run by `Entia.Effects.runCommand`, and its
statements about aggregates and entities (`AggStmt`) run here:

- `let x := Order.create(args)` runs a constructor of the aggregate: its
  rules, then its values, along the way its conditions choose (§7.25.1,
  §7.57); the aggregate is made with each dimension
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
its aggregates and what their actions and constructors work out, and per
entity (by its place among the entities)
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

/-- **What a constructor call that ran went through** (§7.25.1, §7.57):
when `createWith` makes an aggregate with constructor `c`, it made it with
one of `c`'s returns `c'` from the values `prepareCreate` works out for
`c'`, with every condition on the way to `c'` `true`: the hypotheses
`hprep` and `hway` of `create_sound` for `c'`. -/
theorem createWith_made (call : Nat → List Value → Except Failure Value)
    (creates : List RCreate) (ds : List DCreate) (c : Nat) (args : List Value) (made : AggVal)
    (h : createWith call creates ds c args = .ok made) :
    ∃ c' lets, c' ∈ c :: (ds.getD c {}).next ∧
      prepareCreate call (ds.getD c' {}) args = .ok lets ∧
      (∀ k ∈ (ds.getD c' {}).path, lets[k]? = some (.bool true)) ∧
      made = create (creates.getD c' {}) (args ++ lets) := by
  simp only [createWith] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
    · rename_i c' lets hpick
      split at h
      · cases h
      · rename_i held hrules
        obtain ⟨hm, hw, hk⟩ := Entia.Verify.pickCreate_ok call _ args _ c' lets hpick
        cases h
        exact ⟨c', lets, hm, Entia.Verify.prepareCreate_lets call _ args held lets hrules hw, hk, rfl⟩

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

/-- `fail_unchanged`, for one action (§7.15): an action that fails gives
the statement its failure and no let slots, so nothing it built is ever
seen. -/
theorem fail_unchanged_act (call : Nat → List Value → Except Failure Value) (p : AggProgram)
    (k a x : Nat) (args : List Expr) (params lets : List Value) (vs : List Value)
    (before : AggVal) (f : Failure)
    (hargs : args.mapM (eval call params lets) = .ok vs)
    (hk : (lets.getD k .none).toAgg = some before)
    (hf : execD call (p.aggregates.getD a {}) ((p.aggregates.getD a {}).actions.getD x {})
      ((p.data.getD a []).getD x {}) before vs = .error f) :
    aggStep call p (.act k a x args) params lets = .error f := by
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
every let slot a constructor or an action of that command (not of a
command it calls) wrote, the aggregate the slot holds last, unless it was
deleted; none when the command did not end well. These are TRUSTED
DEFINITIONS: `Console.liftTop`, `AggStmt.slot`, `tracked`, `resultOf` and
`runResult`. -/

/-- A console that runs under the slots the result keeps. -/
def Console.liftTop {m : Type → Type} [Monad m] (c : Console m) :
    Console (StateT (List Value) m) where
  write s := StateT.lift (c.write s)
  ask q := StateT.lift (c.ask q)
  later s := StateT.lift (c.later s)
  finish := StateT.lift c.finish

/-- The let slot a constructor (of an aggregate) or an action writes; none
for an entity's constructor, which makes no aggregate. -/
def _root_.Entia.Run.AggStmt.slot : AggStmt → Option Nat
  | .create k _ _ _ => some k
  | .act k _ _ _ => some k
  | .make _ _ _ _ => none

/-- The statements about aggregates as `agg` runs them, keeping for the
result the slot each of the running command (`top`) writes, with what it
holds after. -/
def tracked {m : Type → Type} [Monad m]
    (agg : Bool → AggStmt → List Value → List Value → ExceptT Failure m (List Value)) :
    Bool → AggStmt → List Value → List Value →
      ExceptT Failure (StateT (List Value) m) (List Value) :=
  fun top s params lets => ExceptT.mk do
    match ← StateT.lift (agg top s params lets).run with
    | .error f => pure (.error f)
    | .ok after =>
      match top, s.slot with
      | true, some k => modify fun kept => setSlot kept k (after.getD k .none)
      | _, _ => pure ()
      pure (.ok after)

/-- The aggregates of a result (§12.4), each with its place among the
program's aggregates: what the kept slots hold, in the order of the slots,
when the run ended well; none otherwise. -/
def resultOf (p : AggProgram) : Outcome → List Value → List (Nat × AggVal)
  | .ended, kept => kept.filterMap fun
      | .entity name fields dims =>
        (p.aggregates.findIdx? (·.name == name)).map fun a => (a, ⟨fields, dims⟩)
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
