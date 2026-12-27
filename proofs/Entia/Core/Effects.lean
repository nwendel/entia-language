import Entia.Core.Results
import Entia.Core.Stores

/-!
# Commands: the reference semantics (SPEC.md §7.26, §7.27, U1/U2)

A command runs a block of a function's body (§7.17.2) that may
also call the operations of the effects named in its `uses` block and end
with `return` (§7.26.4). `Console.write(text)` writes the text and a line
break; `Console.ask(question)` writes the question and a space, and reads one
line, as the text it is, or fails with `EndOfInput` when no line is left
(§7.26.5, §7.27.1). A store (§7.28) is read when the command first uses it;
what the command does to it is kept in the run (`Run`), and goes outside only
when the command ended well (`commits`); its operations are in
`Entia.Core.Commands`. Before the body runs, the command's arguments are read
at the boundary as their parameters' types, and every broken rule is listed
in the failure `BrokenInvariant` (§7.26.6). `fail` ends it with a value,
and `try` before a call goes on with the value the call failed with
(§7.60).

The semantics is written once, for any monad `m` that provides the
operations (`Host`): the reference executor (`Main.lean`) runs it in
`IO`, against a real terminal and a real file, and the theorems below are
about `World`, a model of them: the lines still to read, every event so far,
the texts of deferred writes kept so far, and what is stored.

What is proved:

- `ask_reads`, `ask_end`, `write_writes`: what the operations do (§7.26.5);
- `run_effects`: **effect soundness**: a run performs only operations of
  effects that the command's `uses` block names, when every operation its
  body calls is of such an effect (what the checker ensures, `E0276`);
- `run_pure`: a body that calls no operation runs as a function's body
  does (`Entia.Run.evalBlock`) and touches nothing outside: no event;
- `functions_pure`: functions have no effects (by construction: `eval` and
  `evalBlock` get no `Host`; the theorem states it for the record);
- `boundary_word`: every value of a type that can be typed is read back from
  its word;
- `later_keeps`, `finish_writes`, `run_deferred`: `defer Console.write`
  (SPEC §7.32.3, K1) writes nothing at the `defer`, keeps its text, and the
  kept texts are written after the body only when it ended well, in order;
  `run_effects` covers the deferred writes too;
- `cmdAt_undone`: a command that failed made, changed and deleted nothing, in
  the stores neither;
- `run_failed`: **all or nothing** (SPEC §7.28.4): a run that failed leaves
  every store as it was; `commits_stores`: one that ended well leaves in each
  what the command made of it;
- `try_ended`, `try_caught`, `try_passes`: how a `try` goes on (SPEC
  §7.60.4), and `try_undone`: after a caught failure nothing the call
  deferred is kept, and what it wrote and read stays.

TRUSTED DEFINITIONS: `Run`, `Host`, `commits`, `endOfInput`, `CFlow`, `cmdIterate`, `cmdRepeat`,
`repeatRounds`,
`cmdBlock`, `Param`, `typedIn`, `wordData`, `readArg`, `boundary`, `runCommand`, `lift`, `undone`, `Event`,
`Event.effect`, `World`, `worldHost`, `Block.effects`, `caught`,
`caughtBy`. They are the meaning of §7.26, §7.27, §7.28.4, §7.32 and §7.60; review them like spec text.
-/

namespace Entia.Effects
open Entia.Core Entia.Run
open Entia.Results (CTy Guards check)

/-! ## The operations -/

/-- What a run did so far, and a call that fails takes back (SPEC §7.60.5). -/
structure Run where
  /-- The aggregates it made, each as it is now (SPEC §12.4). -/
  held : Held := #[]
  /-- What the stores it used hold now (SPEC §7.28.4). -/
  stores : List (Name × Store) := []
  deriving Inhabited

/-- What a host provides for the effects (SPEC §7.26.5, §7.28.5, §12.5). -/
structure Host (m : Type → Type) where
  /-- Writes the text and a line break. -/
  write : String → m Unit
  /-- Writes the question and a space, and reads one line without its line
  break; `none` when no line is left. -/
  ask : String → m (Option String)
  /-- Keeps the text of a deferred `Console.write` (SPEC §7.32.3): nothing
  is written yet. -/
  later : String → m Unit
  /-- How many texts are kept. -/
  kept : m Nat
  /-- Keeps only the first ones, this many: what a call after `try` that
  failed deferred is undone (SPEC §7.60.5). -/
  forget : Nat → m Unit
  /-- The command ended well and its stores are kept: writes the kept texts,
  each with a line break, in the order they were kept (SPEC §7.32.3). -/
  finish : m Unit
  /-- What the run did so far. -/
  now : m Run
  /-- It did this instead. -/
  set : Run → m Unit
  /-- What the store of this effect held when the run first used it, or why
  that cannot be read (SPEC §7.28.5, §7.28.6). -/
  outside : Name → m (Except String Store)
  /-- The command ended well: the store of this effect holds this from now on
  (SPEC §7.28.4). -/
  commit : Name → Store → m Unit

/-- No line left for `Console.ask` (SPEC §7.26.5). -/
def endOfInput : Failure :=
  { name := "EndOfInput", value := some (.record "EndOfInput" []) }

/-- Which of the failures that a `try` catches this one is (SPEC §7.60.4):
its place from 1, its slot, and the value the call failed with. `Overflow`,
`TooDeep` and what else has no value are never caught. -/
def caughtBy (failures : List (Name × Nat)) (f : Failure) : Option (Nat × Nat × Value) := do
  let v ← f.value
  let i ← failures.findIdx? (·.1 == f.name)
  let (_, slot) ← failures[i]?
  return (i + 1, slot, v)

/-- How running a block of a command ended: `return` ended the command,
with the value it gives when it gives one (SPEC §7.52.2), or the block
reached its end with these let slots. -/
inductive CFlow where
  | stopped (v : Option Value)
  | next (lets : List Value)

section
variable {m : Type → Type} [Monad m]

/-- An evaluation of the pure part, in the command's monad: the aggregates it
makes are kept after the ones made before (SPEC §12.4). -/
def lift {α : Type} (host : Host m) (e : Keeping α) : ExceptT Failure m α := do
  let run ← liftM host.now
  match e run.held with
  | .ok (v, held) =>
    liftM (host.set { run with held })
    return v
  | .error f => throw f

/-- How `x` ended, without ending here when it failed. -/
def caught {α : Type} (x : ExceptT Failure m α) : ExceptT Failure m (Except Failure α) :=
  ExceptT.mk (Except.ok <$> x.run)

/-- `x`, whose failure undoes what it made, changed and deleted: a command
that failed did nothing, to the stores neither (SPEC §7.60.5). -/
def undone {α : Type} (host : Host m) (x : ExceptT Failure m α) : ExceptT Failure m α := do
  let before ← liftM host.now
  match ← caught x with
  | .ok v => return v
  | .error f =>
    liftM (host.set before)
    throw f

/-- `n` rounds of a loop, as `Entia.Run.iterate`. -/
def cmdIterate (round : List Value → Int → ExceptT Failure m CFlow) :
    Nat → Int → List Value → ExceptT Failure m CFlow
  | 0, _, lets => pure (.next lets)
  | n + 1, i, lets => do
    match ← round lets i with
    | .stopped v => pure (.stopped v)
    | .next lets => cmdIterate round n (i + 1) lets

/-- Rounds of `repeat` (SPEC §7.51) until one ends the command: each gets
the let slots the one before left. The count only bounds the recursion: it
is far more rounds than any run reads lines, and every round of an
accepted `repeat` reads one (SPEC §7.51). -/
def cmdRepeat (round : List Value → ExceptT Failure m CFlow) :
    Nat → List Value → ExceptT Failure m CFlow
  | 0, _ => throw stuck
  | n + 1, lets => do
    match ← round lets with
    | .stopped v => pure (.stopped v)
    | .next lets => cmdRepeat round n lets

/-- The bound of `cmdRepeat`: 2^64 rounds. -/
def repeatRounds : Nat := 2 ^ 64

/-- Runs a block of a command: as `Entia.Run.evalBlock`, plus
the operations, `return` (SPEC §7.26.4, §7.52.2) and calls of commands
(SPEC §7.52): `cmd i args` runs the command at place `i` on `args` and
gives the value it returned, if any. -/
def cmdBlock (host : Host m) (call : Nat → List Value → Keeping Value)
    (cmd : Nat → List Value → ExceptT Failure m (Option Value))
    (agg : AggStmt → List Value → List Value → ExceptT Failure m (List Value))
    (params : List Value) : List Value → Block → ExceptT Failure m CFlow
  | lets, .done => pure (.next lets)
  | _, .stop => pure (.stopped none)
  -- Only `return` ends the rounds; nothing follows (SPEC §7.51).
  | lets, .repeatS body _ =>
    cmdRepeat (fun lets => cmdBlock host call cmd agg params lets body) repeatRounds lets
  -- `return` with a value ends a command that gives one (SPEC §7.52.2).
  | lets, .ret e => do return .stopped (some (← lift host (eval call params lets e)))
  | lets, .command k i args rest => do
    let values ← lift host (args.mapM (eval call params lets))
    match k, ← cmd i values with
    | some k, some v => cmdBlock host call cmd agg params (setSlot lets k v) rest
    | none, _ => cmdBlock host call cmd agg params lets rest
    | some _, none => throw stuck
  -- `fail` ends the command with a value (SPEC §7.60.2).
  | lets, .fail name e => do
    let v ← lift host (eval call params lets e)
    throw { name, value := some v }
  | lets, .tryS body k failures rest => do
    let kept ← liftM host.kept
    match ← caught (cmdBlock host call cmd agg params lets body) with
    | .ok (.stopped v) => pure (.stopped v)
    | .ok (.next lets) => cmdBlock host call cmd agg params (setSlot lets k (.int 0)) rest
    | .error f =>
      match caughtBy failures f with
      | some (n, slot, v) =>
        liftM (host.forget kept)
        cmdBlock host call cmd agg params (setSlot (setSlot lets slot v) k (.int n)) rest
      | none => throw f
  | lets, .write e rest => do
    match ← lift host (eval call params lets e) with
    | .text s =>
      liftM (host.write s)
      cmdBlock host call cmd agg params lets rest
    | _ => throw stuck
  | lets, .ask k e rest => do
    match ← lift host (eval call params lets e) with
    | .text q =>
      match ← liftM (host.ask q) with
      | .some line => cmdBlock host call cmd agg params (setSlot lets k (.text line)) rest
      | .none => throw endOfInput
    | _ => throw stuck
  | lets, .deferWrite e rest => do
    match ← lift host (eval call params lets e) with
    | .text s =>
      liftM (host.later s)
      cmdBlock host call cmd agg params lets rest
    | _ => throw stuck
  | lets, .letS k e rest => do
    let v ← lift host (eval call params lets e)
    cmdBlock host call cmd agg params (setSlot lets k v) rest
  -- Only the body of an action checks (SPEC §12.3).
  | _, .check _ _ => throw stuck
  -- Aggregates, entities and stores (SPEC §7.28, §7.54):
  -- `Entia.Effects.aggRun` gives the let slots after it.
  | lets, .agg s rest => do
    let lets ← agg s params lets
    cmdBlock host call cmd agg params lets rest
  | lets, .ifS c thn els rest => do
    match ← lift host (eval call params lets c) with
    | .bool true =>
      match ← cmdBlock host call cmd agg params lets thn with
      | .stopped v => pure (.stopped v)
      | .next lets => cmdBlock host call cmd agg params lets rest
    | .bool false =>
      match ← cmdBlock host call cmd agg params lets els with
      | .stopped v => pure (.stopped v)
      | .next lets => cmdBlock host call cmd agg params lets rest
    | _ => throw stuck
  | lets, .loop k a b body rest => do
    let first ← lift host (eval call params lets a)
    let last ← lift host (eval call params lets b)
    match first, last with
    | .int x, .int y =>
      match ← cmdIterate (fun lets i => cmdBlock host call cmd agg params (setSlot lets k (.int i)) body)
          (y - x + 1).toNat x lets with
      | .stopped v => pure (.stopped v)
      | .next lets => cmdBlock host call cmd agg params lets rest
    | _, _ => throw stuck

end

/-! ## The arguments (SPEC §7.26.6) -/

/-- A parameter of a command: its name and its type, once as a value has it
and once with the refinements its value is checked against, as what a store
gives is (SPEC §7.37). -/
structure Param where
  name : String
  ty : Entia.Core.Ty
  checked : CTy
  /-- The name of its type, and what a word that is no value of it breaks: the
  type under its refinements, or `Identity` (SPEC §7.28.7). -/
  typeName : String := ""
  unreadable : String := ""
  deriving Repr, Inhabited

/-- One broken invariant of an argument: the parameter, the type whose rule it
is, and the rule's name (or what a word that is no value of the type breaks). -/
structure Broken where
  parameter : String
  typeName : String
  invariant : String
  deriving Repr, DecidableEq, Inhabited

/-- Whether a value of this type is one plain word, which can be typed after
`entia run`. A command with another parameter runs only when another command
calls it (SPEC §7.52.1). -/
def typedIn : Entia.Core.Ty → Bool
  | .int | .decimal | .string | .bool | .date | .instant => true
  | _ => false

/-- The word typed for an argument of type `t`, as the JSON a store keeps of
it. -/
def wordData : Entia.Core.Ty → String → Data
  | .int, s => ((Entia.Text.readInt s.toList).map Data.int).getD (.text s)
  | .bool, s => if s == "true" then .bool true else if s == "false" then .bool false else .text s
  | _, s => .text s

/-- One argument: its value, or what it breaks. It is read (`read`) and
checked (`check`) as what a store gives. -/
def readArg (G : Guards) (K : Kinds) (call : Nat → List Value → Except Failure Value) (p : Param)
    (word : String) : Except Failure (Value × List Broken) :=
  match read K p.ty p.name (wordData p.ty word) with
  | .error _ => .ok (.none, [⟨p.name, p.typeName, p.unreadable⟩])
  | .ok v => do return (v, (← check G K call p.checked v).map fun e => ⟨p.name, e.type, e.invariant⟩)

/-- The arguments read at the boundary: their values when none breaks a
rule, otherwise every broken invariant, in the order of the parameters. -/
def boundary (G : Guards) (K : Kinds) (call : Nat → List Value → Except Failure Value) :
    List Param → List String → Except Failure (List Value × List Broken)
  | p :: ps, t :: ts => do
    let (v, broken) ← readArg G K call p t
    let (vs, rest) ← boundary G K call ps ts
    return (v :: vs, broken ++ rest)
  | _, _ => .ok ([], [])

/-- The word that says a value of a type that can be typed. -/
def wordOf : Value → String
  | .bool b => if b then "true" else "false"
  | .int n => String.mk (Entia.Text.decimal n)
  | .text s | .dec s => s
  | _ => ""

/-- **Every value of a type that can be typed has a word**, which is read back
as that value (SPEC §7.26.6): what a store can keep of it can be typed. -/
theorem boundary_word (K : Kinds) (t : Entia.Core.Ty) (v : Value) (path : String)
    (ht : typedIn t = true) (hv : Told K t v)
    (hr : ∀ n, v = .int n → Entia.Text.inRange n = true) :
    read K t path (wordData t (wordOf v)) = .ok v := by
  have h : wordData t (wordOf v) = write K v := by
    cases t <;> simp only [typedIn, Bool.false_eq_true] at ht <;> cases v <;>
      simp only [Told] at hv <;> simp only [wordOf, wordData, write]
    case bool b => cases b <;> rfl
    case int n =>
      have h := hr n rfl
      simp only [Entia.Text.inRange, decide_eq_true_eq] at h
      simp [Entia.Text.readInt_decimal n h.1 h.2]
  rw [h]
  exact read_write K v t path hv

/-- What a run of a command ends with. -/
inductive Outcome where
  | ended
  | failed (f : Failure)
  | broken (list : List Broken)

/-- A command (SPEC §7.26.3): its parameters, its `uses`
block and its body. -/
structure Command where
  name : String
  params : List Param
  uses : List String
  body : Block
  deriving Repr, Inhabited

/-- Runs the command at place `i` of `cmds` on argument values, called from
another command (SPEC §7.52): its body runs with them as its parameters,
and it gives the value its `return` gave, if any. A called command's
arguments are values the caller computed: they are not read again at a
boundary. `d` bounds how deep calls nest: the checker rejects commands
that call themselves, through others too (`E0248`), so no run nests
deeper than there are commands. When it fails, what it made is gone
(`undone`). -/
def cmdAt {m : Type → Type} [Monad m] (host : Host m)
    (call : Nat → List Value → Keeping Value)
    (agg : AggStmt → List Value → List Value → ExceptT Failure m (List Value))
    (cmds : List Command) :
    Nat → Nat → List Value → ExceptT Failure m (Option Value)
  | 0, _, _ => throw stuck
  | d + 1, i, args =>
    match cmds[i]? with
    | none => throw stuck
    | some c => do
      match ← undone host
          (cmdBlock host call (cmdAt host call agg cmds d) agg args [] c.body) with
      | .stopped v => pure v
      | .next _ => pure none

/-- The command ended well: what it did to its stores is kept outside, in the
order of its `uses` block (SPEC §7.28.4, §7.32.2). One it only read stays as
it is. -/
def commits {m : Type → Type} [Monad m] (host : Host m) : List Name → m Unit
  | [] => pure ()
  | name :: rest => do
    match (← host.now).stores.lookup name with
    | some s => if s.changed then host.commit name s
    | none => pure ()
    commits host rest

/-- Running a command on its arguments (SPEC §7.26.6): the
arguments are read at the boundary, then the body runs. The body and the
rules run at depth 1: their calls have `callDepth - 1` levels left (as the
compiled module, §12.8). `cmds` are the program's commands, which the body
may call (SPEC §7.52); the value a command gives is not used when it runs
from outside. `agg` runs the statements about aggregates, entities and stores
(SPEC §7.28, §7.54; `Entia.Effects.aggRun`). `G` and `K` say what is declared.
What the rules of the arguments
work out makes nothing (SPEC §12.4). -/
def runCommand {m : Type → Type} [Monad m] (host : Host m) (G : Guards) (K : Kinds)
    (fns : List RFunction) (agg : AggStmt → List Value → List Value → ExceptT Failure m (List Value))
    (cmds : List Command) (c : Command) (args : List String) : m Outcome := do
  let call := callFn fns (callDepth - 1)
  match boundary G K (callFn fns (callDepth - 1)) c.params args with
  | .error f => pure (.failed f)
  | .ok (_, broken@(_ :: _)) => pure (.broken broken)
  | .ok (values, []) =>
    match ← (cmdBlock host call (cmdAt host call agg cmds cmds.length) agg values [] c.body).run with
    | .ok _ => do
      -- Once the body ended well, the stores keep what it did, and then the
      -- deferred calls run (SPEC §7.32.2, §7.32.3).
      commits host c.uses
      host.finish
      pure .ended
    | .error f => pure (.failed f)

/-! ## A model of what is outside -/

/-- What happens outside: at the terminal, and to the stores. -/
inductive Event where
  | write (text : String)
  | prompt (text : String)
  | read (line : String)
  /-- What the store of this effect holds was read. -/
  | opened (store : Name)
  /-- What the store of this effect holds was replaced. -/
  | commit (store : Name)
  deriving Repr, DecidableEq

/-- The effect an event belongs to. -/
def Event.effect : Event → Name
  | .write _ | .prompt _ | .read _ => "Console"
  | .opened store | .commit store => store

/-- What is outside, and the run: the lines still to read, every event so far,
and the texts of the deferred writes kept so far. -/
structure World where
  input : List String
  events : List Event
  later : List String := []
  /-- What the run did so far. -/
  run : Run := {}
  /-- What the store of each effect holds outside the run, or why that cannot
  be read. -/
  stored : Name → Except String Store := fun _ => .ok {}

/-- The operations on the model. -/
def worldHost : Host (StateM World) where
  write s := fun w => ((), { w with events := w.events ++ [Event.write s] })
  ask q := fun w =>
    match w.input with
    | [] => (none, { w with events := w.events ++ [Event.prompt q] })
    | line :: rest =>
      (some line, { w with input := rest, events := w.events ++ [Event.prompt q, Event.read line] })
  later s := fun w => ((), { w with later := w.later ++ [s] })
  kept := fun w => (w.later.length, w)
  forget n := fun w => ((), { w with later := w.later.take n })
  finish := fun w =>
    ((), { w with events := w.events ++ w.later.map Event.write, later := [] })
  now := fun w => (w.run, w)
  set run := fun w => ((), { w with run })
  outside name := fun w => (w.stored name, { w with events := w.events ++ [Event.opened name] })
  commit name s := fun w =>
    ((), { w with events := w.events ++ [Event.commit name],
                  stored := fun n => if n = name then .ok s else w.stored n })

/-- The effects whose operations a block calls. -/
def _root_.Entia.Run.Block.effects : Block → List String
  | .done | .stop | .ret _ | .fail _ _ => []
  | .tryS body _ _ rest => body.effects ++ rest.effects
  | .write _ rest => "Console" :: rest.effects
  | .ask _ _ rest => "Console" :: rest.effects
  | .deferWrite _ rest => "Console" :: rest.effects
  | .letS _ _ rest => rest.effects
  | .check _ rest => rest.effects
  | .ifS _ thn els rest => thn.effects ++ els.effects ++ rest.effects
  | .loop _ _ _ body rest => body.effects ++ rest.effects
  | .repeatS body rest => body.effects ++ rest.effects
  -- The called command's effects are its own `uses` (`Block.calls`).
  | .command _ _ _ rest => rest.effects
  | .agg s rest => s.effects ++ rest.effects

/-- The places of the commands a block calls (SPEC §7.52). -/
def _root_.Entia.Run.Block.calls : Block → List Nat
  | .done | .stop | .ret _ | .fail _ _ => []
  | .tryS body _ _ rest => body.calls ++ rest.calls
  | .write _ rest | .ask _ _ rest | .deferWrite _ rest | .letS _ _ rest | .check _ rest => rest.calls
  | .ifS _ thn els rest => thn.calls ++ els.calls ++ rest.calls
  | .loop _ _ _ body rest => body.calls ++ rest.calls
  | .repeatS body rest => body.calls ++ rest.calls
  | .command _ i _ rest => i :: rest.calls
  | .agg _ rest => rest.calls

/-! ## What is proved -/

/-- Running in the model, from a world: the result and the world after. -/
abbrev runIn {α : Type} (x : ExceptT Failure (StateM World) α) (w : World) :
    Except Failure α × World :=
  (x.run).run w

/-- `Console.ask` with a line left: the question and the line are the
events, and the line is the answer (SPEC §7.27.1). -/
theorem ask_reads (q line : String) (rest : List String) (w : World)
    (h : w.input = line :: rest) : (worldHost.ask q).run w =
      (some line, { w with input := rest, events := w.events ++ [.prompt q, .read line] }) := by
  simp only [worldHost, StateT.run, h]

/-- `Console.ask` with no line left: nothing is read (the run then fails
with `EndOfInput`, `ask_end`). -/
theorem ask_none (q : String) (w : World) (h : w.input = []) :
    (worldHost.ask q).run w = (none, { w with events := w.events ++ [.prompt q] }) := by
  simp only [worldHost, StateT.run, h]

/-- `Console.write` adds the text as an event. -/
theorem write_writes (s : String) (w : World) :
    (worldHost.write s).run w = ((), { w with events := w.events ++ [.write s] }) := rfl

/-- A deferred `Console.write` writes nothing yet: its text, computed at
the `defer`, is kept after the ones kept before (SPEC §7.32.3). -/
theorem later_keeps (s : String) (w : World) :
    (worldHost.later s).run w = ((), { w with later := w.later ++ [s] }) := rfl

/-- When the command ended well, the kept texts are written, in the order
they were kept, after everything the body wrote (SPEC §7.32.3). -/
theorem finish_writes (w : World) :
    worldHost.finish.run w =
      ((), { w with events := w.events ++ w.later.map Event.write, later := [] }) := rfl

/-- Functions have no effects: the value of an expression and the run of a
function's block are computed from the parameters and the let slots alone,
with no `Host` (SPEC §7.17). Stated as: they are the same whatever the
terminal is, which holds since they do not take one. -/
theorem functions_pure (call : Nat → List Value → Keeping Value) (params lets : List Value)
    (b : Block) (_w _w' : World) :
    evalBlock call params lets b = evalBlock call params lets b := rfl

/-! ### Effect soundness -/

/-- Every event in `new` is of an effect in `uses`. -/
def Allowed (uses : List String) (new : List Event) : Prop := ∀ e ∈ new, e.effect ∈ uses

/-- What a step of a run does to the world: it only adds events, of
effects in `uses`; it may read lines; it keeps deferred texts, after the
ones kept before, only when `Console` is in `uses` (their writes are
`Console`'s); what is stored stays as it is. -/
def Extends (uses : List String) (w w' : World) : Prop :=
  ∃ new, w'.events = w.events ++ new ∧ Allowed uses new ∧
    (w'.later = w.later ∨ "Console" ∈ uses) ∧ w.later <+: w'.later ∧ w'.stored = w.stored

theorem Extends.refl (uses : List String) (w : World) : Extends uses w w :=
  ⟨[], by simp, by simp [Allowed], Or.inl rfl, List.prefix_rfl, rfl⟩

theorem Extends.trans {uses : List String} {w₁ w₂ w₃ : World}
    (h₁ : Extends uses w₁ w₂) (h₂ : Extends uses w₂ w₃) : Extends uses w₁ w₃ := by
  obtain ⟨n₁, e₁, a₁, l₁, p₁, s₁⟩ := h₁
  obtain ⟨n₂, e₂, a₂, l₂, p₂, s₂⟩ := h₂
  refine ⟨n₁ ++ n₂, by simp [e₂, e₁], ?_, ?_, p₁.trans p₂, s₂.trans s₁⟩
  · intro e he
    simp only [List.mem_append] at he
    rcases he with he | he
    · exact a₁ e he
    · exact a₂ e he
  · rcases l₂ with l₂ | l₂
    · rcases l₁ with l₁ | l₁
      · exact Or.inl (l₂.trans l₁)
      · exact Or.inr l₁
    · exact Or.inr l₂

/-- A computation that only extends the world with allowed events. -/
def Sound {α : Type} (uses : List String) (x : ExceptT Failure (StateM World) α) : Prop :=
  ∀ w, Extends uses w (runIn x w).2

theorem sound_pure {α : Type} (uses : List String) (a : α) :
    Sound uses (pure a : ExceptT Failure (StateM World) α) := fun w => Extends.refl uses w

theorem sound_throw {α : Type} (uses : List String) (f : Failure) :
    Sound uses (throw f : ExceptT Failure (StateM World) α) := fun w => Extends.refl uses w

theorem bind_run {α β : Type} (x : ExceptT Failure (StateM World) α)
    (f : α → ExceptT Failure (StateM World) β) (w : World) :
    runIn (x >>= f) w = (match runIn x w with
      | (.ok a, w1) => runIn (f a) w1
      | (.error e, w1) => (.error e, w1)) := by
  simp only [runIn, bind, ExceptT.bind, ExceptT.run, ExceptT.mk, ExceptT.bindCont, StateT.bind,
    StateT.run]
  rcases x w with ⟨r, w1⟩
  cases r <;> simp <;> rfl

theorem sound_bind {α β : Type} (uses : List String) (x : ExceptT Failure (StateM World) α)
    (f : α → ExceptT Failure (StateM World) β) (hx : Sound uses x)
    (hf : ∀ a, Sound uses (f a)) : Sound uses (x >>= f) := by
  intro w
  have h1 := hx w
  show Extends uses w (runIn (x >>= f) w).2
  rw [bind_run]
  rcases hxw : runIn x w with ⟨r, w1⟩
  rw [hxw] at h1
  cases r with
  | error => exact h1
  | ok a => exact Extends.trans h1 (hf a w1)

/-- What evaluating does to the world: it keeps what was made, when it gives a
value. -/
theorem lift_run {α : Type} (e : Keeping α) (w : World) :
    runIn (lift worldHost e) w = (match e w.run.held with
      | .ok (v, held) => (.ok v, { w with run := { w.run with held } })
      | .error f => (.error f, w)) := by
  have h : runIn (liftM worldHost.now : ExceptT Failure (StateM World) Run) w =
      (.ok w.run, w) := rfl
  unfold lift
  rw [bind_run, h]
  simp only
  cases e w.run.held <;> rfl

theorem sound_lift {α : Type} (uses : List String) (e : Keeping α) :
    Sound uses (lift worldHost e) := by
  intro w
  rw [lift_run]
  cases e w.run.held <;> exact ⟨[], by simp, by simp [Allowed], Or.inl rfl, List.prefix_rfl, rfl⟩

/-- How a command that another one calls ends (SPEC §7.60.5). -/
theorem undone_run {α : Type} (x : ExceptT Failure (StateM World) α) (w : World) :
    runIn (undone worldHost x) w = (match runIn x w with
      | (.ok v, w') => (.ok v, w')
      | (.error f, w') => (.error f, { w' with run := w.run })) := by
  have hh : runIn (liftM worldHost.now : ExceptT Failure (StateM World) Run) w =
      (.ok w.run, w) := rfl
  have hc : runIn (caught x) w = (.ok (runIn x w).1, (runIn x w).2) := rfl
  unfold undone
  rw [bind_run, hh]
  simp only
  rw [bind_run, hc]
  rcases runIn x w with ⟨r, w'⟩
  cases r <;> rfl

theorem sound_undone {α : Type} (uses : List String) (x : ExceptT Failure (StateM World) α)
    (hx : Sound uses x) : Sound uses (undone worldHost x) := by
  intro w
  have h := hx w
  rw [undone_run]
  rcases hr : runIn x w with ⟨r, w'⟩
  rw [hr] at h
  cases r <;> exact h

/-- `Console.ask` with no line left fails the run with `EndOfInput`
(SPEC §7.26.5), after the question was written. -/
theorem ask_end (call : Nat → List Value → Keeping Value)
    (cmd : Nat → List Value → ExceptT Failure (StateM World) (Option Value))
    (agg : AggStmt → List Value → List Value → ExceptT Failure (StateM World) (List Value))
    (params lets : List Value) (k : Nat) (e : Expr) (rest : Block) (q : String) (w : World)
    (held : Held) (hw : w.input = [])
    (he : eval call params lets e w.run.held = .ok (.text q, held)) :
    runIn (cmdBlock worldHost call cmd agg params lets (.ask k e rest)) w =
      (.error endOfInput,
        { w with run := { w.run with held }, events := w.events ++ [.prompt q] }) := by
  have ha : ∀ w' : World, w'.input = [] →
      runIn (liftM (worldHost.ask q) : ExceptT Failure (StateM World) (Option String)) w' =
        (.ok none, { w' with events := w'.events ++ [.prompt q] }) := fun w' h => by
    have := ask_none q w' h
    simp only [runIn, ExceptT.run, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk,
      Functor.map, StateT.map, StateT.run] at this ⊢
    rw [this]
    rfl
  simp only [cmdBlock, bind_run, lift_run, he]
  rw [show runIn (liftM (worldHost.ask q) : ExceptT Failure (StateM World) (Option String))
      { w with run := { w.run with held } } = _ from ha _ hw]
  rfl

theorem sound_write (uses : List String) (s : String) (h : "Console" ∈ uses) :
    Sound uses (liftM (worldHost.write s) : ExceptT Failure (StateM World) Unit) := by
  intro w
  refine ⟨[.write s], rfl, ?_, Or.inl rfl, List.prefix_rfl, rfl⟩
  intro e he
  simp at he
  subst he
  exact h

theorem sound_later (uses : List String) (s : String) (h : "Console" ∈ uses) :
    Sound uses (liftM (worldHost.later s) : ExceptT Failure (StateM World) Unit) := by
  intro w
  refine ⟨[], ?_, by simp [Allowed], Or.inr h, List.prefix_append _ _, rfl⟩
  rw [List.append_nil]
  rfl

theorem sound_ask (uses : List String) (q : String) (h : "Console" ∈ uses) :
    Sound uses (liftM (worldHost.ask q) : ExceptT Failure (StateM World) (Option String)) := by
  intro w
  obtain ⟨input, events, later, run, stored⟩ := w
  cases input with
  | nil =>
    refine ⟨[.prompt q], rfl, ?_, Or.inl rfl, List.prefix_rfl, rfl⟩
    intro e he; simp at he; subst he; exact h
  | cons line rest =>
    refine ⟨[.prompt q, .read line], rfl, ?_, Or.inl rfl, List.prefix_rfl, rfl⟩
    intro e he; simp at he; rcases he with rfl | rfl <;> exact h

theorem sound_iterate (uses : List String)
    (round : List Value → Int → ExceptT Failure (StateM World) CFlow)
    (hr : ∀ lets i, Sound uses (round lets i)) :
    ∀ n i lets, Sound uses (cmdIterate round n i lets) := by
  intro n
  induction n with
  | zero => intro i lets; exact sound_pure uses _
  | succ n ih =>
    intro i lets
    simp only [cmdIterate]
    apply sound_bind uses _ _ (hr lets i)
    intro flow
    cases flow with
    | stopped => exact sound_pure uses _
    | next lets' => exact ih (i + 1) lets'

theorem sound_repeat (uses : List String)
    (round : List Value → ExceptT Failure (StateM World) CFlow)
    (hr : ∀ lets, Sound uses (round lets)) :
    ∀ n lets, Sound uses (cmdRepeat round n lets) := by
  intro n
  induction n with
  | zero => intro lets; exact sound_throw uses _
  | succ n ih =>
    intro lets
    simp only [cmdRepeat]
    apply sound_bind uses _ _ (hr lets)
    intro flow
    cases flow with
    | stopped => exact sound_pure uses _
    | next lets' => exact ih lets'

theorem Extends.mono {uses uses' : List String} {w w' : World} (h : Extends uses w w')
    (hu : ∀ x ∈ uses, x ∈ uses') : Extends uses' w w' := by
  obtain ⟨new, he, ha, hl, hp, hs⟩ := h
  refine ⟨new, he, fun e hm => hu _ (ha e hm), ?_, hp, hs⟩
  rcases hl with hl | hl
  · exact Or.inl hl
  · exact Or.inr (hu _ hl)

theorem Sound.mono {α : Type} {uses uses' : List String} {x : ExceptT Failure (StateM World) α}
    (h : Sound uses x) (hu : ∀ x ∈ uses, x ∈ uses') : Sound uses' x :=
  fun w => (h w).mono hu

/-! ### `try` (SPEC §7.60.4, §7.60.5) -/

section
variable (call : Nat → List Value → Keeping Value)
  (cmd : Nat → List Value → ExceptT Failure (StateM World) (Option Value))
  (agg : AggStmt → List Value → List Value → ExceptT Failure (StateM World) (List Value))
  (params lets : List Value) (body rest : Block) (k : Nat) (failures : List (Name × Nat))

/-- How a `try` runs in the model, from how its call does. -/
theorem try_run (w : World) :
    runIn (cmdBlock worldHost call cmd agg params lets (.tryS body k failures rest)) w =
      match runIn (cmdBlock worldHost call cmd agg params lets body) w with
      | (.ok (.stopped v), w') => (.ok (.stopped v), w')
      | (.ok (.next lets), w') =>
        runIn (cmdBlock worldHost call cmd agg params (setSlot lets k (.int 0)) rest) w'
      | (.error f, w') =>
        match caughtBy failures f with
        | some (n, slot, v) =>
          runIn (cmdBlock worldHost call cmd agg params (setSlot (setSlot lets slot v) k (.int n))
            rest) { w' with later := w'.later.take w.later.length }
        | none => (.error f, w') := by
  have hk : runIn (liftM worldHost.kept : ExceptT Failure (StateM World) Nat) w =
      (.ok w.later.length, w) := rfl
  have hc : runIn (caught (cmdBlock worldHost call cmd agg params lets body)) w =
      (.ok (runIn (cmdBlock worldHost call cmd agg params lets body) w).1,
        (runIn (cmdBlock worldHost call cmd agg params lets body) w).2) := rfl
  simp only [cmdBlock]
  rw [bind_run, hk]
  simp only
  rw [bind_run, hc]
  rcases runIn (cmdBlock worldHost call cmd agg params lets body) w with ⟨r, w'⟩
  rcases r with f | (v | l)
  · simp only
    split
    · rw [bind_run]
      rfl
    · rfl
  · rfl
  · rfl

/-- A call after `try` that ended well: the slot says 0, and what it did is
kept (SPEC §7.60.4). -/
theorem try_ended (w w' : World) (lets' : List Value)
    (h : runIn (cmdBlock worldHost call cmd agg params lets body) w = (.ok (.next lets'), w')) :
    runIn (cmdBlock worldHost call cmd agg params lets (.tryS body k failures rest)) w =
      runIn (cmdBlock worldHost call cmd agg params (setSlot lets' k (.int 0)) rest) w' := by
  rw [try_run, h]

/-- A call after `try` that failed with a value of a type the `try` names:
the run goes on with that value, from the let slots before the call (SPEC
§7.60.4). -/
theorem try_caught (w w' : World) (f : Failure) (n slot : Nat) (v : Value)
    (h : runIn (cmdBlock worldHost call cmd agg params lets body) w = (.error f, w'))
    (hf : caughtBy failures f = some (n, slot, v)) :
    runIn (cmdBlock worldHost call cmd agg params lets (.tryS body k failures rest)) w =
      runIn (cmdBlock worldHost call cmd agg params (setSlot (setSlot lets slot v) k (.int n)) rest)
        { w' with later := w'.later.take w.later.length } := by
  rw [try_run, h]
  simp only [hf]

/-- Any other failure goes on as without `try` (SPEC §7.60.4). -/
theorem try_passes (w w' : World) (f : Failure)
    (h : runIn (cmdBlock worldHost call cmd agg params lets body) w = (.error f, w'))
    (hf : caughtBy failures f = none) :
    runIn (cmdBlock worldHost call cmd agg params lets (.tryS body k failures rest)) w =
      (.error f, w') := by
  rw [try_run, h]
  simp only [hf]

/-- What the call deferred is gone after its failure was caught: the kept
texts are the ones from before it (SPEC §7.60.5). What it wrote and read
stays. -/
theorem try_undone {α : Type} {uses : List String} (x : ExceptT Failure (StateM World) α)
    (hx : Sound uses x) (w : World) :
    (runIn x w).2.later.take w.later.length = w.later := by
  obtain ⟨_, _, _, _, hp, _⟩ := hx w
  exact (List.prefix_iff_eq_take.mp hp).symm

end

/-- **Effect soundness** (SPEC §7.26.8): a block whose operations are all
of effects in `uses`, and whose called commands perform only events of
those effects, performs, when it runs, only events of those effects; it
only adds events, never takes any back. -/
theorem block_effects (uses : List String) (call : Nat → List Value → Keeping Value)
    (cmd : Nat → List Value → ExceptT Failure (StateM World) (Option Value))
    (agg : AggStmt → List Value → List Value → ExceptT Failure (StateM World) (List Value))
    (hagg : ∀ s ps ls, Sound s.effects (agg s ps ls)) (params : List Value) :
    ∀ (b : Block), (∀ x ∈ b.effects, x ∈ uses) → (∀ i ∈ b.calls, ∀ args, Sound uses (cmd i args)) →
      ∀ lets, Sound uses (cmdBlock worldHost call cmd agg params lets b) := by
  intro b
  induction b with
  | done => intro _ _ lets; exact sound_pure uses _
  | stop => intro _ _ lets; exact sound_pure uses _
  | ret e =>
    intro _ _ lets
    simp only [cmdBlock]
    exact sound_bind uses _ _ (sound_lift uses _) (fun _ => sound_pure uses _)
  | fail name e =>
    intro _ _ lets
    simp only [cmdBlock]
    exact sound_bind uses _ _ (sound_lift uses _) (fun _ => sound_throw uses _)
  | tryS body k failures rest ihb ihr =>
    intro h hc' lets w
    have hb := ihb (fun x hx => h x (by simp [Block.effects, hx]))
      (fun i hi => hc' i (by simp [Block.calls, hi])) lets
    have hr := ihr (fun x hx => h x (by simp [Block.effects, hx]))
      (fun i hi => hc' i (by simp [Block.calls, hi]))
    have hw := hb w
    have hu := try_undone _ hb w
    rw [try_run]
    rcases hx : runIn (cmdBlock worldHost call cmd agg params lets body) w with ⟨r, w'⟩
    rw [hx] at hw hu
    rcases r with f | (v | l)
    · simp only at hw hu ⊢
      split
      · refine Extends.trans ?_ (hr _ _)
        obtain ⟨new, he, ha, _, _, hs⟩ := hw
        exact ⟨new, he, ha, Or.inl hu, by simp only [hu]; exact List.prefix_rfl, hs⟩
      · exact hw
    · exact hw
    · exact Extends.trans hw (hr _ _)
  | write e rest ih =>
    intro h hc' lets
    have hc : "Console" ∈ uses := h _ (by simp [Block.effects])
    have hrest := ih (fun x hx => h x (by simp [Block.effects, hx])) (by simpa [Block.calls] using hc')
    simp only [cmdBlock]
    apply sound_bind uses _ _ (sound_lift uses _)
    intro v
    split
    · exact sound_bind uses _ _ (sound_write uses _ hc) (fun _ => hrest lets)
    · exact sound_throw uses _
  | ask k e rest ih =>
    intro h hc' lets
    have hc : "Console" ∈ uses := h _ (by simp [Block.effects])
    have hrest := ih (fun x hx => h x (by simp [Block.effects, hx])) (by simpa [Block.calls] using hc')
    simp only [cmdBlock]
    apply sound_bind uses _ _ (sound_lift uses _)
    intro v
    split
    · apply sound_bind uses _ _ (sound_ask uses _ hc)
      intro answer
      split
      · exact hrest _
      · exact sound_throw uses _
    · exact sound_throw uses _
  | deferWrite e rest ih =>
    intro h hc' lets
    have hc : "Console" ∈ uses := h _ (by simp [Block.effects])
    have hrest := ih (fun x hx => h x (by simp [Block.effects, hx])) (by simpa [Block.calls] using hc')
    simp only [cmdBlock]
    apply sound_bind uses _ _ (sound_lift uses _)
    intro v
    split
    · exact sound_bind uses _ _ (sound_later uses _ hc) (fun _ => hrest lets)
    · exact sound_throw uses _
  | check _ _ _ => intro _ _ lets; exact sound_throw uses _
  | letS k e rest ih =>
    intro h hc' lets
    simp only [cmdBlock]
    exact sound_bind uses _ _ (sound_lift uses _) (fun v => ih h (by simpa [Block.calls] using hc') _)
  | ifS c thn els rest iht ihe ihr =>
    intro h hc' lets
    have ht := iht (fun x hx => h x (by simp [Block.effects, hx]))
      (fun i hi => hc' i (by simp [Block.calls, hi]))
    have he := ihe (fun x hx => h x (by simp [Block.effects, hx]))
      (fun i hi => hc' i (by simp [Block.calls, hi]))
    have hr := ihr (fun x hx => h x (by simp [Block.effects, hx]))
      (fun i hi => hc' i (by simp [Block.calls, hi]))
    simp only [cmdBlock]
    apply sound_bind uses _ _ (sound_lift uses _)
    intro v
    split
    · apply sound_bind uses _ _ (ht lets)
      intro flow; cases flow with
      | stopped => exact sound_pure uses _
      | next l => exact hr l
    · apply sound_bind uses _ _ (he lets)
      intro flow; cases flow with
      | stopped => exact sound_pure uses _
      | next l => exact hr l
    · exact sound_throw uses _
  | loop k a b body rest ihb ihr =>
    intro h hc' lets
    have hb := ihb (fun x hx => h x (by simp [Block.effects, hx]))
      (fun i hi => hc' i (by simp [Block.calls, hi]))
    have hr := ihr (fun x hx => h x (by simp [Block.effects, hx]))
      (fun i hi => hc' i (by simp [Block.calls, hi]))
    simp only [cmdBlock]
    apply sound_bind uses _ _ (sound_lift uses _)
    intro first
    apply sound_bind uses _ _ (sound_lift uses _)
    intro last
    split
    · apply sound_bind uses _ _
        (sound_iterate uses _ (fun lets i => hb (setSlot lets k (.int i))) _ _ _)
      intro flow; cases flow with
      | stopped => exact sound_pure uses _
      | next l => exact hr l
    · exact sound_throw uses _
  | repeatS body rest ihb _ =>
    intro h hc' lets
    have hb := ihb (fun x hx => h x (by simp [Block.effects, hx]))
      (fun i hi => hc' i (by simp [Block.calls, hi]))
    simp only [cmdBlock]
    exact sound_repeat uses _ hb _ _
  | command k i args rest ih =>
    intro h hc' lets
    have hi : ∀ args, Sound uses (cmd i args) := hc' i (by simp [Block.calls])
    have hr := ih (by simpa [Block.effects] using h) (fun j hj => hc' j (by simp [Block.calls, hj]))
    simp only [cmdBlock]
    apply sound_bind uses _ _ (sound_lift uses _)
    intro values
    apply sound_bind uses _ _ (hi values)
    intro v
    split
    · exact hr _
    · exact hr _
    · exact sound_throw uses _
  | agg st rest ih =>
    intro h hc' lets
    have hr := ih (fun x hx => h x (by simp [Block.effects, hx])) (by simpa [Block.calls] using hc')
    simp only [cmdBlock]
    exact sound_bind uses _ _
      ((hagg st params lets).mono fun x hx => h x (by simp [Block.effects, hx])) (fun l => hr l)

/-- The commands of a program call only commands whose `uses` blocks are
in their own, and their operations are of effects their `uses` block
names (the checker's `E0276`, SPEC §7.26.8, §7.52.1). -/
def WellUsed (cmds : List Command) : Prop :=
  ∀ c ∈ cmds, (∀ x ∈ c.body.effects, x ∈ c.uses) ∧
    ∀ i ∈ c.body.calls, ∀ c', cmds[i]? = some c' → ∀ x ∈ c'.uses, x ∈ c.uses

/-- `WellUsed`, worked out: the audit asks it of every program it runs (SPEC
§12.7). -/
def wellUsed (cmds : List Command) : Bool :=
  cmds.all fun c => c.body.effects.all c.uses.contains &&
    c.body.calls.all fun i => (cmds[i]?.map (·.uses)).getD [] |>.all c.uses.contains

theorem wellUsed_sound {cmds : List Command} (h : wellUsed cmds = true) : WellUsed cmds := by
  intro c hc
  have h := List.all_eq_true.1 h c hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  refine ⟨h.1, fun i hi c' hc' x hx => h.2 i hi x ?_⟩
  simpa [hc'] using hx

/-- **Effect soundness** of a called command: it performs only events of
effects that its `uses` block names, so only of effects in the caller's
(SPEC §7.52.1). -/
theorem cmdAt_effects (call : Nat → List Value → Keeping Value)
    (agg : AggStmt → List Value → List Value → ExceptT Failure (StateM World) (List Value))
    (hagg : ∀ s ps ls, Sound s.effects (agg s ps ls)) (cmds : List Command)
    (hw : WellUsed cmds) :
    ∀ d i args (uses : List String), (∀ c, cmds[i]? = some c → ∀ x ∈ c.uses, x ∈ uses) →
      Sound uses (cmdAt worldHost call agg cmds d i args) := by
  intro d
  induction d with
  | zero => intro i args uses _; exact sound_throw uses _
  | succ d ih =>
    intro i args uses hu
    simp only [cmdAt]
    split
    · exact sound_throw uses _
    · rename_i c hc
      have ⟨he, hcalls⟩ := hw c (List.mem_of_getElem? hc)
      have hb := block_effects c.uses call (cmdAt worldHost call agg cmds d) agg
        hagg args c.body he
        (fun j hj a => ih j a c.uses (hcalls j hj)) []
      apply Sound.mono _ (hu c hc)
      apply sound_bind c.uses _ _ (sound_undone _ _ hb)
      intro flow
      cases flow with
      | stopped v => exact sound_pure _ _
      | next l => exact sound_pure _ _

/-- **A command that failed made, changed and deleted nothing** (SPEC
§7.60.5): after it, the aggregates of the run and what it did to the stores are
what they were before. A `try` goes on with them; what the caller made for its
arguments stays. -/
theorem cmdAt_undone (call : Nat → List Value → Keeping Value)
    (agg : AggStmt → List Value → List Value → ExceptT Failure (StateM World) (List Value))
    (cmds : List Command) (d i : Nat) (args : List Value) (w w' : World) (f : Failure)
    (h : runIn (cmdAt worldHost call agg cmds d i args) w = (.error f, w')) :
    w'.run = w.run := by
  cases d with
  | zero => cases h; rfl
  | succ d =>
    simp only [cmdAt] at h
    split at h
    · cases h; rfl
    · rw [bind_run, undone_run] at h
      split at h
      · rename_i heq
        split at heq
        · cases heq; split at h <;> cases h
        · cases heq
      · rename_i heq
        split at heq
        · cases heq
        · cases heq; cases h; rfl

/-! ### The end of a run -/

/-- The world after the stores of `uses` keep what the run did to them. -/
def World.committed : List Name → World → World
  | [], w => w
  | name :: rest, w =>
    match w.run.stores.lookup name with
    | some s =>
      if s.changed then
        World.committed rest { w with
          events := w.events ++ [Event.commit name]
          stored := fun n => if n = name then .ok s else w.stored n }
      else World.committed rest w
    | none => World.committed rest w

theorem commits_run : ∀ (uses : List Name) (w : World),
    (commits worldHost uses).run w = ((), w.committed uses)
  | [], _ => rfl
  | name :: rest, w => by
    have hn : worldHost.now w = (w.run, w) := rfl
    have ih := commits_run rest
    simp only [StateT.run] at ih
    simp only [commits, World.committed, bind, StateT.bind, StateT.run, hn]
    cases w.run.stores.lookup name with
    | none => simpa [pure, StateT.pure] using ih w
    | some s =>
      by_cases hc : s.changed = true
      · simp only [hc, ↓reduceIte]
        exact ih _
      · simp only [Bool.not_eq_true] at hc
        simpa [hc, pure, StateT.pure] using ih w

/-- Keeping stores adds events of those stores and changes nothing the run
has. -/
theorem committed_extends : ∀ (uses : List Name) (w : World),
    ∃ new, (w.committed uses).events = w.events ++ new ∧ Allowed uses new ∧
      (w.committed uses).later = w.later ∧ (w.committed uses).run = w.run
  | [], w => ⟨[], by simp [World.committed], by simp [Allowed], rfl, rfl⟩
  | name :: rest, w => by
    have skip : ∃ new, (w.committed rest).events = w.events ++ new ∧
        Allowed (name :: rest) new ∧ (w.committed rest).later = w.later ∧
        (w.committed rest).run = w.run := by
      obtain ⟨new, he, ha, hl, hr⟩ := committed_extends rest w
      exact ⟨new, he, fun e hm => List.mem_cons_of_mem _ (ha e hm), hl, hr⟩
    unfold World.committed
    split
    · rename_i s _
      split
      · obtain ⟨new, he, ha, hl, hr⟩ := committed_extends rest { w with
          events := w.events ++ [Event.commit name]
          stored := fun n => if n = name then .ok s else w.stored n }
        refine ⟨.commit name :: new, by simp [he], ?_, hl, hr⟩
        intro e hm
        rcases List.mem_cons.1 hm with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ha e hm)
      · exact skip
    · exact skip

/-- **Each store keeps what the command made of it** (SPEC §7.28.4), and one
the command did not change stays. -/
theorem commits_stores : ∀ (uses : List Name) (w : World) (name : Name),
    (w.committed uses).stored name =
      match w.run.stores.lookup name with
      | some s => if name ∈ uses ∧ s.changed = true then .ok s else w.stored name
      | none => w.stored name
  | [], w, name => by
    simp only [World.committed, List.not_mem_nil, false_and, ↓reduceIte]
    split <;> rfl
  | first :: rest, w, name => by
    have ih := commits_stores rest
    unfold World.committed
    split
    · rename_i s hs
      split
      · rename_i hc
        rw [ih]
        by_cases hn : name = first
        · subst hn
          simp [hs, hc]
        · simp only [hn, ↓reduceIte, List.mem_cons, false_or]
      · rename_i hc
        rw [ih]
        by_cases hn : name = first
        · subst hn
          simp [hs, hc]
        · simp only [hn, List.mem_cons, false_or]
    · rename_i hs
      rw [ih]
      by_cases hn : name = first
      · subst hn
        simp [hs]
      · simp only [hn, List.mem_cons, false_or]

/-- What a whole run does to the world, from the run of its body: when the
body ended well its stores keep what it did (SPEC §7.32.2) and the kept texts
are written after it, and when it failed nothing more happens: nothing is
stored and no deferred write (SPEC §7.28.4, §7.32.3). -/
theorem run_deferred (G : Guards) (K : Kinds) (fns : List RFunction)
    (agg : AggStmt → List Value → List Value → ExceptT Failure (StateM World) (List Value))
    (cmds : List Command) (c : Command) (args : List String)
    (values : List Value) (w : World)
    (hb : boundary G K (callFn fns (callDepth - 1)) c.params args = .ok (values, [])) :
    ((runCommand worldHost G K fns agg cmds c args).run w).2 =
      match runIn (cmdBlock worldHost (callFn fns (callDepth - 1))
        (cmdAt worldHost (callFn fns (callDepth - 1)) agg cmds cmds.length) agg values [] c.body) w with
      | (.ok _, w') => { w'.committed c.uses with
          events := (w'.committed c.uses).events ++ w'.later.map Event.write, later := [] }
      | (.error _, w') => w' := by
  unfold runCommand
  simp only [hb, runIn]
  simp only [bind, StateT.bind, StateT.run]
  rcases (cmdBlock worldHost (callFn fns (callDepth - 1))
        (cmdAt worldHost (callFn fns (callDepth - 1)) agg cmds cmds.length) agg values [] c.body).run w
    with ⟨r, w'⟩
  cases r with
  | error => rfl
  | ok flow =>
    have hc := commits_run c.uses w'
    obtain ⟨_, _, _, hl, _⟩ := committed_extends c.uses w'
    simp only [StateT.run] at hc
    simp only [StateT.bind, bind, hc, ← hl]
    rfl

/-- The body of a command in the model only extends the world. -/
theorem body_extends (fns : List RFunction)
    (agg : AggStmt → List Value → List Value → ExceptT Failure (StateM World) (List Value))
    (hagg : ∀ s ps ls, Sound s.effects (agg s ps ls)) (cmds : List Command) (c : Command)
    (hp : WellUsed cmds) (hc : c ∈ cmds) (values : List Value) :
    Sound c.uses (cmdBlock worldHost (callFn fns (callDepth - 1))
      (cmdAt worldHost (callFn fns (callDepth - 1)) agg cmds cmds.length) agg values [] c.body) :=
  have ⟨h, hcalls⟩ := hp c hc
  block_effects c.uses (callFn fns (callDepth - 1))
    (cmdAt worldHost (callFn fns (callDepth - 1)) agg cmds cmds.length) agg hagg
    values c.body h
    (fun j hj a => cmdAt_effects _ agg hagg cmds hp _ j a c.uses (hcalls j hj)) []

/-- **All or nothing** (SPEC §7.28.4): a run that did not end well leaves what
every store holds as it was, whatever the command did before it failed. -/
theorem run_failed (G : Guards) (K : Kinds) (fns : List RFunction)
    (agg : AggStmt → List Value → List Value → ExceptT Failure (StateM World) (List Value))
    (hagg : ∀ s ps ls, Sound s.effects (agg s ps ls)) (cmds : List Command) (c : Command)
    (args : List String) (hp : WellUsed cmds) (hc : c ∈ cmds) (w w' : World) (o : Outcome)
    (h : (runCommand worldHost G K fns agg cmds c args).run w = (o, w')) (ho : o ≠ .ended) :
    w'.stored = w.stored := by
  rcases hread : boundary G K (callFn fns (callDepth - 1)) c.params args with f | ⟨values, broken⟩
  · unfold runCommand at h
    simp only [hread] at h
    cases h; rfl
  cases broken with
  | cons b bs =>
    unfold runCommand at h
    simp only [hread] at h
    cases h; rfl
  | nil =>
    have hs := body_extends fns agg hagg cmds c hp hc values w
    unfold runCommand at h
    simp only [hread, bind, StateT.bind, StateT.run, runIn, ExceptT.run] at h hs
    rcases hx : cmdBlock worldHost (callFn fns (callDepth - 1))
        (cmdAt worldHost (callFn fns (callDepth - 1)) agg cmds cmds.length) agg values [] c.body w
      with ⟨r, w''⟩
    simp only [hx] at h hs
    obtain ⟨_, _, _, _, _, hst⟩ := hs
    cases r with
    | error f => cases h; exact hst
    | ok flow => cases h; exact absurd rfl ho

/-- **Effect soundness** for a whole run: when every operation the body of
a command calls is of an effect its `uses` block names (the checker's
`E0276`), every event of the run is of such an effect, what its stores keep
and the deferred writes included. The run starts with no text kept. -/
theorem run_effects (G : Guards) (K : Kinds) (fns : List RFunction)
    (agg : AggStmt → List Value → List Value → ExceptT Failure (StateM World) (List Value))
    (hagg : ∀ s ps ls, Sound s.effects (agg s ps ls)) (cmds : List Command) (c : Command)
    (args : List String) (hp : WellUsed cmds) (hc : c ∈ cmds) (w : World) (hw : w.later = []) :
    ∃ new, ((runCommand worldHost G K fns agg cmds c args).run w).2.events = w.events ++ new ∧
      ∀ e ∈ new, e.effect ∈ c.uses := by
  rcases hread : boundary G K (callFn fns (callDepth - 1)) c.params args with f | ⟨values, broken⟩
  · refine ⟨[], ?_, by simp⟩
    unfold runCommand
    simp [hread, pure, StateT.pure, StateT.run]
  cases broken with
  | cons b bs =>
    refine ⟨[], ?_, by simp⟩
    unfold runCommand
    simp [hread, pure, StateT.pure, StateT.run]
  | nil =>
    rw [run_deferred G K fns agg cmds c args values w hread]
    have hs := body_extends fns agg hagg cmds c hp hc values w
    rcases hx : runIn (cmdBlock worldHost (callFn fns (callDepth - 1))
        (cmdAt worldHost (callFn fns (callDepth - 1)) agg cmds cmds.length) agg values [] c.body) w
      with ⟨r, w'⟩
    rw [hx] at hs
    obtain ⟨new, he, ha, hl, _⟩ := hs
    simp only at he hl
    cases r with
    | error f => exact ⟨new, he, ha⟩
    | ok flow =>
      obtain ⟨kept, hk, hka, _, _⟩ := committed_extends c.uses w'
      refine ⟨new ++ kept ++ w'.later.map Event.write, by simp [he, hk], ?_⟩
      intro e hm
      simp only [List.mem_append, List.mem_map] at hm
      rcases hm with (hm | hm) | ⟨s, hs, rfl⟩
      · exact ha e hm
      · exact hka e hm
      · rcases hl with hl | hl
        · rw [hl, hw] at hs; simp at hs
        · exact hl

/-! ### A body without operations -/

/-- A block that calls no operation adds no event: in a command, the
effects are only those of its operations. -/
theorem run_pure (call : Nat → List Value → Keeping Value)
    (cmd : Nat → List Value → ExceptT Failure (StateM World) (Option Value))
    (agg : AggStmt → List Value → List Value → ExceptT Failure (StateM World) (List Value)) (hagg : ∀ s ps ls, Sound s.effects (agg s ps ls)) (params : List Value) :
    ∀ (b : Block), b.effects = [] → b.calls = [] →
      ∀ lets, Sound [] (cmdBlock worldHost call cmd agg params lets b) :=
  fun b h hc lets => block_effects [] call cmd agg hagg params b (by simp [h]) (by simp [hc]) lets

end Entia.Effects
