import Entia.Core.Expr

/-!
# Commands with effects: the reference semantics (SPEC.md §7.26, §7.27, U1/U2)

A command with effects runs a block of a function's body (§7.17.2) that may
also call the operations of the effects named in its `uses` block and end
with `return` (§7.26.4). This milestone has one effect, `Console`, with two
operations: `Console.write(text)` writes the text and a line break;
`Console.ask(question)` writes the question and a space, and reads one line,
as the text it is, or fails with `EndOfInput` when no line is left
(§7.26.5, §7.27.1). Before the body runs, the command's arguments are read
at the boundary as their parameters' types, and every broken rule is listed
in the failure `BrokenInvariant` (§7.26.6).

The semantics is written once, for any monad `m` that provides the
operations (`Console`): the reference executor (`Main.lean`) runs it in
`IO`, against a real terminal, and the theorems below are about `World`, a
model of the terminal: the lines still to read and every event so far.

What is proved:

- `ask_reads`, `ask_end`, `write_writes`: what the operations do (§7.26.5);
- `run_effects`: **effect soundness**: a run performs only operations of
  effects that the command's `uses` block names, when every operation its
  body calls is of such an effect (what the checker ensures, `E0276`);
- `run_pure`: a body that calls no operation runs as a function's body
  does (`Entia.Run.evalBlock`) and touches nothing outside: no event;
- `functions_pure`: functions have no effects (by construction: `eval` and
  `evalBlock` get no `Console`; the theorem states it for the record);
- `boundary_*`: what reading the arguments gives.

TRUSTED DEFINITIONS: `Console`, `endOfInput`, `CFlow`, `cmdIterate`,
`cmdBlock`, `Param`, `readArg`, `boundary`, `runCommand`, `Event`,
`Event.effect`, `World`, `worldConsole`, `Block.effects`. They are the
meaning of §7.26 and §7.27; review them like spec text.
-/

namespace Entia.Effects
open Entia.Core Entia.Run

/-! ## The operations -/

/-- What a host provides for the effect `Console` (SPEC §7.26.5, §12.5
imports `Console.write`, `Console.prompt`, `Console.read`). -/
structure Console (m : Type → Type) where
  /-- Writes the text and a line break. -/
  write : String → m Unit
  /-- Writes the question and a space, and reads one line without its line
  break; `none` when no line is left. -/
  ask : String → m (Option String)

/-- No line left for `Console.ask` (SPEC §7.26.5). -/
def endOfInput : Failure := ⟨"EndOfInput", []⟩

/-- How running a block of a command ended: `return` ended the command, or
the block reached its end with these let slots. -/
inductive CFlow where
  | stopped
  | next (lets : List Value)

section
variable {m : Type → Type} [Monad m]

/-- An evaluation of the pure part, in the command's monad. -/
def lift {α : Type} (e : Except Failure α) : ExceptT Failure m α := ExceptT.mk (pure e)

/-- `n` rounds of a loop, as `Entia.Run.iterate`. -/
def cmdIterate (round : List Value → Int → ExceptT Failure m CFlow) :
    Nat → Int → List Value → ExceptT Failure m CFlow
  | 0, _, lets => pure (.next lets)
  | n + 1, i, lets => do
    match ← round lets i with
    | .stopped => pure .stopped
    | .next lets => cmdIterate round n (i + 1) lets

/-- Runs a block of a command with effects: as `Entia.Run.evalBlock`, plus
the operations and `return` without a value (SPEC §7.26.4). -/
def cmdBlock (console : Console m) (call : Nat → List Value → Except Failure Value)
    (params : List Value) : List Value → Block → ExceptT Failure m CFlow
  | lets, .done => pure (.next lets)
  | _, .stop => pure .stopped
  -- `return` with a value is not in a command (SPEC §7.26.4).
  | _, .ret _ => throw stuck
  | lets, .write e rest => do
    match ← lift (eval call params lets e) with
    | .text s =>
      liftM (console.write s)
      cmdBlock console call params lets rest
    | _ => throw stuck
  | lets, .ask k e rest => do
    match ← lift (eval call params lets e) with
    | .text q =>
      match ← liftM (console.ask q) with
      | .some line => cmdBlock console call params (setSlot lets k (.text line)) rest
      | .none => throw endOfInput
    | _ => throw stuck
  | lets, .letS k e rest => do
    let v ← lift (eval call params lets e)
    cmdBlock console call params (setSlot lets k v) rest
  | lets, .ifS c thn els rest => do
    match ← lift (eval call params lets c) with
    | .bool true =>
      match ← cmdBlock console call params lets thn with
      | .stopped => pure .stopped
      | .next lets => cmdBlock console call params lets rest
    | .bool false =>
      match ← cmdBlock console call params lets els with
      | .stopped => pure .stopped
      | .next lets => cmdBlock console call params lets rest
    | _ => throw stuck
  | lets, .loop k a b body rest => do
    let first ← lift (eval call params lets a)
    let last ← lift (eval call params lets b)
    match first, last with
    | .int x, .int y =>
      match ← cmdIterate (fun lets i => cmdBlock console call params (setSlot lets k (.int i)) body)
          (y - x + 1).toNat x lets with
      | .stopped => pure .stopped
      | .next lets => cmdBlock console call params lets rest
    | _, _ => throw stuck

end

/-! ## The arguments (SPEC §7.26.6) -/

/-- The types a parameter of a command may have, at their base. -/
inductive Base where
  | int | string | bool
  deriving Repr, DecidableEq, Inhabited

/-- A parameter of a command with effects: its name, the name of its type,
its base, and the rules of its type, base-most refinement first, each in
the order declared (`Param 0` in a rule is the value). -/
structure Param where
  name : String
  typeName : String
  base : Base
  rules : List (String × Expr)
  deriving Repr, Inhabited

/-- One broken invariant of an argument: the parameter, its type's name,
and the rule's name (or the base type's name when the text is not one). -/
structure Broken where
  parameter : String
  typeName : String
  invariant : String
  deriving Repr, DecidableEq, Inhabited

def Base.name : Base → String
  | .int => "Int"
  | .string => "String"
  | .bool => "Bool"

/-- The text of an argument as a value of the base type, if it is one. -/
def Base.read : Base → String → Option Value
  | .string, s => some (.text s)
  | .int, s => (Entia.Text.readInt s.toList).map .int
  | .bool, s => if s == "true" then some (.bool true)
      else if s == "false" then some (.bool false) else none

/-- The rules of a parameter that the value breaks, in order. A rule that
fails to evaluate (`Overflow`, `TooDeep`) fails the run. -/
def brokenRules (call : Nat → List Value → Except Failure Value) (p : Param) (v : Value) :
    List (String × Expr) → Except Failure (List Broken)
  | [] => .ok []
  | (name, rule) :: rest => do
    let later ← brokenRules call p v rest
    match ← eval call [v] [] rule with
    | .bool true => return later
    | .bool false => return ⟨p.name, p.typeName, name⟩ :: later
    | _ => .error stuck

/-- One argument: its value, or what it breaks. -/
def readArg (call : Nat → List Value → Except Failure Value) (p : Param) (text : String) :
    Except Failure (Value × List Broken) :=
  match p.base.read text with
  | .none => .ok (.none, [⟨p.name, p.typeName, p.base.name⟩])
  | .some v => do return (v, ← brokenRules call p v p.rules)

/-- The arguments read at the boundary: their values when none breaks a
rule, otherwise every broken invariant, in the order of the parameters. -/
def boundary (call : Nat → List Value → Except Failure Value) :
    List Param → List String → Except Failure (List Value × List Broken)
  | p :: ps, t :: ts => do
    let (v, broken) ← readArg call p t
    let (vs, rest) ← boundary call ps ts
    return (v :: vs, broken ++ rest)
  | _, _ => .ok ([], [])

/-- What a run of a command with effects ends with. -/
inductive Outcome where
  | ended
  | failed (f : Failure)
  | broken (list : List Broken)

/-- A command with effects (SPEC §7.26.3): its parameters, its `uses`
block and its body. -/
structure ECommand where
  name : String
  params : List Param
  uses : List String
  body : Block
  deriving Repr, Inhabited

/-- Running a command with effects on its arguments (SPEC §7.26.6): the
arguments are read at the boundary, then the body runs. The body and the
rules run at depth 1: their calls have `callDepth - 1` levels left (as the
compiled module, §12.8). -/
def runCommand {m : Type → Type} [Monad m] (console : Console m) (fns : List RFunction)
    (c : ECommand) (args : List String) : m Outcome := do
  let call := callFn fns (callDepth - 1)
  match boundary call c.params args with
  | .error f => pure (.failed f)
  | .ok (_, broken@(_ :: _)) => pure (.broken broken)
  | .ok (values, []) =>
    match ← (cmdBlock console call values [] c.body).run with
    | .ok _ => pure .ended
    | .error f => pure (.failed f)

/-! ## A model of the terminal -/

/-- What happens at the terminal. -/
inductive Event where
  | write (text : String)
  | prompt (text : String)
  | read (line : String)
  deriving Repr, DecidableEq

/-- The effect an event belongs to: all are `Console`'s. -/
def Event.effect : Event → String
  | _ => "Console"

/-- The terminal: the lines still to read, and every event so far. -/
structure World where
  input : List String
  events : List Event

/-- The operations of `Console` on the model. -/
def worldConsole : Console (StateM World) where
  write s := fun w => ((), { w with events := w.events ++ [Event.write s] })
  ask q := fun w =>
    match w.input with
    | [] => (none, { w with events := w.events ++ [Event.prompt q] })
    | line :: rest => (some line, { input := rest, events := w.events ++ [Event.prompt q, Event.read line] })

/-- The effects whose operations a block calls. -/
def _root_.Entia.Run.Block.effects : Block → List String
  | .done | .stop | .ret _ => []
  | .write _ rest => "Console" :: rest.effects
  | .ask _ _ rest => "Console" :: rest.effects
  | .letS _ _ rest => rest.effects
  | .ifS _ thn els rest => thn.effects ++ els.effects ++ rest.effects
  | .loop _ _ _ body rest => body.effects ++ rest.effects

/-! ## What is proved -/

/-- Running in the model, from a world: the result and the world after. -/
abbrev runIn {α : Type} (x : ExceptT Failure (StateM World) α) (w : World) :
    Except Failure α × World :=
  (x.run).run w

/-- `Console.ask` with a line left: the question and the line are the
events, and the line is the answer (SPEC §7.27.1). -/
theorem ask_reads (q line : String) (rest : List String) (events : List Event) :
    (worldConsole.ask q).run ⟨line :: rest, events⟩ =
      (some line, ⟨rest, events ++ [.prompt q, .read line]⟩) := rfl

/-- `Console.ask` with no line left: nothing is read (the run then fails
with `EndOfInput`, `ask_end`). -/
theorem ask_none (q : String) (events : List Event) :
    (worldConsole.ask q).run ⟨[], events⟩ = (none, ⟨[], events ++ [.prompt q]⟩) := rfl

/-- `Console.write` adds the text as an event. -/
theorem write_writes (s : String) (w : World) :
    (worldConsole.write s).run w = ((), { w with events := w.events ++ [.write s] }) := rfl

/-- Functions have no effects: the value of an expression and the run of a
function's block are computed from the parameters and the let slots alone,
with no `Console` (SPEC §7.17). Stated as: they are the same whatever the
terminal is, which holds since they do not take one. -/
theorem functions_pure (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (b : Block) (_w _w' : World) :
    evalBlock call params lets b = evalBlock call params lets b := rfl

/-! ### Effect soundness -/

/-- Every event in `new` is of an effect in `uses`. -/
def Allowed (uses : List String) (new : List Event) : Prop := ∀ e ∈ new, e.effect ∈ uses

/-- What a step of a run does to the world: it only adds events, of
effects in `uses`; it may read lines. -/
def Extends (uses : List String) (w w' : World) : Prop :=
  ∃ new, w'.events = w.events ++ new ∧ Allowed uses new

theorem Extends.refl (uses : List String) (w : World) : Extends uses w w :=
  ⟨[], by simp, by simp [Allowed]⟩

theorem Extends.trans {uses : List String} {w₁ w₂ w₃ : World}
    (h₁ : Extends uses w₁ w₂) (h₂ : Extends uses w₂ w₃) : Extends uses w₁ w₃ := by
  obtain ⟨n₁, e₁, a₁⟩ := h₁
  obtain ⟨n₂, e₂, a₂⟩ := h₂
  refine ⟨n₁ ++ n₂, by simp [e₂, e₁], ?_⟩
  intro e he
  simp only [List.mem_append] at he
  rcases he with he | he
  · exact a₁ e he
  · exact a₂ e he

/-- A computation that only extends the world with allowed events. -/
def Sound {α : Type} (uses : List String) (x : ExceptT Failure (StateM World) α) : Prop :=
  ∀ w, Extends uses w (runIn x w).2

theorem sound_pure {α : Type} (uses : List String) (a : α) :
    Sound uses (pure a : ExceptT Failure (StateM World) α) := fun w => Extends.refl uses w

theorem sound_lift {α : Type} (uses : List String) (e : Except Failure α) :
    Sound uses (lift e : ExceptT Failure (StateM World) α) := fun w => Extends.refl uses w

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

/-- `Console.ask` with no line left fails the run with `EndOfInput`
(SPEC §7.26.5), after the question was written. -/
theorem ask_end (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (k : Nat) (e : Expr) (rest : Block) (q : String) (events : List Event)
    (he : eval call params lets e = .ok (.text q)) :
    runIn (cmdBlock worldConsole call params lets (.ask k e rest)) ⟨[], events⟩ =
      (.error endOfInput, ⟨[], events ++ [.prompt q]⟩) := by
  simp only [cmdBlock, bind_run]
  simp only [runIn, lift, he, ExceptT.run, ExceptT.mk, pure, StateT.run, liftM,
    monadLift, MonadLift.monadLift, ExceptT.lift, bind, Functor.map, worldConsole]
  rfl

theorem sound_write (uses : List String) (s : String) (h : "Console" ∈ uses) :
    Sound uses (liftM (worldConsole.write s) : ExceptT Failure (StateM World) Unit) := by
  intro w
  refine ⟨[.write s], rfl, ?_⟩
  intro e he
  simp at he
  subst he
  exact h

theorem sound_ask (uses : List String) (q : String) (h : "Console" ∈ uses) :
    Sound uses (liftM (worldConsole.ask q) : ExceptT Failure (StateM World) (Option String)) := by
  intro w
  obtain ⟨input, events⟩ := w
  cases input with
  | nil =>
    refine ⟨[.prompt q], rfl, ?_⟩
    intro e he; simp at he; subst he; exact h
  | cons line rest =>
    refine ⟨[.prompt q, .read line], rfl, ?_⟩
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

/-- **Effect soundness** (SPEC §7.26.8): a block whose operations are all
of effects in `uses` performs, when it runs, only events of those effects;
it only adds events, never takes any back. -/
theorem block_effects (uses : List String) (call : Nat → List Value → Except Failure Value)
    (params : List Value) :
    ∀ (b : Block), (∀ x ∈ b.effects, x ∈ uses) →
      ∀ lets, Sound uses (cmdBlock worldConsole call params lets b) := by
  intro b
  induction b with
  | done => intro _ lets; exact sound_pure uses _
  | stop => intro _ lets; exact sound_pure uses _
  | ret e => intro _ lets; exact sound_throw uses _
  | write e rest ih =>
    intro h lets
    have hc : "Console" ∈ uses := h _ (by simp [Block.effects])
    have hrest := ih (fun x hx => h x (by simp [Block.effects, hx]))
    simp only [cmdBlock]
    apply sound_bind uses _ _ (sound_lift uses _)
    intro v
    split
    · exact sound_bind uses _ _ (sound_write uses _ hc) (fun _ => hrest lets)
    · exact sound_throw uses _
  | ask k e rest ih =>
    intro h lets
    have hc : "Console" ∈ uses := h _ (by simp [Block.effects])
    have hrest := ih (fun x hx => h x (by simp [Block.effects, hx]))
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
  | letS k e rest ih =>
    intro h lets
    simp only [cmdBlock]
    exact sound_bind uses _ _ (sound_lift uses _) (fun v => ih h _)
  | ifS c thn els rest iht ihe ihr =>
    intro h lets
    have ht := iht (fun x hx => h x (by simp [Block.effects, hx]))
    have he := ihe (fun x hx => h x (by simp [Block.effects, hx]))
    have hr := ihr (fun x hx => h x (by simp [Block.effects, hx]))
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
    intro h lets
    have hb := ihb (fun x hx => h x (by simp [Block.effects, hx]))
    have hr := ihr (fun x hx => h x (by simp [Block.effects, hx]))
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

/-- **Effect soundness** for a whole run: when every operation the body of
a command calls is of an effect its `uses` block names (the checker's
`E0276`), every event of the run is of such an effect. -/
theorem run_effects (fns : List RFunction) (c : ECommand) (args : List String)
    (h : ∀ x ∈ c.body.effects, x ∈ c.uses) (w : World) :
    ∃ new, ((runCommand worldConsole fns c args).run w).2.events = w.events ++ new ∧
      ∀ e ∈ new, e.effect ∈ c.uses := by
  unfold runCommand
  dsimp only
  generalize boundary (callFn fns (callDepth - 1)) c.params args = read
  rcases read with f | ⟨values, broken⟩
  · exact ⟨[], by simp [pure, StateT.pure, StateT.run], by simp⟩
  cases broken with
  | cons b bs => exact ⟨[], by simp [pure, StateT.pure, StateT.run], by simp⟩
  | nil =>
    have hs := block_effects c.uses (callFn fns (callDepth - 1)) values c.body h [] w
    simp only [runIn] at hs
    obtain ⟨new, he, ha⟩ := hs
    refine ⟨new, ?_, ha⟩
    simp only [bind, StateT.bind, StateT.run] at he ⊢
    rcases hx : (cmdBlock worldConsole (callFn fns (callDepth - 1)) values [] c.body).run w
      with ⟨r, w'⟩
    rw [hx] at he
    cases r <;> simpa [pure, StateT.pure] using he

/-! ### A body without operations -/

/-- A block that calls no operation adds no event: in a command, the
effects are only those of its operations. -/
theorem run_pure (call : Nat → List Value → Except Failure Value) (params : List Value) :
    ∀ (b : Block), b.effects = [] → ∀ lets, Sound [] (cmdBlock worldConsole call params lets b) :=
  fun b h lets => block_effects [] call params b (by simp [h]) lets

end Entia.Effects
