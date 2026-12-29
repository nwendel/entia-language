import Entia.Core.Body
import Entia.Core.Effects
import Entia.Core.Results

/-!
# Aggregates, entities and stores in a command (SPEC.md §7.16, §7.28, §7.54, §12.2)

There is one kind of command (PLAN.md, "one kind of command"): its body is
a block of `Entia.Run.Block`, run by `Entia.Effects.runCommand`, and its
statements about aggregates and entities, the operations of the stores among
them (`AggStmt`), run here:

- `let x := e`, where `e` gives a new aggregate, such as
  `Order.create(args)`: the slot holds it. A constructor is a function like
  any other, whose call makes an aggregate wherever it is written
  (`Makes.made`, §12.4).
- `x.action(args)` runs the body of the action on the aggregate in `x`
  (§12.3, `runAction`); its result replaces it. After a deletion the
  aggregate is gone: the slot holds `none`
  (§12.2, §7.25.2).

- `withIdentity(unidentified, e)` gives an `Unidentified<...>` its identity
  (§7.34.7); one without is a value of a type of its own, with `none` for its
  identity.
- An operation of a store (§7.28.3) works on what the run has of that store,
  read when it is first used (`opened`); what `get` and `all` give is checked
  against every invariant of its type (§7.37). An action changes the aggregate
  in its slot, and what `get` and `all` give from then on (`changed`, `asNow`);
  a store gets it when it is given to `save`.

An aggregate in a let slot is a `Value.entity` with the aggregate's name,
its fields and its dimensions, the shape of `AggVal`
(`AggVal.toValue`, `Value.toAgg` in `Body.lean`).

What is proved besides `fail_unchanged` and effect soundness
(`run_effects_commands`): `run_failed_commands`, a run that failed leaves every
store as it was.

TRUSTED DEFINITIONS: `Owner`, `AggProgram`, `isNow`, `aggStep`, `opened`,
`keep`, `asked`, `settled`, `asNow`, `changedIn`, `changed`, `notFound`, `alreadyStored`, `brokenDatabase`,
`shallow`, `storable`, `told`, `brokenInvariant`, `given`, `storeStep` and `aggRun`.
They are the meaning of §12.2 for statements about aggregates and entities, and
of §7.28 and §7.34; review them like spec text.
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
structure AggProgram where
  owners : List Owner := []
  /-- What is declared, for what a store keeps (SPEC §7.28.6). -/
  kinds : Kinds := {}
  /-- What a store gives must keep (SPEC §7.37). -/
  guards : Entia.Results.Guards := []
  deriving Inhabited

/-- The aggregate the run made that this one is, is this now, or gone (§12.4).
One that no constructor of the run gave, or that a store holds, is in no
result. -/
def isNow (holder : Holder) (now : Option Value) : Keeping Unit := fun held =>
  .ok ((), match holder with
    | .run n => held.setIfInBounds (n - 1) now
    | _ => held)

/-- One statement about aggregates or entities of a command, on its
parameters and let slots: the let slots after it, or its failure, which
ends the command (§12.2). Its arguments are worked out first, in order. -/
def aggStep (call : Nat → List Value → Keeping Value) (p : AggProgram) :
    AggStmt → List Value → List Value → Keeping (List Value)
  | .make k e, params, lets => do
    return setSlot lets k (← eval call params lets e)
  | .act k o x args, params, lets => do
    let vs ← args.mapM (eval call params lets)
    let r := p.owners.getD o {}
    match (lets.getD k .none).toAgg with
    -- Ruled out by the checker: an action is called on a let that holds
    -- an aggregate (`E0240`, `E0244`).
    | none => stop stuck
    | some before =>
      match ← runAction call r.toREntity (r.actions.getD x {}) before vs with
      | some after =>
        isNow before.holder (some (after.toValue r.name))
        return setSlot lets k (after.toValue r.name)
      | none =>
        isNow before.holder none
        return setSlot lets k .none
  | .identify k source o e, params, lets => do
    let identity ← eval call params lets e
    let r := p.owners.getD o {}
    let v := (lets.getD source .none).toEnt
    let v := Value.entity r.name (v.fields.set r.key identity) v.dims v.holder
    isNow v.toEnt.holder (some v)
    return setSlot lets k v
  -- What needs a store is `Entia.Effects.storeStep`.
  | _, _, _ => stop stuck

/-- `fail_unchanged`, for one action (§7.15): an action that fails gives
the statement its failure and no let slots, so nothing it built is ever
seen. -/
theorem fail_unchanged_act (call : Nat → List Value → Keeping Value) (p : AggProgram)
    (k o x : Nat) (args : List Expr) (params lets : List Value) (vs : List Value)
    (before : AggVal) (f : Failure) (held held' : Held)
    (hargs : args.mapM (eval call params lets) held = .ok (vs, held'))
    (hk : (lets.getD k .none).toAgg = some before)
    (hf : runAction call (p.owners.getD o {}).toREntity ((p.owners.getD o {}).actions.getD x {}) before vs held' =
      .error f) :
    aggStep call p (.act k o x args) params lets held = .error f := by
  simp only [aggStep, hk, bind, StateT.bind, hargs, Except.bind, hf]

end Entia.Run

namespace Entia.Effects
open Entia.Core Entia.Run

section
variable {m : Type → Type} [Monad m]

/-- The store cannot be read (SPEC §7.28.6). No `try` catches it: it has no
value. -/
def brokenDatabase (reason : String) : Failure :=
  { name := "BrokenDatabase", fields := [("reason", .text reason)] }

/-- A store has none with this identity (SPEC §7.28.3). -/
def notFound (r : Owner) (identity : Value) : Failure :=
  let name := s!"NotFound<Identity<{r.name}>>"
  { name, value := some (.record name [identity]) }

/-- A store has one with this identity (SPEC §7.28.3). -/
def alreadyStored (r : Owner) (identity : Value) : Failure :=
  let name := s!"AlreadyStored<Identity<{r.name}>>"
  { name, value := some (.record name [identity]) }

/-- What the operation gave breaks these (SPEC §7.37.2). -/
def brokenInvariant (operation : String) (es : List Entia.Results.Entry) : Failure :=
  let name := "BrokenInvariant"
  { name, value := some (.record name [.list (es.map fun e => .record "BrokenRule"
      [.text operation, (e.at.identity.map (Value.some <| .text ·)).getD .none,
        if e.at.path == "" then .none else .some (.text e.at.path),
        .text (written e.type), .text e.invariant])]) }

/-- What a store says of itself, or why the run cannot go on. -/
def orBroken {α : Type} : Except String α → ExceptT Failure m α
  | .ok a => pure a
  | .error reason => throw (brokenDatabase reason)

/-- An aggregate that a store can hold: its file puts it in the list of its type,
in one object, and may nest no deeper than that (SPEC §7.28.6). -/
def shallow (d : Data) : ExceptT Failure m Data :=
  if d.levels + 2 ≤ fileLevels then pure d else throw tooDeep

/-- One that a store has can be saved to it. -/
def storable (p : AggProgram) (v : Ent) : ExceptT Failure m Unit :=
  match v.holder with
  | .store _ => do let _ ← shallow (write p.kinds v.toValue)
  | _ => pure ()

/-- The store that has an aggregate is told of a change once the action that made
it has ended. -/
def told (p : AggProgram) (s : AggStmt) (lets : List Value) : ExceptT Failure m (List Value) := do
  match s with
  | .act k .. => storable p (lets.getD k .none).toEnt
  | _ => pure ()
  return lets

/-- The store of this effect holds this now, in the run (SPEC §7.28.4). -/
def keep (host : Host m) (store : Name) (s : Store) : ExceptT Failure m Unit := do
  let run ← liftM host.now
  liftM (host.set { run with stores := setNamed store s run.stores })

/-- What the store of this effect holds now: it is read when the run first uses
it (SPEC §7.28.5). -/
def opened (host : Host m) (store : Name) : ExceptT Failure m Store := do
  match (← liftM host.now).stores.lookup store with
  | some s => return s
  | none => do
    let s ← orBroken (← liftM (host.outside store))
    keep host store s
    return s

/-- How a store is asked for the aggregates of a type (SPEC §7.33.6). -/
def asked (p : AggProgram) (r : Owner) : Asked :=
  ⟨written r.name, ((p.kinds.shape r.name).fields.getD r.key ⟨"", .bool⟩).name⟩

/-- What the store has with this identity is what the run made of it, or is
gone. -/
def settled (store : Name) (a : Asked) (key : Data) (run : Run) : Run :=
  { run with changes := run.changes.filter fun (s, b, now) => !(s == store && b == a && a.is key now) }

/-- An aggregate a store has, as the run has it (SPEC §7.28.2). -/
def asNow (run : Run) (store : Name) (a : Asked) (d : Data) : Data :=
  match run.changes.find? fun (s, b, now) => s == store && b == a && a.is (a.of now) d with
  | some (_, _, now) => now
  | none => d

/-- `now` is what the run made of the aggregate with its identity that `store`
has, when it has one. -/
def changedIn (a : Asked) (now : Data) (store : Name) (run : Run) : Run :=
  match run.stores.lookup store with
  | some s =>
    match s.has a (a.of now) with
    | .ok true =>
      let run := settled store a (a.of now) run
      { run with changes := (store, a, now) :: run.changes }
    | _ => run
  | none => run

/-- An aggregate as an action left it: who gets it again from a store that has
it gets this (SPEC §7.28.2). -/
def changed (p : AggProgram) (r : Owner) (v : Ent) (run : Run) : Run :=
  match v.holder with
  | .store name => changedIn (asked p r) (write p.kinds v.toValue) name run
  | _ => run

/-- The value of an aggregate's type that a store gives (SPEC §7.28.6), which
the store holds. -/
def given (p : AggProgram) (r : Owner) (store : Name) (d : Data) : Except String Value := do
  let path := (asked p r).type ++ "/" ++ ((asked p r).of d).compact
  let v := (← read p.kinds (.entityRef r.name) path d).toEnt
  return .entity r.name v.fields v.dims (.store store)

/-- One operation of a store (SPEC §7.28.3): the let slots after it. What it is
given is worked out first. -/
def storeStep (host : Host m) (fns : List RFunction) (p : AggProgram) :
    AggStmt → List Value → List Value → ExceptT Failure m (List Value)
  | .insert store k o, _, lets => do
    let r := p.owners.getD o {}
    let v := (lets.getD k .none).toEnt
    let identity := v.fields.getD r.key .none
    let s ← opened host store
    if ← orBroken (s.has (asked p r) (write p.kinds identity)) then throw (alreadyStored r identity)
    stored store r s k { v with holder := v.holder.given store } v.holder lets
  | .save store k o, _, lets => do
    let r := p.owners.getD o {}
    let v := (lets.getD k .none).toEnt
    let identity := v.fields.getD r.key .none
    let s ← opened host store
    if ← orBroken (s.has (asked p r) (write p.kinds identity)) then
      stored store r s k { v with holder := v.holder.given store } v.holder lets
    else throw (notFound r identity)
  | .assign store k source o, _, lets => do
    let r := p.owners.getD o {}
    let v := (lets.getD source .none).toEnt
    let s ← opened host store
    let n ← orBroken (s.next (asked p r))
    let fields := v.fields.set r.key (.int n)
    stored store r s k { v with name := r.name, fields, holder := .store store } v.holder lets
  | .get store k o e, params, lets => do
    let r := p.owners.getD o {}
    let identity ← lift host (eval call params lets e)
    let s ← opened host store
    match ← orBroken (s.one (asked p r) (write p.kinds identity)) with
    | none => throw (notFound r identity)
    | some d =>
      let v ← orBroken (given p r store (asNow (← liftM host.now) store (asked p r) d))
      checked s!"{store}.get" (.named r.name) v
      return setSlot lets k v
  | .exist store k o e, params, lets => do
    let r := p.owners.getD o {}
    let identity ← lift host (eval call params lets e)
    let s ← opened host store
    return setSlot lets k (.bool (← orBroken (s.has (asked p r) (write p.kinds identity))))
  | .all store k o, _, lets => do
    let r := p.owners.getD o {}
    let s ← opened host store
    let ds ← orBroken (s.all (asked p r))
    let run ← liftM host.now
    let vs ← orBroken (ds.mapM fun d => given p r store (asNow run store (asked p r) d))
    checked s!"{store}.all" (.list (.named r.name)) (.list vs)
    return setSlot lets k (.list vs)
  | .delete store k o, _, lets => do
    let r := p.owners.getD o {}
    let identity := (lets.getD k .none).toEnt.fields.getD r.key .none
    let s ← opened host store
    match ← orBroken (s.take (asked p r) (write p.kinds identity)) with
    | none => throw (notFound r identity)
    | some s =>
      keep host store s
      settle store r identity
      return setSlot lets k .none
  -- What needs no store is `Entia.Run.aggStep`.
  | _, _, _ => throw stuck
where
  call := callFn fns (callDepth - 1)
  /-- The store holds `v` as it is now, and it is in no result. -/
  stored (store : Name) (r : Owner) (s : Store) (k : Nat) (v : Ent) (before : Holder)
      (lets : List Value) : ExceptT Failure m (List Value) := do
    lift host (isNow before none)
    keep host store (← orBroken (s.put (asked p r) (← shallow (write p.kinds v.toValue))))
    settle store r (v.fields.getD r.key .none)
    return setSlot lets k v.toValue
  settle (store : Name) (r : Owner) (identity : Value) : ExceptT Failure m Unit := do
    let run ← liftM host.now
    liftM (host.set (settled store (asked p r) (write p.kinds identity) run))
  /-- What comes from outside is checked before the command sees it. -/
  checked (operation : String) (t : Entia.Results.CTy) (v : Value) : ExceptT Failure m Unit := do
    match Entia.Results.check p.guards p.kinds (callFn fns (callDepth - 1)) t v with
    | .ok [] => return ()
    | .ok es => throw (brokenInvariant operation es)
    | .error f => throw f

/-- One statement about aggregates, entities or a store of a command: the let
slots after it. `step` is how each is run: as it is, or with a record of it
(the trace, §12.4, and the audit, §12.7). -/
def aggRun (host : Host m) (fns : List RFunction) (p : AggProgram)
    (step : AggStmt → List Value → ExceptT Failure m (List Value) → ExceptT Failure m (List Value))
    (s : AggStmt) (params lets : List Value) : ExceptT Failure m (List Value) := do
  let after ← step s lets (match s with
    | .make .. | .identify .. => lift host (aggStep (callFn fns (callDepth - 1)) p s params lets)
    | .act k o .. => do
      let lets ← lift host (aggStep (callFn fns (callDepth - 1)) p s params lets)
      let run ← liftM host.now
      liftM (host.set (changed p (p.owners.getD o {}) (lets.getD k .none).toEnt run))
      return lets
    | _ => storeStep host fns p s params lets)
  told p s after

end

/-- `aggRun` in the model. -/
def aggWorld (fns : List RFunction) (p : AggProgram) :
    AggStmt → List Value → List Value → ExceptT Failure (StateM World) (List Value) :=
  aggRun worldHost fns p fun _ _ step => step

theorem sound_now {uses : List String} :
    Sound uses (liftM worldHost.now : ExceptT Failure (StateM World) Run) :=
  fun w => Extends.refl uses w

theorem sound_set {uses : List String} (run : Run) :
    Sound uses (liftM (worldHost.set run) : ExceptT Failure (StateM World) Unit) :=
  fun _ => ⟨[], by simp [show ∀ (w : World), (runIn (liftM (worldHost.set run) :
    ExceptT Failure (StateM World) Unit) w).2 = { w with run } from fun _ => rfl],
    by simp [Allowed], Or.inl rfl, List.prefix_rfl, rfl⟩

theorem sound_outside {uses : List String} {store : Name} (h : store ∈ uses) :
    Sound uses (liftM (worldHost.outside store) :
      ExceptT Failure (StateM World) (Except String Store)) :=
  fun _ => ⟨[.opened store], rfl, by simpa [Allowed, Event.effect] using h, Or.inl rfl,
    List.prefix_rfl, rfl⟩

theorem sound_orBroken {uses : List String} {α : Type} (x : Except String α) :
    Sound uses (orBroken x : ExceptT Failure (StateM World) α) := by
  cases x
  · exact sound_throw uses _
  · exact sound_pure uses _

theorem sound_shallow {uses : List String} (d : Data) :
    Sound uses (shallow d : ExceptT Failure (StateM World) Data) := by
  unfold shallow
  split
  · exact sound_pure uses _
  · exact sound_throw uses _

theorem sound_storable {uses : List String} (p : AggProgram) (v : Ent) :
    Sound uses (storable p v : ExceptT Failure (StateM World) Unit) := by
  unfold storable
  split
  · exact sound_bind uses _ _ (sound_shallow _) fun _ => sound_pure uses _
  · exact sound_pure uses _

theorem sound_told {uses : List String} (p : AggProgram) (s : AggStmt) (lets : List Value) :
    Sound uses (told p s lets : ExceptT Failure (StateM World) (List Value)) := by
  unfold told
  split
  · exact sound_bind uses _ _ (sound_storable _ _) fun _ => sound_pure uses _
  · exact sound_bind uses _ _ (sound_pure uses _) fun _ => sound_pure uses _

theorem sound_keep {uses : List String} (store : Name) (s : Store) :
    Sound uses (keep worldHost store s) :=
  sound_bind uses _ _ sound_now fun _ => sound_set _

theorem sound_opened {uses : List String} {store : Name} (h : store ∈ uses) :
    Sound uses (opened worldHost store) := by
  refine sound_bind uses _ _ sound_now fun run => ?_
  split
  · exact sound_pure uses _
  · exact sound_bind uses _ _ (sound_outside h) fun _ =>
      sound_bind uses _ _ (sound_orBroken _) fun _ =>
        sound_bind uses _ _ (sound_keep _ _) fun _ => sound_pure uses _

/-- `Sound`, from the parts of a computation. -/
macro "sound" : tactic => `(tactic| repeat' with_reducible first
  | exact sound_pure _ _
  | exact sound_throw _ _
  | exact sound_lift _ _
  | exact sound_orBroken _
  | exact sound_shallow _
  | exact sound_told _ _ _
  | exact sound_keep _ _
  | exact sound_now
  | exact sound_set _
  | exact sound_opened (by simp)
  | refine sound_bind _ _ _ ?_ fun _ => ?_
  | split)

/-- A statement about aggregates, entities or a store does nothing outside but
read the store it names. -/
theorem aggWorld_sound (fns : List RFunction) (p : AggProgram) :
    ∀ s ps ls, Sound s.effects (aggWorld fns p s ps ls) := by
  intro s ps ls
  unfold aggWorld aggRun
  cases s <;>
    simp only [storeStep, storeStep.stored, storeStep.settle, storeStep.checked,
      AggStmt.effects] <;>
    sound

/-- What a computation on the aggregates of the run does to no store. -/
theorem lift_keeps_stores {α : Type} (e : Keeping α) (w : World) :
    (runIn (lift worldHost e) w).2.run.stores = w.run.stores := by
  have : runIn (lift worldHost e) w = match e w.run.held with
      | .ok (v, held) => (.ok v, { w with run := { w.run with held } })
      | .error f => (.error f, w) := by
    show (match e w.run.held with
      | .ok (v, held) => _
      | .error f => throw f : ExceptT Failure (StateM World) α).run w = _
    cases e w.run.held <;> rfl
  rw [this]
  cases e w.run.held <;> rfl

/-- What the run keeps in mind of a change is in no store. -/
theorem changedIn_stores (a : Asked) (now : Data) (store : Name) (run : Run) :
    (changedIn a now store run).stores = run.stores := by
  unfold changedIn
  split
  · split <;> rfl
  · rfl

theorem changed_stores (p : AggProgram) (r : Owner) (v : Ent) (run : Run) :
    (changed p r v run).stores = run.stores := by
  unfold changed
  split
  · exact changedIn_stores _ _ _ _
  · rfl

/-- What one store gives does not follow from what another has. -/
theorem asNow_other {a : Asked} {now d : Data} {store first : Name} (run : Run)
    (h : first ≠ store) :
    asNow (changedIn a now first run) store a d = asNow run store a d := by
  have hb : (first == store) = false := by simpa using h
  unfold changedIn
  split
  · split
    · simp only [asNow, settled, List.find?_cons, hb, Bool.false_and, List.find?_filter]
      congr 2
      funext ⟨s, b, n⟩
      by_cases hs : s = store
      · subst hs
        rw [Bool.eq_iff_iff]
        simp [Ne.symm h]
      · simp [hs]
    · rfl
  · rfl

/-- **An aggregate got again is as the command left it** (SPEC §7.28.2): after an
action on one of `store`, that store gives what the action made of it,
for every aggregate `d` it has with that identity. -/
theorem asNow_changed (p : AggProgram) (r : Owner) (v : Ent) (run : Run)
    (store : Name) (s : Store) (d : Data) (hv : v.holder = .store store)
    (hl : run.stores.lookup store = some s)
    (hh : s.has (asked p r) ((asked p r).of (write p.kinds v.toValue)) = .ok true)
    (hd : (asked p r).is ((asked p r).of (write p.kinds v.toValue)) d = true) :
    asNow (changed p r v run) store (asked p r) d = write p.kinds v.toValue := by
  unfold changed
  rw [hv]
  simp [changedIn, hl, hh, asNow, hd]

/-- Telling a store of a change that it might not hold changes nothing. -/
theorem told_same (p : AggProgram) (s : AggStmt) (lets : List Value) (w : World) :
    ∃ r, runIn (told p s lets) w = (r, w) := by
  unfold told storable shallow
  split
  · split
    · split
      · exact ⟨.ok lets, rfl⟩
      · exact ⟨.error tooDeep, rfl⟩
    · exact ⟨.ok lets, rfl⟩
  · exact ⟨.ok lets, rfl⟩

theorem told_keeps (p : AggProgram) (s : AggStmt)
    (c : ExceptT Failure (StateM World) (List Value)) (w : World) :
    (runIn (c >>= told p s) w).2.run.stores = (runIn c w).2.run.stores := by
  rw [bind_run]
  split
  · rename_i lets w1 h
    obtain ⟨r, hr⟩ := told_same p s lets w1
    rw [hr, h]
  · rename_i h
    rw [h]

/-- An action, a constructor and `withIdentity` change what a `let` holds and
no store: a change is kept by the store's `save` alone (§7.28.3). -/
theorem act_keeps_stores (fns : List RFunction) (p : AggProgram) (s : AggStmt)
    (params lets : List Value) (w : World) (h : s.effects = []) :
    (runIn (aggWorld fns p s params lets) w).2.run.stores = w.run.stores := by
  cases s <;> simp only [AggStmt.effects, List.cons_ne_nil] at h
  case act k o x args =>
    have h := lift_keeps_stores (aggStep (callFn fns (callDepth - 1)) p (.act k o x args) params lets) w
    unfold aggWorld aggRun
    rw [told_keeps]
    dsimp only
    rw [bind_run]
    split
    · rename_i lets' w1 heq
      rw [heq] at h
      have now : runIn (liftM worldHost.now : ExceptT Failure (StateM World) Run) w1 =
        (.ok w1.run, w1) := rfl
      rw [bind_run, now]
      show (changed _ _ _ w1.run).stores = _
      rw [changed_stores]
      exact h
    · rename_i heq
      rw [heq] at h
      exact h
  all_goals
    unfold aggWorld aggRun
    rw [told_keeps]
    exact lift_keeps_stores _ w

/-- `fail_unchanged`, for a command (§12.2): when its body fails, the run
ends with that failure and nothing else: no aggregate is kept (the outcome
holds none) and no deferred write happens; the world is as the body left
it. -/
theorem fail_unchanged (fns : List RFunction) (p : AggProgram) (cmds : List Command)
    (c : Command) (args : List String) (values : List Value) (w w' : World) (f : Failure)
    (hb : boundary p.guards p.kinds (callFn fns (callDepth - 1)) c.params args = .ok (values, []))
    (hf : (cmdBlock worldHost (callFn fns (callDepth - 1))
        (cmdAt worldHost (callFn fns (callDepth - 1)) (aggWorld fns p) cmds cmds.length)
        (aggWorld fns p) values [] c.body).run.run w = (.error f, w')) :
    (runCommand worldHost p.guards p.kinds fns (aggWorld fns p) cmds c args).run w = (.failed f, w') := by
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
    ∃ new, ((runCommand worldHost p.guards p.kinds fns (aggWorld fns p) cmds c args).run w).2.events =
        w.events ++ new ∧ ∀ e ∈ new, e.effect ∈ c.uses :=
  run_effects p.guards p.kinds fns (aggWorld fns p) (aggWorld_sound fns p) cmds c args hp hc w hw

/-- **All or nothing** (SPEC §7.28.4): a run of a command that did not end
well leaves what every store holds as it was. -/
theorem run_failed_commands (fns : List RFunction) (p : AggProgram) (cmds : List Command)
    (c : Command) (args : List String) (hp : WellUsed cmds) (hc : c ∈ cmds) (w w' : World)
    (o : Outcome) (h : (runCommand worldHost p.guards p.kinds fns (aggWorld fns p) cmds c args).run w = (o, w'))
    (ho : o ≠ .ended) : w'.stored = w.stored :=
  run_failed p.guards p.kinds fns (aggWorld fns p) (aggWorld_sound fns p) cmds c args hp hc w w' o h ho

/-! ## The result of a run (SPEC.md §12.4)

A run's result names every aggregate the run made, wherever its constructor
was called, that no store holds and that was not deleted, in the order they
were made and each as it is now; none when the command did not end well. These
are TRUSTED DEFINITIONS: `resultOf` and `runResult`. -/

/-- The aggregates of a result (§12.4): those the run made, did not delete and
gave no store, in the order they were made, when the run ended well; none
otherwise. -/
def resultOf : Outcome → Held → List Value
  | .ended, held => held.toList.filterMap id
  | _, _ => []

/-- A run of a command and its result's aggregates (§12.4). -/
def runResult {m : Type → Type} [Monad m] (host : Host m) (G : Entia.Results.Guards)
    (K : Kinds) (fns : List RFunction)
    (agg : AggStmt → List Value → List Value → ExceptT Failure m (List Value))
    (cmds : List Command) (c : Command) (args : List String) : m (Outcome × List Value) := do
  host.set {}
  let outcome ← runCommand host G K fns agg cmds c args
  return (outcome, resultOf outcome (← host.now).held)

/-- **A run that does not end well keeps no aggregate** (§12.2, §12.4):
whatever the command made before it failed, the result names none. -/
theorem result_unchanged {m : Type → Type} [Monad m] [LawfulMonad m] (host : Host m)
    (G : Entia.Results.Guards) (K : Kinds) (fns : List RFunction)
    (agg : AggStmt → List Value → List Value → ExceptT Failure m (List Value))
    (cmds : List Command) (c : Command) (args : List String) :
    (fun r : Outcome × List Value =>
      match r.1 with | .ended => True | _ => r.2 = []) <$>
        runResult host G K fns agg cmds c args =
      (fun _ => True) <$> runResult host G K fns agg cmds c args := by
  simp only [runResult, map_bind, map_pure]
  congr 1
  funext _
  congr 1
  funext o
  cases o <;> simp [resultOf]

/-- `fail_unchanged` for the result (§12.2): when the body of a command
fails, its result names no aggregate. -/
theorem resultOf_failed (f : Failure) (held : Held) : resultOf (.failed f) held = [] := rfl

end Entia.Effects
