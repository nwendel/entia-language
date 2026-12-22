import Entia.Core.Run
import Entia.Core.Expr
import Entia.Core.RunProofs

/-!
# Actions that work out values: the reference executor (SPEC.md §7.12.11, §12.3)

An action may read data: a rule on data in `requires`, a `let`, an
expression after `:=` and a condition on data in `if`. This file runs them
in front of `Entia.Run.exec`, which stays as it is:

1. Every rule on data is worked out on the aggregate before the step and
   becomes the literal `true` or `false` among the action's guards. A
   failure while working one out (`Overflow`, `TooDeep`) is the action's
   failure.
2. When every rule holds, the moves of a dimension whose state's fields
   the values read are checked (`NotEnabled`, §7.12.12), then every value
   along the way the conditions choose is worked out, in the order written, again on the aggregate before the step
   (`work`). A `let` gives a slot; a condition reads its parts on data
   from the slots before it (`valueOf`) and picks its branch;
   a `for each` with values works each of them out for every entity of
   its list before the step, in list order (§7.12.13, `workEach`).
3. What is left is an ordinary action (`RAction`) whose values are extra
   arguments after the action's own: `exec` makes the changes.

So an action fails with what step 1 or step 2 found before any `NotFound`,
`DuplicateKey` or `NotEnabled` of a move (§12.3). A prepared action is a
plain `RAction`, so everything `Entia.RunProofs` proves of `exec` holds of
it.

TRUSTED DEFINITIONS: `DStmt`, `valueOf`, `valuesSet`, `StateRead`, `DAction`, `StateRead.value`, `before`, `workEach`, `work`, `workAll`,
`prepare`, `execD`, `DCreate`, `workLets`, `prepareCreate`, `runStepD`, `runStepsD`
and `runD`. They are the meaning of
§7.12.11 and §12.3; review them like spec text.
-/

namespace Entia.Run
open Entia.Core

/-- A member of an action's body in the run form (§11.3), before its values
are worked out. -/
inductive DStmt where
  /-- A member that works nothing out. -/
  | plain (s : RStmt)
  /-- `let`, or a value after `:=`: slot `slot` is `value`. -/
  | letS (slot : Nat) (value : Expr)
  /-- `if` (§7.7.1), with members that may work values out: its tests of
  states read the aggregate before the step, and its parts on data
  (`LExpr.value`) the let slots worked out before it. -/
  | ite (cond : LExpr) (thn els : List DStmt)
  /-- `for each` over owned list `list` whose members give fields values
  worked out from the entity (§7.12.13): per value its let slot and its
  expression, in which parameter 0 is the entity before the step and
  parameter `k + 1` the action's parameter `k`. -/
  | forEachD (list : Nat) (vals : List (Nat × Expr)) (body : List EStmt)
  deriving Inhabited

/-- A field of the state a dimension is in before the step, read by name in
an action's values (§7.12.12): per state of dimension `dim`, the field's
index among that state's fields and whether it is an option (`none` for a
state without it). With `unwrap` the value is the field itself; otherwise an
option: an option field as it is, a plain one wrapped, none for a state
without it. -/
structure StateRead where
  dim : Nat
  states : List (Option (Nat × Bool))
  unwrap : Bool
  deriving Inhabited

/-- What an action works out: per guard its rule on data, if it is one; its
body; the moves checked before its values, as dimension, sources and
target; and the fields of states its values read (§7.12.12). -/
structure DAction where
  rules : List (Option Expr) := []
  body : List DStmt := []
  checks : List (Nat × List Nat × Nat) := []
  reads : List StateRead := []
  /-- The tests of states that rules and conditions mixing states and data
  read, on the aggregate before the step (§7.7.1): `Bool` parameters after
  the arguments. -/
  tests : List LExpr := []
  deriving Inhabited

/-- The value of a state read on the aggregate before the step (§7.12.12). -/
def StateRead.value (rd : StateRead) (a : AggVal) : Value :=
  let (s, fields) := a.dims.getD rd.dim (0, [])
  match rd.states.getD s none with
  | none => .none
  | some (i, option) =>
    let v := fields.getD i .none
    if option || rd.unwrap then v else .some v

/-- The aggregate before the step as the value of parameter 0 of the
expressions: a record of its fields (§7.12.11). -/
def before (r : RAggregate) (a : AggVal) : Value := .record r.name a.fields

/-- §7.12.13: the values of a `for each`, each worked out for every entity
`vs` of the list before the step, in list order; slot `k` holds them as a
list. -/
def workEach (call : Nat → List Value → Except Failure Value) (params vs : List Value) :
    List Value → List (Nat × Expr) → Except Failure (List Value)
  | lets, [] => .ok lets
  | lets, (k, e) :: rest => do
    let xs ← vs.mapM fun w => eval call (w :: params) lets e
    workEach call params vs (setSlot lets k (.list xs)) rest

/-- The parts on data of a condition outside any loop (§7.7.1): let slot
`k` holds `true`. -/
def valueOf (lets : List Value) : LExpr → Bool
  | .value k => (lets.getD k .none).eq (.bool true)
  | _ => false

/-- Every part on data of the condition is a let slot already worked out. -/
def valuesSet (lets : List Value) (c : LExpr) : Bool :=
  c.subs.all fun
    | .value k => k < lets.length
    | _ => true

mutual
/-- Works out the values of one member on the way the conditions choose:
the let slots after it and the plain members to run. -/
def work (call : Nat → List Value → Except Failure Value) (params : List Value)
    (r : RAggregate) (a : AggVal) : List Value → DStmt → Except Failure (List Value × List RStmt)
  | lets, .plain s => .ok (lets, [s])
  | lets, .letS k e => do
    let v ← eval call params lets e
    return (setSlot lets k v, [])
  -- Its parts on data are the values worked out before it.
  | lets, .ite c thn els =>
    if !valuesSet lets c then .error stuck else
    let c := c.fill (valueOf lets)
    if evalOn r a none c then do
      let (lets, t) ← workAll call params r a lets thn
      return (lets, [.ite c t []])
    else do
      let (lets, e) ← workAll call params r a lets els
      return (lets, [.ite c [] e])
  | lets, .forEachD l vals body => do
    let lets ← workEach call params (r.entities a l) lets vals
    return (lets, [.forEach l body])

def workAll (call : Nat → List Value → Except Failure Value) (params : List Value)
    (r : RAggregate) (a : AggVal) : List Value → List DStmt → Except Failure (List Value × List RStmt)
  | lets, [] => .ok (lets, [])
  | lets, s :: rest => do
    let (lets, here) ← work call params r a lets s
    let (lets, more) ← workAll call params r a lets rest
    return (lets, here ++ more)
end

/-- The rule on data of a guard as the literal it comes to. -/
def dataGuard (call : Nat → List Value → Except Failure Value) (params : List Value) :
    LExpr × Option Expr → Except Failure LExpr
  | (g, none) => .ok g
  | (_, some e) => do
    match ← eval call params [] e with
    | .bool b => return .lit b
    | _ => .error stuck

/-- Steps 1 and 2 of §12.3: the action with its rules on data as literals
and its body plain, and the arguments with the let slots after them. With a
rule that does not hold, nothing is worked out: `exec` fails `NotEnabled`. -/
def prepare (call : Nat → List Value → Except Failure Value) (r : RAggregate)
    (act : RAction) (d : DAction) (a : AggVal) (args : List Value) :
    Except Failure (RAction × List Value) := do
  let params := before r a :: args ++ d.tests.map (fun c => Value.bool (evalOn r a none c))
  let guards ← (act.guards.zip d.rules).mapM (dataGuard call params)
  let act := { act with guards := guards ++ act.guards.drop d.rules.length }
  if !guardsHold r a act.guards then return (act, args)
  -- §7.12.12: the moves of a dimension whose state's fields are read hold
  -- before any value is worked out; the fields come after the arguments.
  match d.checks.find? (fun (dim, ss, _) => !ss.contains (stateOf a.dims dim)) with
  | some (dim, ss, t) => throw (moveBroken r.dims dim ss t none)
  | none => pure ()
  let params := params ++ d.reads.map (·.value a)
  let (lets, body) ← workAll call params r a [] d.body
  return ({ act with body }, args ++ lets)

/-- §12.3: runs action `act`, whose values `d` works out. -/
def execD (call : Nat → List Value → Except Failure Value) (r : RAggregate) (act : RAction)
    (d : DAction) (a : AggVal) (args : List Value) : Except Failure (Option AggVal) := do
  let (act, args) ← prepare call r act d a args
  exec r act a args

/-! ## Constructors that work out values (§7.25.1) -/

/-- What a constructor works out: its rules on data by name, and its values,
let slot by let slot. The expressions read the constructor's parameters
and the let slots before them. -/
structure DCreate where
  rules : List (Name × Expr) := []
  lets : List Expr := []
  /-- §7.57: of a constructor with `if`, the let slots of the conditions on
  the way to this return. -/
  path : List Nat := []
  /-- §7.57: of a constructor with `if`, its other returns, by their place
  among the constructors, tried in order when the way to this one does not
  hold. -/
  next : List Nat := []
  deriving Inhabited

/-- The values in order: each one reads the parameters and the ones before
it. -/
def workLets (call : Nat → List Value → Except Failure Value) (args : List Value) :
    List Value → List Expr → Except Failure (List Value)
  | lets, [] => .ok lets
  | lets, e :: rest => do
    let v ← eval call args lets e
    workLets call args (lets ++ [v]) rest

/-- §7.25.1: every rule is read, in order (a failure while working one out
is the constructor's); when one is broken the constructor fails
`NotEnabled`, naming every broken rule; otherwise the values. -/
def prepareCreate (call : Nat → List Value → Except Failure Value) (d : DCreate)
    (args : List Value) : Except Failure (List Value) := do
  let held ← d.rules.mapM fun (name, e) => do
    match ← eval call args [] e with
    | .bool b => return (name, b)
    | _ => .error stuck
  let broken := held.filter fun (_, b) => !b
  if broken.isEmpty then workLets call args [] d.lets
  else .error (notEnabled (broken.map fun (name, _) => [("rule", .text name)]))

/-- The value `true`. -/
def isTrue : Value → Bool
  | .bool true => true
  | _ => false

theorem isTrue_eq {v : Value} (h : isTrue v = true) : v = .bool true := by
  unfold isTrue at h
  split at h
  · rfl
  · simp at h

/-- §7.57: the values of one return of a constructor with `if`, worked out
in order as `workLets` does; `none` as soon as one of the conditions on the
way to it (`path`) is not `true`, or when one of them is not among its
values. -/
def workWay (call : Nat → List Value → Except Failure Value) (args : List Value)
    (path : List Nat) : List Value → List Expr → Except Failure (Option (List Value))
  | lets, [] => .ok (if path.all (· < lets.length) then some lets else none)
  | lets, e :: rest => do
    let v ← eval call args lets e
    if path.contains lets.length && !isTrue v then return none
    workWay call args path (lets ++ [v]) rest

/-- §7.57: the first of the returns `cs` whose way holds, with its values. -/
def pickCreate (call : Nat → List Value → Except Failure Value) (ds : List DCreate)
    (args : List Value) : List Nat → Except Failure (Option (Nat × List Value))
  | [] => .ok none
  | c :: rest => do
    match ← workWay call args (ds.getD c {}).path [] (ds.getD c {}).lets with
    | some lets => return some (c, lets)
    | none => pickCreate call ds args rest

/-- `runStep` with actions and constructors that work values out: `data`
holds, per aggregate and per action, what it works out, and `cdata` per
aggregate and per constructor. A constructor's values are extra arguments
after its own (§7.25.1). -/
def runStepD (call : Nat → List Value → Except Failure Value) (program : List RAggregate)
    (data : List (List DAction)) (cdata : List (List DCreate)) (store : Store) :
    Step → Except Failure (Store × Traced)
  | .create bind aggregate c args =>
    -- §7.25.1, §7.57: the constructor's rules once, then its returns in
    -- turn (a constructor without `if` has one, whose way always holds).
    -- The rules of the return picked are the constructor's: they are read
    -- with it, so that what its step assumes is what was read.
    let ds := cdata.getD aggregate []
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
        | .ok _ => runStep program store (.create bind aggregate c' (args ++ lets))
  | .call target aggregate action args =>
    let r := program.getD aggregate {}
    match store.lets.getD target none with
    | none => .error ⟨"Gone", [], []⟩
    | some a =>
      match execD call r (r.actions.getD action {}) ((data.getD aggregate []).getD action {}) a args with
      | .error f => .error f
      | .ok (some result) =>
        .ok ({ store with lets := store.lets.set target (some result) }, .aggregate aggregate result)
      | .ok none =>
        .ok ({ store with lets := store.lets.set target none }, .deleted aggregate a)

def runStepsD (call : Nat → List Value → Except Failure Value) (program : List RAggregate)
    (data : List (List DAction)) (cdata : List (List DCreate)) :
    List Step → Nat → Store → List (Nat × Traced) → Outcome
  | [], _, store, trace => { trace := trace.reverse, aggregates := store.lets }
  | step :: rest, number, store, trace =>
    match runStepD call program data cdata store step with
    | .error f => { failure := some (number, f), trace := trace.reverse, aggregates := [] }
    | .ok (next, entry) =>
      runStepsD call program data cdata rest (number + 1) next ((number, entry) :: trace)

/-- §12.2 with the functions `fns` of the program: a call from an action's
expression is one level deep. -/
def runD (fns : List RFunction) (program : List RAggregate) (data : List (List DAction))
    (cdata : List (List DCreate)) (command : Command) : Outcome :=
  runStepsD (callFn fns (callDepth - 1)) program data cdata command.steps 1
    { lets := command.lets.map fun _ => none } []

theorem workAll_plain (call : Nat → List Value → Except Failure Value) (params : List Value)
    (r : RAggregate) (a : AggVal) (lets : List Value) :
    ∀ body : List RStmt, workAll call params r a lets (body.map .plain) = .ok (lets, body)
  | [] => by simp [workAll]
  | s :: rest => by
    have ih := workAll_plain call params r a lets rest
    simp only [List.map_cons, workAll, work]
    simp [bind, Except.bind, ih, pure, Except.pure]

/-- An action that works nothing out runs as before. -/
theorem execD_plain (call : Nat → List Value → Except Failure Value) (r : RAggregate)
    (act : RAction) (a : AggVal) (args : List Value) :
    execD call r act { rules := [], body := act.body.map .plain } a args =
      exec r act a args := by
  simp only [execD, prepare, List.zip_nil_right, List.mapM_nil, List.drop_zero, List.length_nil]
  by_cases h : guardsHold r a act.guards
  · simp [h, workAll_plain, bind, Except.bind, pure, Except.pure]
  · simp [h, bind, Except.bind, pure, Except.pure]

end Entia.Run
