import Entia.Core.Lines
import Entia.Core.Value

/-!
# Running a command: the reference executor (SPEC.md §11.3, §12, W1b)

The run form of a program (SPEC.md §11.3) and its execution (§12.2–§12.3) on
real data: aggregates with fields, state fields and owned lists of entities.
This is the second implementation of `entia run`: the code generator
(`crates/entia_codegen`, WebAssembly) is compared with it on every run case
of the conformance suite and on random commands.

TRUSTED DEFINITIONS (`Value`, `Value.eq` and `Failure` are in
`Entia.Core.Value`): the run form (`Val`, `Fill`,
`Payload`, `EStmt`, `RStmt`, `RAction`, `RCreate`, `REntity`, `RAggregate`,
`Step`, `Command`), `evalOn`, `exec`, `create`, `runSteps` and `run`. They are
the meaning of §12.2 and §12.3; review them like spec text. What is proved
about them is in `RunProofs.lean`.

Not modelled here (done by the unverified glue of `Main.lean`): JSON, and
turning a command's literals into values (a literal is typed by the
parameter it is given for, §7.16.3; a reference becomes the id its let gets,
which is known before the run because every let creates exactly one
aggregate and nothing else does).
-/

namespace Entia.Run
open Entia.Core

/-- An aggregate at run time (§12.2): its fields, the identity among them
(§7.36), and its dimensions. -/
structure AggVal where
  fields : List Value
  dims : List DimVal
  deriving Repr, Inhabited

/-! ## The run form (SPEC §11.3) -/

/-- What a field is set to: a parameter, a parameter as an option, or the
field's list before the step with a parameter appended or removed
(SPEC §7.14.3: `lines[key].tags.append(p)`). -/
inductive Val where
  | param (p : Nat)
  | some (p : Nat)
  | appended (p : Nat)
  | removed (p : Nat)
  deriving Repr, Inhabited

inductive Fill where
  | param (p : Nat)
  | carry
  /-- §7.12.3.1: into an `Option<T>` field, from a `T`, an `Option<T>` or nothing. -/
  | carryOption
  /-- §7.12.3.2: the field of the same name when it holds something, else
  argument `p` (the fallback the action worked out). -/
  | carryElse (p : Nat)
  /-- §7.12.13: inside `for each`, the value worked out for the loop's
  entity: argument `p` holds an option per entity of loop `loop`
  (`RAggregate.loopValue`), something for an entity in one of the move's
  sources, and the field gets what it holds. -/
  | each (loop p : Nat)
  /-- `carryElse` inside `for each`, with the fallback worked out for the
  loop's entity, as in `each`. -/
  | carryElseEach (loop p : Nat)
  deriving Repr, Inhabited

inductive Payload where
  | param (p : Nat)
  | entity (field : Nat)
  deriving Repr, Inhabited

/-- A change of one entity: a member of `for each`, where a move is a filter,
or a change of an entity's own owned lists (§7.14.10). `list` counts the
entity's owned lists (`REntity.lists`). -/
inductive EStmt where
  | move (dim : Nat) (sources : List Nat) (target : Nat) (fill : List Fill)
  | set (field : Nat) (value : Val)
  | ite (cond : LExpr) (thn els : List EStmt)
  | fail (name : Name) (payload : List (Name × Payload))
  /-- `parcels.append(p)` on an owned list of the entity. -/
  | add (list param : Nat)
  /-- `parcels[key].drop()`, as `RStmt.drop`. -/
  | drop (list key : Nat) (guard : LExpr) (deletion : Name) (rules : List (Name × LExpr))
  /-- `parcels[key].status: A to B`: not a filter, the entity with that
  key must be in a source state. -/
  | atMove (list key dim : Nat) (sources : List Nat) (target : Nat) (fill : List Fill)
  /-- `parcels[key].change` for any other change of that entity. -/
  | byKey (list key : Nat) (change : EStmt)
  /-- `for each parcel in line.parcels { body }`. -/
  | forEach (list : Nat) (body : List EStmt)
  /-- §7.12.13: `field := e` inside `for each` over owned list `list` of
  the aggregate, where `e` was worked out for every entity of the list
  before the step: argument `p` holds the values in list order
  (`Entia.Run.work`), and the field gets the one of the entity before the
  step (`pickEach`). In a loop nested in it at any depth, `list` is the
  nested loop (`loopPaths`) and `p` holds, per entity of the
  outermost list, the values of the entities below it
  (`RAggregate.loopValue`). -/
  | setEach (field list p : Nat)
  deriving Repr, Inhabited

/-- A member of an expanded body. `at` of §11.3 is `atMove` or `atSet`. -/
inductive RStmt where
  | move (dim : Nat) (sources : List Nat) (target : Nat) (fill : List Fill)
  | set (field : Nat) (value : Val)
  | append (field param : Nat)
  | remove (field param : Nat)
  | add (list param : Nat)
  /-- `lines.remove(lines[key].deletion())`: `guard` is the deletion's
  `requires`, read on the entity (§7.25.2). -/
  | drop (list key : Nat) (guard : LExpr) (deletion : Name) (rules : List (Name × LExpr))
  | atMove (list key dim : Nat) (sources : List Nat) (target : Nat) (fill : List Fill)
  | atSet (list key field : Nat) (value : Val)
  | forEach (list : Nat) (body : List EStmt)
  /-- `lines[key].change` where the change is on the entity's own owned
  lists (§7.14.10): `change` is an `add`, `drop`, `atMove`, `byKey` or
  `forEach`. -/
  | atE (list key : Nat) (change : EStmt)
  | ite (cond : LExpr) (thn els : List RStmt)
  | fail (name : Name) (payload : List (Name × Payload))
  deriving Repr, Inhabited

structure RAction where
  name : Name := ""
  delete : Bool := false
  guards : List LExpr := []
  /-- Per guard, its rule's name and the private action it is written in
  (`""` for the action's own), for `NotEnabled` (§7.15.1). -/
  ruleNames : List (Name × Name) := []
  body : List RStmt := []
  deriving Repr, Inhabited

structure RCreate where
  name : Name := ""
  fields : List Val := []
  /-- Per dimension: the start state and the parameter of each of its fields. -/
  start : List (Nat × List Nat) := []
  deriving Repr, Inhabited

/-- What execution needs of an entity: its key field, its dimensions and
its own owned lists (§7.14.10): the field that holds each, and its entity. -/
structure REntity where
  name : Name := ""
  key : Nat := 0
  dims : List Dimension := []
  /-- Per dimension, its states marked `start` (§7.1). -/
  starts : List (List Nat) := []
  lists : List (Nat × REntity) := []
  deriving Repr, Inhabited

/-- The field that holds owned list `l` of the entity, and its entity. -/
def REntity.list (e : REntity) (l : Nat) : Nat × REntity := e.lists.getD l (0, {})

structure RAggregate where
  name : Name := ""
  dims : List Dimension := []
  /-- The owned lists: the field that holds each, and its entity. -/
  lists : List (Nat × REntity) := []
  creates : List RCreate := []
  actions : List RAction := []
  deriving Repr, Inhabited

/-- A member of a command, its literals already values. -/
inductive Step where
  | create (bind aggregate create : Nat) (args : List Value)
  | call (target aggregate action : Nat) (args : List Value)
  deriving Repr, Inhabited

structure Command where
  name : Name := ""
  /-- Per let, the index of its aggregate. -/
  lets : List Nat := []
  steps : List Step := []
  deriving Repr, Inhabited

/-! ## Running an action (SPEC §12.3) -/

def notEnabled (broken : List (List (Name × Value))) : Failure :=
  { name := "NotEnabled", broken }

/-- A move whose dimension is in none of its sources, as written:
`status: Open or Picked -> Shipped`, with the entity's key for a line. -/
def moveBroken (dims : List Dimension) (d : Nat) (ss : List Nat) (t : Nat)
    (key : Option Value) : Failure :=
  let dim := dims.getD d ⟨"", []⟩
  let state (s : Nat) : Name := (dim.states.getD s ⟨"", []⟩).name
  notEnabled [[("move", .text s!"{dim.name}: {" or ".intercalate (ss.map state)} to {state t}")] ++
    match key with
    | some k => [("key", k)]
    | none => []]

def RAggregate.listField (r : RAggregate) (l : Nat) : Nat := (r.lists.getD l default).1

def RAggregate.entity (r : RAggregate) (l : Nat) : REntity := (r.lists.getD l default).2

/-- The entities of owned list `l` of `a`; an index that is not an owned
list has none. -/
def RAggregate.entities (r : RAggregate) (a : AggVal) (l : Nat) : List Value :=
  match r.lists[l]? with
  | some (field, _) => (a.fields.getD field .none).items
  | none => []

/-- The entities in owned list field `f` of an entity. -/
def Ent.items (e : Ent) (f : Nat) : List Value := (e.fields.getD f .none).items

/-- The entities of owned list `l` of entity `e` of type `ent` (none when
its type has no such list). -/
def REntity.itemsOf (ent : REntity) (e : Ent) (l : Nat) : List Value :=
  if l < ent.lists.length then e.items (ent.list l).1 else []

mutual
/-- Every path of owned lists below an entity (§7.12.13), a list before
the lists of its entity: `[i]`, `[i, j]`, ..., `[i']`. -/
def REntity.paths : REntity → List (List Nat)
  | ⟨_, _, _, _, lists⟩ => REntity.listPaths lists 0

/-- The paths below the owned lists `lists`, the first being list `i`. -/
def REntity.listPaths : List (Nat × REntity) → Nat → List (List Nat)
  | [], _ => []
  | (_, e) :: rest, i => ([i] :: e.paths.map (i :: ·)) ++ REntity.listPaths rest (i + 1)
end

/-- The loops nested in a `for each` over one of the owned lists `lists` of
an aggregate (§7.12.13), at any depth: per owned list `o`, in order, every
path below its entity, as `o :: path`. -/
def nestedPaths (lists : List (Nat × REntity)) : List (List Nat) :=
  (List.range lists.length).flatMap fun o =>
    (lists.getD o default).2.paths.map (o :: ·)

/-- The entities at path `q` below entity `w` of type `ent`, in order: `w`
for the empty path, else, per entity of its owned list `i`, those at the
rest of the path below it. -/
def REntity.under (ent : REntity) (w : Value) : List Nat → List Value
  | [] => [w]
  | i :: q => (ent.itemsOf w.toEnt i).flatMap fun v => (ent.list i).2.under v q

/-- The entities at the path `o :: q` of owned lists from the aggregate, in
order: per entity of owned list `o`, those at `q` below it. -/
def RAggregate.pathItems (r : RAggregate) (a : AggVal) : List Nat → List Value
  | [] => []
  | o :: q => (r.entities a o).flatMap fun w => (r.entity o).under w q

/-- `xs` with the lists in it flattened `n` times. -/
def flatN : Nat → List Value → List Value
  | 0, xs => xs
  | n + 1, xs => flatN n (xs.flatMap Value.items)

/-- The path of every loop over a list of the aggregate (§7.12.13), one
numbering at every depth: loop `o` below `lists.length` is owned list `o`
(path `[o]`), loop `lists.length + k` the `k`-th of `nestedPaths`. -/
def loopPaths (lists : List (Nat × REntity)) : List (List Nat) :=
  (List.range lists.length).map (fun o => [o]) ++ nestedPaths lists

/-- The entities loop `l` is at, in order: those at its path, line by line
and parcel by parcel (`for each item in parcel.items` inside `for each
parcel in line.parcels` inside `for each line in lines`); for a loop over
an owned list, its entities. The identities of an entity type are unique
in the whole aggregate (§7.14.10), so each entity is there once. -/
def RAggregate.loopItems (r : RAggregate) (a : AggVal) (l : Nat) : List Value :=
  (((loopPaths r.lists)[l]?).map (r.pathItems a)).getD []

/-- How deep loop `l` is nested in the loop over an owned list of the
aggregate: 0 for that loop. -/
def RAggregate.loopDepth (r : RAggregate) (l : Nat) : Nat :=
  (((loopPaths r.lists)[l]?).map (·.length - 1)).getD 0

/-- §7.12.13: the value worked out for entity `v` of loop `l`, where `xs`
holds, for a loop nested `d` deep (0 for a loop over an owned list), one
list per entity of the outermost loop, of one list per entity of its own
list, ..., of the values of the entities of the loop's list in order
(`Entia.Run.work`): flattened `d` times, one per entity of `loopItems`. -/
def RAggregate.loopValue (r : RAggregate) (a : AggVal) (l : Nat) (xs : Value) (v : Value) :
    Value :=
  pickEach (r.loopItems a l) (flatN (r.loopDepth l) xs.items) v

theorem loopPaths_top {lists : List (Nat × REntity)} {l : Nat} (h : l < lists.length) :
    (loopPaths lists)[l]? = some [l] := by
  unfold loopPaths
  rw [List.getElem?_append_left (by simpa using h)]
  simp [h]

theorem pathItems_top (r : RAggregate) (a : AggVal) (o : Nat) :
    r.pathItems a [o] = r.entities a o := by
  simp [RAggregate.pathItems, REntity.under]

/-- The value of a loop over an owned list. -/
theorem loopValue_list {r : RAggregate} {a : AggVal} {l : Nat} (h : l < r.lists.length)
    (xs v : Value) : r.loopValue a l xs v = pickEach (r.entities a l) xs.items v := by
  simp [RAggregate.loopValue, RAggregate.loopItems, RAggregate.loopDepth, loopPaths_top h,
    pathItems_top, flatN]

def RAggregate.setList (r : RAggregate) (a : AggVal) (l : Nat) (items : List Value) : AggVal :=
  match r.lists[l]? with
  | some (field, _) => { a with fields := a.fields.set field (.list items) }
  | none => a

/-- A tag expression on the aggregate before the step and, inside `for
each`, on the loop's entity before the step (§7.7, §7.14.5). The `sub`
atoms on the loop entity's own lists and the `data` atoms on its data are
filled in before (`LExpr.fill`, `atomOf`, §7.14.10, §7.56). -/
def evalOn (r : RAggregate) (a : AggVal) (entity : Option (List DimVal)) : LExpr → Bool
  | .is d ss => ss.contains (stateOf a.dims d)
  | .not e => !(evalOn r a entity e)
  | .and x y => evalOn r a entity x && evalOn r a entity y
  | .or x y => evalOn r a entity x || evalOn r a entity y
  | .lit b => b
  | .all l d ss => (r.entities a l).all fun e => ss.contains (stateOf e.toEnt.dims d)
  | .any l d ss => (r.entities a l).any fun e => ss.contains (stateOf e.toEnt.dims d)
  | .each l p => (r.entities a l).all fun e => p.eval (e.toEnt.dims.map (·.1))
  | .line d ss =>
    match entity with
    | some dims => ss.contains (stateOf dims d)
    | none => false
  | .sub _ _ _ _ => false
  | .data _ _ => false
  | .value _ => false

def arg (args : List Value) (p : Nat) : Value := args.getD p .none

/-- `old` is the field before the step. -/
def Val.eval (args : List Value) (old : Value) : Val → Value
  | .param p => arg args p
  | .some p => .some (arg args p)
  | .appended p => .list (old.items ++ [arg args p])
  | .removed p =>
    match findIdx (fun v => v.eq (arg args p)) old.items with
    | Option.some i => .list (old.items.eraseIdx i)
    | Option.none => old

/-- What an option holds; anything else as it is. -/
def Value.held : Value → Value
  | .some v => v
  | v => v

/-- `field := field else fallback` (§7.12.3.2): the field of the same name in
the source state's fields `source` (held in `held`) when it holds
something, else `fallback`. -/
def carryElseOf (source : List Field) (held : List Value) (field : Field) (fallback : Value) :
    Value :=
  match findIdx (fun (g : Field) => g.name == field.name) source with
  | some i =>
    match (source.getD i field).ty, field.ty, held.getD i .none with
    | .option _, .option _, .none => fallback
    | .option _, .option _, v => v
    | .option _, _, .some v => v
    | .option _, _, _ => fallback
    | _, .option _, v => .some v
    | _, _, v => v
  | none => fallback

/-- The fields of target state `target` of dimension `dim` (§7.12.3): from
the arguments, or carried by name from the state the dimension was in; as
an option (§7.12.3.1), a carried field of another type than the target's is
a `T` and gets wrapped, and a state without the field gives `none`. Inside
`for each`, `pick l p` is the value of loop `l` in argument `p` for the
loop's entity (§7.12.13); elsewhere it is not read. -/
def fillFields (decl : List Dimension) (old : List DimVal) (args : List Value)
    (pick : Nat → Nat → Value) (dim target : Nat) (fill : List Fill) : List Value :=
  let states := (decl.getD dim ⟨"", []⟩).states
  let (from_, held) := old.getD dim (0, [])
  let source := (states.getD from_ { name := "" }).fields
  ((states.getD target { name := "" }).fields.zip fill).map fun (field, how) =>
    match how with
    | .param p => arg args p
    | .carry =>
      match findIdx (fun (g : Field) => g.name == field.name) source with
      | some i => held.getD i .none
      | none => .none
    | .carryOption =>
      match findIdx (fun (g : Field) => g.name == field.name) source with
      | some i =>
        if (source.getD i field).ty = field.ty then held.getD i .none
        else .some (held.getD i .none)
      | none => .none
    | .carryElse p => carryElseOf source held field (arg args p)
    | .each l p => (pick l p).held
    | .carryElseEach l p => carryElseOf source held field (pick l p).held

/-- Outside `for each` no value is picked for an entity. -/
def noPick : Nat → Nat → Value := fun _ _ => .none

def setDim (dims : List DimVal) (decl : List Dimension) (old : List DimVal) (args : List Value)
    (pick : Nat → Nat → Value) (dim target : Nat) (fill : List Fill) : List DimVal :=
  dims.set dim (target, fillFields decl old args pick dim target fill)

def payloadOf (args : List Value) (entity : Option Ent) (payload : List (Name × Payload)) :
    List (Name × Value) :=
  payload.map fun (name, p) =>
    (name, match p with
      | .param i => arg args i
      | .entity f =>
        match entity with
        | some e => e.fields.getD f .none
        | none => .none)

/-- The position of the entity with key `key`. -/
def findKey (entity : REntity) (items : List Value) (key : Value) : Option Nat :=
  findIdx (fun v => (v.toEnt.fields.getD entity.key .none).eq key) items

/-- The `sub` atoms on an entity `e` of type `ent` before the step
(§7.14.10): `all` (or `any`) entity of its own owned list `l` has dimension
`d` in `ss`. -/
def subOf (ent : REntity) (e : Ent) : LExpr → Bool
  | .sub true l d ss => (ent.itemsOf e l).all fun v => ss.contains (stateOf v.toEnt.dims d)
  | .sub false l d ss => (ent.itemsOf e l).any fun v => ss.contains (stateOf v.toEnt.dims d)
  | _ => false

/-- The atoms a condition inside `for each` reads on the loop's entity `e`
of type `ent` before the step, which its states do not decide: the `sub`
atoms (`subOf`), and a condition on data (§7.56), whose value for every
entity of loop `l` before the step argument `p` holds, in list order; the
entity's is the one `RAggregate.loopValue` finds. -/
def atomOf (r : RAggregate) (a : AggVal) (args : List Value) (ent : REntity) (e : Ent) :
    LExpr → Bool
  | .data l p =>
    match r.loopValue a l (arg args p) e.toValue with
    | .bool b => b
    | _ => false
  | x => subOf ent e x

/-- The entity with owned list field `f` set to `items`. -/
def Ent.setItems (e : Ent) (f : Nat) (items : List Value) : Ent :=
  { e with fields := e.fields.set f (.list items) }

/-- `for each` over the entities `items` of a list, each with `run`, in
list order; the first failure ends it. -/
def eachIn (run : Ent → Except Failure Ent) : List Value → Except Failure (List Value)
  | [] => .ok []
  | v :: rest =>
    match run v.toEnt with
    | .error f => .error f
    | .ok e =>
      match eachIn run rest with
      | .error f => .error f
      | .ok done => .ok (e.toValue :: done)

mutual
/-- One member of `for each` on one entity, or a change of the entity's own
lists: `before` is the entity before the step, which every condition,
source, carried field and list reads; `cur` is the entity being built;
`ent` is its declaration. -/
def execE (r : RAggregate) (ent : REntity) (a : AggVal) (args : List Value)
    (before : Ent) : EStmt → Ent → Except Failure Ent
  | .move d ss t fill, cur =>
    if ss.contains (stateOf before.dims d) then
      let pick := fun l p => r.loopValue a l (arg args p) before.toValue
      .ok { cur with dims := setDim cur.dims ent.dims before.dims args pick d t fill }
    else .ok cur
  | .set f v, cur => .ok { cur with fields := cur.fields.set f (v.eval args (before.fields.getD f .none)) }
  | .setEach f l p, cur =>
    let x := r.loopValue a l (arg args p) before.toValue
    .ok { cur with fields := cur.fields.set f x }
  | .ite c thn els, cur =>
    if evalOn r a (some before.dims) (c.fill (atomOf r a args ent before)) then
      execEs r ent a args before thn cur
    else execEs r ent a args before els cur
  | .fail name payload, _ => .error ⟨name, payloadOf args (some before) payload, []⟩
  | .add l p, cur =>
    let f := (ent.list l).1
    let child := (ent.list l).2
    let old := before.items f
    let key := (arg args p).toEnt.fields.getD child.key .none
    match findKey child old key with
    | some _ => .error ⟨"DuplicateKey", [("key", key)], []⟩
    | none => .ok (cur.setItems f (old ++ [arg args p]))
  | .drop l k g del rules, cur =>
    let f := (ent.list l).1
    let child := (ent.list l).2
    let old := before.items f
    match findKey child old (arg args k) with
    | none => .error ⟨"NotFound", [("key", arg args k)], []⟩
    | some i =>
      let line := (old.getD i .none).toEnt.dims
      if evalOn r a (some line) g then
        .ok (cur.setItems f (old.eraseIdx i))
      else .error (notEnabled (rules.filterMap fun (n, c) =>
        if evalOn r a (some line) c then none
        else some [("rule", .text n), ("deletion", .text del), ("key", arg args k)]))
  | .atMove l k d ss t fill, cur =>
    let f := (ent.list l).1
    let child := (ent.list l).2
    match findKey child (before.items f) (arg args k) with
    | none => .error ⟨"NotFound", [("key", arg args k)], []⟩
    | some i =>
      let one := ((before.items f).getD i .none).toEnt
      let now := cur.items f
      let e := (now.getD i .none).toEnt
      if ss.contains (stateOf one.dims d) then
        .ok (cur.setItems f (now.set i
          { e with dims := setDim e.dims child.dims one.dims args noPick d t fill }.toValue))
      else .error (moveBroken child.dims d ss t (some (arg args k)))
  | .byKey l k c, cur =>
    let f := (ent.list l).1
    let child := (ent.list l).2
    match findKey child (before.items f) (arg args k) with
    | none => .error ⟨"NotFound", [("key", arg args k)], []⟩
    | some i =>
      let now := cur.items f
      match execE r child a args ((before.items f).getD i .none).toEnt c
          (now.getD i .none).toEnt with
      | .error x => .error x
      | .ok e' => .ok (cur.setItems f (now.set i e'.toValue))
  | .forEach l body, cur =>
    let f := (ent.list l).1
    let child := (ent.list l).2
    match eachIn (fun v => execEs r child a args v body v) (before.items f) with
    | .error x => .error x
    | .ok items => .ok (cur.setItems f items)

def execEs (r : RAggregate) (ent : REntity) (a : AggVal) (args : List Value)
    (before : Ent) : List EStmt → Ent → Except Failure Ent
  | [], cur => .ok cur
  | s :: rest, cur =>
    match execE r ent a args before s cur with
    | .ok next => execEs r ent a args before rest next
    | .error f => .error f
end

/-- `for each`: every entity of the list before the step, in list order;
the first entity that reaches a `fail` ends the action. -/
def eachEntity (r : RAggregate) (ent : REntity) (a : AggVal) (args : List Value)
    (body : List EStmt) : List Value → Except Failure (List Value)
  | [] => .ok []
  | v :: rest =>
    match execEs r ent a args v.toEnt body v.toEnt with
    | .error f => .error f
    | .ok e =>
      match eachEntity r ent a args body rest with
      | .error f => .error f
      | .ok done => .ok (e.toValue :: done)

mutual
/-- One member of an expanded body (§12.3, 2). `a` is the aggregate before
the step: every condition, every source of a move, every carried field and
every list is read from it. `cur` is the result being built. -/
def execS (r : RAggregate) (a : AggVal) (args : List Value) : RStmt → AggVal → Except Failure AggVal
  | .move d ss t fill, cur =>
    if ss.contains (stateOf a.dims d) then
      .ok { cur with dims := setDim cur.dims r.dims a.dims args noPick d t fill }
    else .error (moveBroken r.dims d ss t none)
  | .set f v, cur => .ok { cur with fields := cur.fields.set f (v.eval args (a.fields.getD f .none)) }
  | .append f p, cur =>
    .ok { cur with fields := cur.fields.set f (.list ((a.fields.getD f .none).items ++ [arg args p])) }
  | .remove f p, cur =>
    let old := (a.fields.getD f .none).items
    match findIdx (fun v => v.eq (arg args p)) old with
    | some i => .ok { cur with fields := cur.fields.set f (.list (old.eraseIdx i)) }
    | none => .ok cur
  | .add l p, cur =>
    let old := r.entities a l
    let key := (arg args p).toEnt.fields.getD (r.entity l).key .none
    match findKey (r.entity l) old key with
    | some _ => .error ⟨"DuplicateKey", [("key", key)], []⟩
    | none => .ok (r.setList cur l (old ++ [arg args p]))
  | .drop l k g del rules, cur =>
    let old := r.entities a l
    match findKey (r.entity l) old (arg args k) with
    | none => .error ⟨"NotFound", [("key", arg args k)], []⟩
    | some i =>
      let line := (old.getD i .none).toEnt.dims
      if evalOn r a (some line) g then
        .ok (r.setList cur l (old.eraseIdx i))
      else .error (notEnabled (rules.filterMap fun (n, c) =>
        if evalOn r a (some line) c then none
        else some [("rule", .text n), ("deletion", .text del), ("key", arg args k)]))
  | .atMove l k d ss t fill, cur =>
    match findKey (r.entity l) (r.entities a l) (arg args k) with
    | none => .error ⟨"NotFound", [("key", arg args k)], []⟩
    | some i =>
      let before := ((r.entities a l).getD i .none).toEnt
      if ss.contains (stateOf before.dims d) then
        let now := r.entities cur l
        let e := (now.getD i .none).toEnt
        .ok (r.setList cur l (now.set i
          { e with dims := setDim e.dims (r.entity l).dims before.dims args noPick d t fill }.toValue))
      else .error (moveBroken (r.entity l).dims d ss t (some (arg args k)))
  | .atSet l k f v, cur =>
    match findKey (r.entity l) (r.entities a l) (arg args k) with
    | none => .error ⟨"NotFound", [("key", arg args k)], []⟩
    | some i =>
      let now := r.entities cur l
      let e := (now.getD i .none).toEnt
      let before := ((r.entities a l).getD i .none).toEnt
      .ok (r.setList cur l (now.set i
        { e with fields := e.fields.set f (v.eval args (before.fields.getD f .none)) }.toValue))
  | .forEach l body, cur =>
    match eachEntity r (r.entity l) a args body (r.entities a l) with
    | .error f => .error f
    | .ok items => .ok (r.setList cur l items)
  | .atE l k c, cur =>
    match findKey (r.entity l) (r.entities a l) (arg args k) with
    | none => .error ⟨"NotFound", [("key", arg args k)], []⟩
    | some i =>
      let now := r.entities cur l
      match execE r (r.entity l) a args ((r.entities a l).getD i .none).toEnt c
          (now.getD i .none).toEnt with
      | .error f => .error f
      | .ok e => .ok (r.setList cur l (now.set i e.toValue))
  | .ite c thn els, cur =>
    if evalOn r a none c then execSs r a args thn cur else execSs r a args els cur
  | .fail name payload, _ => .error ⟨name, payloadOf args none payload, []⟩

def execSs (r : RAggregate) (a : AggVal) (args : List Value) :
    List RStmt → AggVal → Except Failure AggVal
  | [], cur => .ok cur
  | s :: rest, cur =>
    match execS r a args s cur with
    | .ok next => execSs r a args rest next
    | .error f => .error f
end

/-- When a guard is false the action fails with `NotEnabled`, naming every
rule that is false (§12.3, 1; §7.15.1). -/
def guardsHold (r : RAggregate) (a : AggVal) (guards : List LExpr) : Bool :=
  guards.all fun g => evalOn r a none g

/-- The key of entity `v` of owned list `l`. -/
def RAggregate.keyOf (r : RAggregate) (l : Nat) (v : Value) : Value :=
  v.toEnt.fields.getD (r.entity l).key .none

/-- An identity that an entity of owned list `l2` shares with an entity of
list `l1` of the same entity type (§7.14.1, 2026-12-12): the first such
entity of `l2`, in list order. -/
def clashIn (r : RAggregate) (a : AggVal) (l1 l2 : Nat) : Option Value :=
  if (r.entity l1).name = (r.entity l2).name then
    (r.entities a l2).findSome? fun v =>
      if (r.entities a l1).any (fun u => (r.keyOf l1 u).eq (r.keyOf l2 v)) then
        some (r.keyOf l2 v)
      else none
  else none

/-- §12.3, 4: an identity in two owned lists of one entity type. The lists
are taken in field order: for each list, each earlier list of its entity
type, then its entities in list order. -/
def clash (r : RAggregate) (a : AggVal) : Option Value :=
  (List.range r.lists.length).findSome? fun l2 =>
    (List.range l2).findSome? fun l1 => clashIn r a l1 l2

theorem REntity.sizeOf_lists (e : REntity) : sizeOf e.lists < sizeOf e := by
  cases e; simp; omega

mutual
/-- Every entity held in the owned lists `lists` of an aggregate or entity
with fields `fields`, at every depth (§7.14.10): its entity type and its
identity, depth first, the lists in field order and each list in order. -/
def entitiesIn : List (Nat × REntity) → List Value → List (Name × Value)
  | [], _ => []
  | (f, e) :: rest, fields => itemsOf e (fields.getD f .none).items ++ entitiesIn rest fields
  termination_by ls => (sizeOf ls, 0)

def itemsOf (e : REntity) : List Value → List (Name × Value)
  | [] => []
  | v :: vs =>
    (e.name, v.toEnt.fields.getD e.key .none) :: (entitiesIn e.lists v.toEnt.fields ++ itemsOf e vs)
  termination_by vs => (sizeOf e, vs.length + 1)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ (REntity.sizeOf_lists e)
      | (apply Prod.Lex.right; simp)
end

/-- The identity of the first entry that has the entity type and the
identity of an entry before it (`seen` holds those). -/
def firstRepeat : List (Name × Value) → List (Name × Value) → Option Value
  | _, [] => none
  | seen, (n, k) :: rest =>
    if seen.any (fun (m, j) => m == n && j.eq k) then some k
    else firstRepeat ((n, k) :: seen) rest

/-- §12.3, 4, for entities that own entities (§7.14.10): an identity that
two entities of one type share anywhere in the aggregate. -/
def clashDeep (r : RAggregate) (a : AggVal) : Option Value :=
  firstRepeat [] (entitiesIn r.lists a.fields)

/-- §12.3, 4: the result of a change, unless two owned lists of one entity
type share an identity, at any depth (`DuplicateKey`). -/
def finish (r : RAggregate) (result : AggVal) : Except Failure (Option AggVal) :=
  match clash r result with
  | some key => .error ⟨"DuplicateKey", [("key", key)], []⟩
  | none =>
    match clashDeep r result with
    | some key => .error ⟨"DuplicateKey", [("key", key)], []⟩
    | none => .ok (some result)

/-- §12.3: runs action `act` on `a`. The result is the new aggregate, `none`
for a delete action, or the failure. -/
def exec (r : RAggregate) (act : RAction) (a : AggVal) (args : List Value) :
    Except Failure (Option AggVal) :=
  if guardsHold r a act.guards then
    if act.delete then .ok none
    else
      match execSs r a args act.body a with
      | .ok result => finish r result
      | .error f => .error f
  else .error (notEnabled ((act.guards.zip act.ruleNames).filterMap fun (g, rule, action) =>
    if evalOn r a none g then none
    else some ([("rule", .text rule)] ++
      if action.isEmpty then [] else [("action", .text action)])))

/-- §12.2: a `new` action. Every field from the arguments, every dimension
in the action's start state. -/
def create (c : RCreate) (args : List Value) : AggVal :=
  { fields := c.fields.map (·.eval args .none),
    dims := c.start.map fun (state, fields) => (state, fields.map (arg args)) }

/-! ## Running a command (SPEC §12.2) -/

/-- What a run holds: per let its aggregate (none before its member ran and
after a delete). -/
structure Store where
  lets : List (Option AggVal) := []
  deriving Repr, Inhabited

inductive Traced where
  /-- The aggregate (of type `aggregate`) as it is after the member. -/
  | aggregate (aggregate : Nat) (value : AggVal)
  /-- The aggregate a delete action removed, as it was before. -/
  | deleted (aggregate : Nat) (value : AggVal)
  deriving Repr, Inhabited

/-- One member: the store after it and its trace entry, or the failure. -/
def runStep (program : List RAggregate) (store : Store) : Step → Except Failure (Store × Traced)
  | .create bind aggregate c args =>
    let r := program.getD aggregate {}
    let made := create (r.creates.getD c {}) args
    .ok ({ lets := store.lets.set bind (some made) }, .aggregate aggregate made)
  | .call target aggregate action args =>
    let r := program.getD aggregate {}
    match store.lets.getD target none with
    | none => .error ⟨"Gone", [], []⟩  -- ruled out by E0240 and E0244
    | some a =>
      match exec r (r.actions.getD action {}) a args with
      | .error f => .error f
      | .ok (some result) =>
        .ok ({ store with lets := store.lets.set target (some result) }, .aggregate aggregate result)
      | .ok none =>
        .ok ({ store with lets := store.lets.set target none }, .deleted aggregate a)

/-- The result of a command (§12.4), before it is written as JSON. -/
structure Outcome where
  /-- The 1-based number of the member that failed, and its failure. -/
  failure : Option (Nat × Failure) := none
  trace : List (Nat × Traced) := []
  /-- The aggregates that exist at the end, per let. -/
  aggregates : List (Option AggVal) := []
  deriving Repr, Inhabited

/-- The members in order; `number` is the 1-based number of the next one.
A failing member ends the run and nothing is kept (§12.2). -/
def runSteps (program : List RAggregate) :
    List Step → Nat → Store → List (Nat × Traced) → Outcome
  | [], _, store, trace => { trace := trace.reverse, aggregates := store.lets }
  | step :: rest, number, store, trace =>
    match runStep program store step with
    | .error f => { failure := some (number, f), trace := trace.reverse, aggregates := [] }
    | .ok (next, entry) => runSteps program rest (number + 1) next ((number, entry) :: trace)

/-- §12.2: a run starts with no aggregates. -/
def run (program : List RAggregate) (command : Command) : Outcome :=
  runSteps program command.steps 1
    { lets := command.lets.map fun _ => none } []

end Entia.Run
