import Entia.Core.ActionData
import Entia.Core.Skip

/-!
# Invariants that read data: what is proved of them (SPEC.md §7.44)

An invariant of an aggregate that reads data is a `DataRule`: an
expression whose parameters are the aggregate's fields, in order, followed
by one `Bool` per test of the aggregate's own states it makes.

The front end states, per constructor and per change action, a *step*
(`PStep`): expressions and statements of the run form that say what the
aggregate is after the constructor or the action. The prover
(`crates/entia_prove`) proves of every step that its `goals` hold whenever
its `requires` and `holds` do and its `ok` slot is true.

This file makes the steps again from the run form (`createStep`,
`actionStep`), so that `entia-ref --audit` compares them with the ones the
front end made: a step that differs is a failed audit.

TRUSTED DEFINITIONS: `DataRule`, `RuleAt`, `EntityRuleAt`, `SStmt`, `PStep`,
`testExpr`, `createStep`, `actionStep` with what it reads a body with
(`oneItem`, `eachItem`, `byIdentity`, `byLeaf`, `memberTest`, `quantAt`,
`eachAt`, `Expr.lift`), and for entities (§7.45.3) `entityPaths` and
`entityGoals`: one step per action proves the invariants of the aggregate
and of every entity at any depth on the whole aggregate it makes. They are
the meaning of §7.44.3 and §7.45.3; review them like spec text.
-/

namespace Entia.Verify
open Entia.Core Entia.Run

/-- An invariant that reads data (§7.44.1): parameter `k` of `expr` is
field `k` of the aggregate; after the fields comes one `Bool` per test. -/
structure DataRule where
  name : Name := ""
  tests : List LExpr := []
  expr : Expr := .bool true
  deriving Repr, Inhabited

/-- Rule `rule` of the aggregate on these arguments. -/
structure RuleAt where
  rule : Nat
  args : List Expr
  deriving Repr, Inhabited

/-- A statement of a step: only `let` and `if`. -/
inductive SStmt where
  | letS (k : Nat) (e : Expr)
  | ifS (c : Expr) (thn els : List SStmt)
  deriving Repr, Inhabited

mutual
/-- The statements as a block of a function, followed by `rest`. -/
def SStmt.block : SStmt → Block → Block
  | .letS k e, rest => .letS k e rest
  | .ifS c thn els, rest => .ifS c (blockOf thn .done) (blockOf els .done) rest

def blockOf : List SStmt → Block → Block
  | [], rest => rest
  | s :: more, rest => s.block (blockOf more rest)
end

/-- An invariant of an entity that reads data, for every entity of an owned
list at any depth (§7.45.3): of every entity of `list` (an owned list of
the aggregate, as an expression of the step), and down `path` of every
entity of the list there. -/
structure EntityRuleAt where
  entity : Name
  rule : Nat
  path : List Nat
  list : Expr
  deriving Repr, Inhabited

/-- A step (§7.44.3). Its parameters are those the constructor or the
action's values have, then the ones of types `extra`. -/
structure PStep where
  extra : List Ty := []
  requires : List Expr := []
  holds : List RuleAt := []
  body : List SStmt := []
  ok : Nat := 0
  goals : List RuleAt := []
  /-- The invariants of entities that hold before it (§7.45.3). -/
  entityHolds : List EntityRuleAt := []
  /-- The invariants of entities after it. -/
  entityGoals : List EntityRuleAt := []
  deriving Repr, Inhabited

/-- `t` is one of the states `ss`. -/
def isAny (t : Expr) : List Nat → Expr
  | [] => .bool false
  | s :: rest => rest.foldl (fun acc (s' : Nat) => .or acc (.equal t (.int s'))) (.equal t (.int s))

/-- A test of the aggregate's own states as an expression, `tag d` being
the state dimension `d` (one of the `dims` dimensions) is in; none for a
test that reads an owned list or a loop's entity. -/
def testExpr (dims : Nat) (tag : Nat → Expr) (t : LExpr)
    (value : Nat → Option Expr := fun _ => none) : Option Expr :=
  match t with
  | .is d ss => if d < dims then some (isAny (tag d) ss) else none
  | .not e => (testExpr dims tag e value).map .not
  | .and a b =>
    match testExpr dims tag a value, testExpr dims tag b value with
    | some x, some y => some (.and x y)
    | _, _ => none
  | .or a b =>
    match testExpr dims tag a value, testExpr dims tag b value with
    | some x, some y => some (.or x y)
    | _, _ => none
  | .lit b => some (.bool b)
  -- The part on data of a rule (§7.7.1): the `Bool` expression `value k`.
  | .value k => value k
  | _ => none

/-- The rules on `fields`, their tests read with `tag`. -/
def rulesAt (dims : Nat) (rules : List DataRule) (fields : List Expr) (tag : Nat → Expr) :
    List RuleAt :=
  rules.zipIdx.map fun (rule, i) =>
    { rule := i,
      args := fields ++ rule.tests.map fun t => (testExpr dims tag t).getD (.bool false) }

/-- Every test of every rule is one of the aggregate's own states. -/
def rulesPlain (dims : Nat) (rules : List DataRule) : Bool :=
  rules.all fun rule => rule.tests.all fun t => (testExpr dims (fun _ => .bool false) t).isSome

/-! ## Constructors -/

/-- A field of a constructor with `n` parameters: a parameter, or past them
a value it worked out (§7.25.1). -/
def createField (n : Nat) : Val → Expr
  | .param p => if p < n then .param p else .letVal (p - n)
  | .some p => .some (.param p)
  | _ => .none

/-- What must hold of the let slots for a return of a constructor with `if`
to be made: every condition on the way to it (§7.57), `true` for none. -/
def wayExpr : List Nat → Expr
  | [] => .bool true
  | [k] => .letVal k
  | k :: rest => .and (.letVal k) (wayExpr rest)

/-- The step of a constructor with `params` parameters (§7.44.3): its rules
on data hold, its values `d.lets` are worked out in the let slots, then
`ok`, which holds where the way to the return does (§7.57); every field is a
parameter or a value and every dimension starts in the state named. With
`draft` the identity, field `key` of type `keyTy`, is left out (§7.34.2): it
is one more parameter. -/
def createStep (dims : Nat) (rules : List DataRule) (params : Nat) (c : RCreate)
    (d : DCreate) (draft : Option (Nat × Ty)) : PStep :=
  let fields := c.fields.map (createField params)
  let (fields, extra) := match draft with
    | some (key, keyTy) => (fields.insertIdx key (.param params), [keyTy])
    | none => (fields, [])
  let ok := d.lets.length
  { extra, requires := d.rules.map (·.2),
    body := d.lets.zipIdx.map (fun (e, k) => .letS k e) ++ [.letS ok (wayExpr d.path)], ok,
    goals := rulesAt dims rules fields fun d => .int ((c.start.getD d (0, [])).1) }

/-- A test of states inside the members that change the entity of a step:
`is` reads the aggregate's states, `line` the states of the `for each`'s
entity when that is the step's (`line`), a condition on data (§7.56) the
value `data` gives it, read as `value = true` (the run takes the branch
when the value worked out is `true`, `Entia.Run.atomOf`), and nothing else
is read. -/
def memberTest (tag : Nat → Expr) (line : Option (Nat → Expr))
    (data : Nat → Nat → Option Expr) (t : LExpr)
    (quant : LExpr → Option Expr := fun _ => none) : Option Expr :=
  match t with
  | .is d ss => some (isAny (tag d) ss)
  | .lit b => some (.bool b)
  | .line d ss => line.map fun l => isAny (l d) ss
  | .data l p => (data l p).map fun e => .equal e (.bool true)
  -- The part on data of a condition outside any loop (§7.7.1): its let
  -- slot, read as `value = true` (`Entia.Run.valueOf`).
  | .value k => some (.equal (.letVal k) (.bool true))
  -- A test over an owned list: the `Bool` the step gives it (`quant`),
  -- read as `value = true`.
  | .all l d ss => (quant (.all l d ss)).map fun e => .equal e (.bool true)
  | .any l d ss => (quant (.any l d ss)).map fun e => .equal e (.bool true)
  | .each l p => (quant (.each l p)).map fun e => .equal e (.bool true)
  | .not e => (memberTest tag line data e quant).map .not
  | .and a b =>
    match memberTest tag line data a quant, memberTest tag line data b quant with
    | some x, some y => some (.and x y)
    | _, _ => none
  | .or a b =>
    match memberTest tag line data a quant, memberTest tag line data b quant with
    | some x, some y => some (.or x y)
    | _, _ => none
  -- A test over one of the loop entity's own lists: as `quant` reads it.
  | .sub a l d ss => (quant (.sub a l d ss)).map fun e => .equal e (.bool true)

/-- The tests over owned lists of a condition (`all`, `any`, `each`), in
order: each one more unknown `Bool` of a step (`Ctx.cond`, `ECtx.cond`). -/
def _root_.Entia.Core.LExpr.quants : LExpr → List LExpr
  | .all l d ss => [.all l d ss]
  | .any l d ss => [.any l d ss]
  | .each l p => [.each l p]
  | .not e => e.quants
  | .and a b => a.quants ++ b.quants
  | .or a b => a.quants ++ b.quants
  | _ => []

/-- The unknown `Bool` of a test over an owned list: the parameter `base`
past the first of `qs` that is that test. -/
def quantParam (qs : List LExpr) (base : Nat) (q : LExpr) : Option Expr :=
  (qs.idxOf? q).map fun i => .param (base + i)

/-- A condition tests a dimension the aggregate has, and, where it reads
the step's entity (`line`), one the entity has. -/
def condOk (aDims eDims : Nat) (line : Bool) : LExpr → Bool
  | .is d _ => d < aDims
  | .line d _ => !line || d < eDims
  | .not x => condOk aDims eDims line x
  | .and x y => condOk aDims eDims line x && condOk aDims eDims line y
  | .or x y => condOk aDims eDims line x && condOk aDims eDims line y
  | _ => true

/-- Filling in the atoms the run fills keeps what a condition tests. -/
theorem condOk_fill (aDims eDims : Nat) (line : Bool) (o : LExpr → Bool) :
    ∀ c : LExpr, condOk aDims eDims line (c.fill o) = condOk aDims eDims line c
  | .not x => by simp [LExpr.fill, condOk, condOk_fill aDims eDims line o x]
  | .and x y => by
    simp [LExpr.fill, condOk, condOk_fill aDims eDims line o x, condOk_fill aDims eDims line o y]
  | .or x y => by
    simp [LExpr.fill, condOk, condOk_fill aDims eDims line o x, condOk_fill aDims eDims line o y]
  | .is _ _ | .line _ _ | .lit _ | .all _ _ _ | .any _ _ _ | .each _ _ | .sub _ _ _ _
  | .data _ _ | .value _ => by simp [LExpr.fill, condOk]

/-! ## Change actions -/

/-- What making a step reads: the types of the aggregate's fields, the
field of each owned list, how many parameters the action has, the first
parameter that is the state of a dimension, how many dimensions there
are, and the let slot of `ok`. -/
structure Ctx where
  fields : List Ty
  lists : List Nat
  n : Nat
  tags : Nat
  dims : Nat
  ok : Nat
  /-- The identity of the entity of each owned list, among its fields. -/
  keys : List Nat := []
  /-- The entity of each owned list. -/
  ents : List REntity := []

def Ctx.fieldSlot (c : Ctx) (f : Nat) : Nat := c.ok + 1 + f

def Ctx.tagSlot (c : Ctx) (d : Nat) : Nat := c.ok + 1 + c.fields.length + d

def Ctx.tag (c : Ctx) (d : Nat) : Expr := .param (c.tags + d)

/-- The parameter after the unknown ones `unknown`: one about which
nothing is known but its type. An unknown parameter is a field after a
change the steps do not say (`some field`), or whether a condition that
reads an owned list holds (`none`). -/
def Ctx.unknown (c : Ctx) (unknown : List (Option Nat)) : Expr :=
  .param (c.tags + c.dims + unknown.length)

/-- A field after a change the steps do not say (§7.44.5). -/
def Ctx.unknownField (c : Ctx) (f : Nat) (unknown : List (Option Nat)) :
    List SStmt × List (Option Nat) :=
  ([.letS (c.fieldSlot f) (c.unknown unknown)], unknown ++ [some f])

/-- A condition: its tests of the aggregate's states and its parts on data
(`memberTest`), each test over an owned list one more unknown `Bool`; or
one unknown `Bool` for the whole condition when it reads what the step
cannot say. -/
def Ctx.cond (c : Ctx) (cond : LExpr) (unknown : List (Option Nat)) : Expr × List (Option Nat) :=
  let qs := cond.quants
  match if condOk c.dims 0 false cond then
      memberTest c.tag none (fun _ _ => none) cond (quantParam qs (c.tags + c.dims + unknown.length))
    else none with
  | some e => (e, unknown ++ qs.map fun _ => none)
  | none => (c.unknown unknown, unknown ++ [none])

/-- The types of the unknown parameters. -/
def Ctx.types (c : Ctx) (unknown : List (Option Nat)) : List Ty :=
  unknown.map fun
    | some f => c.fields.getD f .bool
    | none => .bool

/-- The field of an owned list before the step. -/
def Ctx.before (c : Ctx) (l : Nat) : Expr := .field (.param 0) (c.lists.getD l 0)

/-- The position from 0 of the entity of owned list `l` whose identity is
argument `k`, in the list before the step (`findKey`); -1 when none is. -/
def Ctx.find (c : Ctx) (l k : Nat) : Expr :=
  .listFind (c.before l) (c.keys.getD l 0) (.param (1 + k))

/-- A position was found. -/
def found (e : Expr) : Expr := .order .ge false e (.int 0)

mutual
/-- `e` with every parameter from `cut` on `k` places further on: what it
reads inside `k` more maps over lists, the parameters below `cut` being
those maps' own items. -/
def Expr.lift (cut k : Nat) : Expr → Expr
  | .param p => .param (if cut ≤ p then p + k else p)
  | .bool b => .bool b
  | .int i => .int i
  | .text t => .text t
  | .dec x => .dec x
  | .none => .none
  | .letVal k => .letVal k
  | .some e => .some (Expr.lift cut k e)
  | .shape e s fs => .shape (Expr.lift cut k e) s fs
  | .field e f => .field (Expr.lift cut k e) f
  | .neg t e => .neg t (Expr.lift cut k e)
  | .not e => .not (Expr.lift cut k e)
  | .length e => .length (Expr.lift cut k e)
  | .trim e => .trim (Expr.lift cut k e)
  | .count e => .count (Expr.lift cut k e)
  | .isInt e => .isInt (Expr.lift cut k e)
  | .toInt e => .toInt (Expr.lift cut k e)
  | .isNone e => .isNone (Expr.lift cut k e)
  | .held e => .held (Expr.lift cut k e)
  | .inCase a b e => .inCase a b (Expr.lift cut k e)
  | .isCase a e => .isCase a (Expr.lift cut k e)
  | .caseOf a e => .caseOf a (Expr.lift cut k e)
  | .entityState e d => .entityState (Expr.lift cut k e) d
  | .entityMove e d t => .entityMove (Expr.lift cut k e) d t
  | .list es => .list (Expr.liftAll cut k es)
  | .record v es => .record v (Expr.liftAll cut k es)
  | .call f es => .call f (Expr.liftAll cut k es)
  | .join es => .join (Expr.liftAll cut k es)
  | .withFields e fs => .withFields (Expr.lift cut k e) (Expr.liftFields cut k fs)
  | .entityWith e fs => .entityWith (Expr.lift cut k e) (Expr.liftFields cut k fs)
  | .arith o t a b => .arith o t (Expr.lift cut k a) (Expr.lift cut k b)
  | .order o t a b => .order o t (Expr.lift cut k a) (Expr.lift cut k b)
  | .equal a b => .equal (Expr.lift cut k a) (Expr.lift cut k b)
  | .itemAt a b => .itemAt (Expr.lift cut k a) (Expr.lift cut k b)
  | .append a b => .append (Expr.lift cut k a) (Expr.lift cut k b)
  | .and a b => .and (Expr.lift cut k a) (Expr.lift cut k b)
  | .or a b => .or (Expr.lift cut k a) (Expr.lift cut k b)
  | .implies a b => .implies (Expr.lift cut k a) (Expr.lift cut k b)
  | .remainder a b => .remainder (Expr.lift cut k a) (Expr.lift cut k b)
  | .orElse t a b => .orElse t (Expr.lift cut k a) (Expr.lift cut k b)
  | .listFind a f b => .listFind (Expr.lift cut k a) f (Expr.lift cut k b)
  | .listRemoveAt a b => .listRemoveAt (Expr.lift cut k a) (Expr.lift cut k b)
  | .listUpdate a b item =>
    .listUpdate (Expr.lift cut k a) (Expr.lift cut k b) (Expr.lift (cut + 1) k item)
  | .listMap a item => .listMap (Expr.lift cut k a) (Expr.lift (cut + 1) k item)
  | .listAll a item => .listAll (Expr.lift cut k a) (Expr.lift (cut + 1) k item)
  | .choose c a b => .choose (Expr.lift cut k c) (Expr.lift cut k a) (Expr.lift cut k b)

def Expr.liftAll (cut k : Nat) : List Expr → List Expr
  | [] => []
  | e :: rest => Expr.lift cut k e :: Expr.liftAll cut k rest

def Expr.liftFields (cut k : Nat) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (f, e) :: rest => (f, Expr.lift cut k e) :: Expr.liftFields cut k rest
end

/-- A value given to a field of an entity inside `depth` maps over lists
(0 outside any): there parameter `depth` is the aggregate before the
step, the action's parameters follow it, and parameters 0 to `depth - 1`
are the entities of the loops around, the innermost first. -/
def Ctx.inner (c : Ctx) (depth : Nat) : Val → Option Expr
  | .param p => some (if p < c.n then .param (depth + 1 + p) else .letVal (p - c.n))
  | .some p => some (.some (.param (depth + 1 + p)))
  | _ => none

/-- The value field `f` of an entity is given inside `depth` maps: a
value (`inner`), or the field's list of `before`, the entity before the
step, with a parameter appended (§7.14.3, as `Entia.Run.execE` makes it). -/
def Ctx.setVal (c : Ctx) (depth : Nat) (before : Expr) (f : Nat) : Val → Option Expr
  | .appended p => some (.append (.field before f) (.param (depth + 1 + p)))
  | v => c.inner depth v

/-- A value of a `for each` (§7.12.13), per entity of the outermost loop a
map over the list of each loop nested in it, taken down the fields `path`
those loops walk: the value for the entity of the innermost. -/
def peelVal : List Nat → Expr → Option Expr
  | [], v => some v
  | f :: fs, .listMap (.field (.param 0) g) item => if f == g then peelVal fs item else none
  | _ :: _, _ => none

/-- The value in let slot `k` among `vals` for the entity of the innermost
of the loops along `path` (`peelVal`). -/
def eachAt (vals : List (Nat × Expr)) (k : Nat) (path : List Nat) : Option Expr :=
  (vals.lookup k).bind (peelVal path)

/-- A test over an owned list of the aggregate (`all`, `any`), or over one
of the loop entity's own lists (`sub`), before the step, inside `depth`
maps: whether every entity (or one) is in one of the states. -/
def Ctx.quantAt (c : Ctx) (ent : REntity) (depth : Nat) : LExpr → Option Expr
  | .all l d ss =>
    some (.listAll (.field (.param depth) (c.lists.getD l 0)) (isAny (.entityState (.param 0) d) ss))
  | .any l d ss =>
    some (.not (.listAll (.field (.param depth) (c.lists.getD l 0))
      (.not (isAny (.entityState (.param 0) d) ss))))
  | .sub true l d ss =>
    if l < ent.lists.length then
      some (.listAll (.field (.param 0) (ent.list l).1) (isAny (.entityState (.param 0) d) ss))
    else none
  | .sub false l d ss =>
    if l < ent.lists.length then
      some (.not (.listAll (.field (.param 0) (ent.list l).1)
        (.not (isAny (.entityState (.param 0) d) ss))))
    else none
  | _ => none

mutual
/-- What a member of `for each` makes of the entity `item` of type `ent`,
inside the loops along `path` and one more map (the entity before the
step is parameter 0; §7.45.9, as `Entia.Run.execE` runs it): a set field,
a move (a filter), `append` to one of its own lists, a `for each` over one
of its own lists (the list made anew the same way, at any depth), and
`if`. A field given a value worked out for the entity (§7.12.13) is that
value's expression among `vals` (`eachAt`). -/
def oneItem (c : Ctx) (vals : List (Nat × Expr)) (ent : REntity) (path : List Nat) :
    EStmt → Expr → Option Expr
  | .set f v, item =>
    (c.setVal (path.length + 1) (.param 0) f v).map fun e => .entityWith item [(f, e)]
  | .setEach f _ p, item =>
    if c.n ≤ p then (eachAt vals (p - c.n) path).map fun e => .entityWith item [(f, e)]
    else none
  | .move d ss t _, item =>
    some (.choose (isAny (.entityState (.param 0) d) ss) (.entityMove item d t) item)
  | .add l p, item =>
    if l < ent.lists.length then
      let f := (ent.list l).1
      some (.entityWith item [(f, .append (.field (.param 0) f) (.param (path.length + 2 + p)))])
    else none
  | .forEach l body, item =>
    if l < ent.lists.length then
      let f := (ent.list l).1
      (eachItem c vals (ent.list l).2 (path ++ [f]) body (.param 0)).map fun e =>
        .entityWith item [(f, .listMap (.field (.param 0) f) e)]
    else none
  | .ite cond thn els, item =>
    match memberTest (fun d => .param (path.length + 1 + c.tags + d))
        (some fun d => .entityState (.param 0) d)
        (fun _ p => if c.n ≤ p then eachAt vals (p - c.n) path else none) cond
        (c.quantAt ent (path.length + 1)),
      eachItem c vals ent path thn item, eachItem c vals ent path els item with
    | some e, some a, some b => some (.choose e a b)
    | _, _, _ => none
  | _, _ => none

def eachItem (c : Ctx) (vals : List (Nat × Expr)) (ent : REntity) (path : List Nat) :
    List EStmt → Expr → Option Expr
  | [], item => some item
  | s :: rest, item =>
    match oneItem c vals ent path s item with
    | some item => eachItem c vals ent path rest item
    | none => none
end

/-- A `for each` over owned list `l`: the list after it is the entity
`eachItem` makes of each entity before the step, or unknown where the
steps do not follow the body. -/
def Ctx.forEachStep (c : Ctx) (l : Nat) (vals : List (Nat × Expr)) (body : List EStmt)
    (u : List (Option Nat)) : List SStmt × List (Option Nat) :=
  match eachItem c vals (c.ents.getD l default) [] body (.param 0) with
  | some item => ([.letS (c.fieldSlot (c.lists.getD l 0)) (.listMap (c.before l) item)], u)
  | none => c.unknownField (c.lists.getD l 0) u

/-- A change of a change by identity: of the entity of `list` (a list of
entities of type `ent`, read before the step) whose identity is argument
`k`, at any depth (§7.45.9, as `Entia.Run.execE` runs it): it is found
in the list before the step and changed where it is in the list as it is
so far. Gives that every entity on the way is found, the test of a move's
sources (the action fails otherwise), the position, and the entity made
inside `depth` maps (parameter 0 the entity as it is so far). -/
def byLeaf (c : Ctx) (ent : REntity) (one found : Expr) (depth : Nat) :
    EStmt → Option (Expr × Option Expr × Expr)
  | .set f v =>
    (c.setVal depth (Expr.lift 0 depth one) f v).map fun e =>
      (found, none, .entityWith (.param 0) [(f, e)])
  | .move d ss t _ => some (found, some (isAny (.entityState one d) ss), .entityMove (.param 0) d t)
  | .add l p =>
    if l < ent.lists.length then
      let f := (ent.list l).1
      some (found, none, .entityWith (.param 0)
        [(f, .append (.field (Expr.lift 0 depth one) f) (.param (depth + 1 + p)))])
    else none
  | .drop l k _ _ _ =>
    if l < ent.lists.length then
      let (f, child) := ent.list l
      let pos := Expr.listFind (.field one f) child.key (.param (1 + k))
      some (.and found (.order .ge false pos (.int 0)), none, .entityWith (.param 0)
        [(f, .listRemoveAt (.field (Expr.lift 0 depth one) f) (Expr.lift 0 depth pos))])
    else none
  | _ => none

/-- The position from 0 of the entity of `list` (entities of type `ent`)
whose identity is argument `k`; -1 when none is. -/
def byPos (ent : REntity) (list : Expr) (k : Nat) : Expr := .listFind list ent.key (.param (1 + k))

/-- That entity. -/
def byOne (ent : REntity) (list : Expr) (k : Nat) : Expr := .itemAt list (byPos ent list k)

/-- It is found. -/
def byFound (pos : Expr) : Expr := .order .ge false pos (.int 0)

/-- A change by identity of an entity of list `l` of the entity found at
`pos` (`inner`): the entity found is changed there too, inside `depth`
maps. -/
def nestBy (ent : REntity) (pos : Expr) (depth l : Nat)
    (inner : Option (Expr × Option Expr × Expr × Expr)) : Option (Expr × Option Expr × Expr × Expr) :=
  let f := (ent.list l).1
  inner.map fun (iFound, src, iPos, item) =>
    (.and (byFound pos) iFound, src, pos, .entityWith (.param 0)
      [(f, .listUpdate (.field (.param 0) f) (Expr.lift 0 depth iPos) item)])

/-- The entity found by identity in `list` (its position `pos`): the
change of it (`byLeaf`), or a change by identity of an entity of one of
its own lists. -/
def byIdentity (c : Ctx) (ent : REntity) (list : Expr) (k depth : Nat) :
    EStmt → Option (Expr × Option Expr × Expr × Expr)
  | .byKey l k' e =>
    if l < ent.lists.length then
      nestBy ent (byPos ent list k) depth l
        (byIdentity c (ent.list l).2 (.field (byOne ent list k) (ent.list l).1) k' (depth + 1) e)
    else none
  | .atMove l k' d ss t fill =>
    if l < ent.lists.length then
      let child := (ent.list l).2
      let list' := Expr.field (byOne ent list k) (ent.list l).1
      nestBy ent (byPos ent list k) depth l
        ((byLeaf c child (byOne child list' k') (byFound (byPos child list' k')) (depth + 1)
          (.move d ss t fill)).map fun (fd, src, item) => (fd, src, byPos child list' k', item))
    else none
  | other => (byLeaf c ent (byOne ent list k) (byFound (byPos ent list k)) depth other).map
      fun (fd, src, item) => (fd, src, byPos ent list k, item)

/-- A change by identity of an entity of owned list `l` as statements of
the step (`byIdentity`), or the list unknown. -/
def Ctx.atStep (c : Ctx) (l k : Nat) (change : EStmt) (u : List (Option Nat)) :
    List SStmt × List (Option Nat) :=
  let slot := c.fieldSlot (c.lists.getD l 0)
  match byIdentity c (c.ents.getD l default) (c.before l) k 1 change with
  | some (fd, src, pos, item) =>
    ([.ifS fd
      ((match src with
        | some t => [.letS c.ok (.and (.letVal c.ok) t)]
        | none => []) ++ [.letS slot (.listUpdate (.letVal slot) pos item)])
      [.letS c.ok (.bool false)]], u)
  | none => c.unknownField (c.lists.getD l 0) u

/-- The values of a `for each` (§7.12.13): slot `k` holds the value of
expression `e` for every entity of list `l` before the step. -/
def Ctx.eachLets (c : Ctx) (l : Nat) (vals : List (Nat × Expr)) : List SStmt :=
  vals.map fun (k, e) => .letS k (.listMap (c.before l) e)

/-- A member of an expanded body as statements of the step. An `if` is
never a member here (it is a `DStmt.ite`, `stepD`), nor is a `fail`. A
change of an owned list is what `Entia.Run.execS` makes of it (§7.45.9),
or unknown where the steps do not follow it. -/
def stepR (c : Ctx) : RStmt → List (Option Nat) → List SStmt × List (Option Nat)
  -- The dimension is in one of the sources before the step, or the
  -- action fails (§12.3).
  | .move d ss t _, u =>
    ([.letS c.ok (.and (.letVal c.ok) (isAny (c.tag d) ss)), .letS (c.tagSlot d) (.int t)], u)
  | .set f (.param p), u =>
    ([.letS (c.fieldSlot f) (if p < c.n then .param (1 + p) else .letVal (p - c.n))], u)
  | .set f (.some p), u => ([.letS (c.fieldSlot f) (.some (.param (1 + p)))], u)
  | .set f (.appended _), u => c.unknownField f u
  | .set f (.removed _), u => c.unknownField f u
  | .append f p, u =>
    ([.letS (c.fieldSlot f) (.append (.field (.param 0) f) (.param (1 + p)))], u)
  | .remove f _, u => c.unknownField f u
  | .add l p, u =>
    ([.letS (c.fieldSlot (c.lists.getD l 0)) (.append (c.before l) (.param (1 + p)))], u)
  | .drop l k _ _ _, u =>
    ([.ifS (found (c.find l k))
      [.letS (c.fieldSlot (c.lists.getD l 0)) (.listRemoveAt (c.before l) (c.find l k))]
      [.letS c.ok (.bool false)]], u)
  | .atMove l k d ss t fill, u => c.atStep l k (.move d ss t fill) u
  | .atSet l k f v, u => c.atStep l k (.set f v) u
  | .forEach l body, u => c.forEachStep l [] body u
  | .atE l k e, u => c.atStep l k e u
  | .ite _ _ _, u => ([.letS c.ok (.bool false)], u)
  | .fail _ _, u => ([.letS c.ok (.bool false)], u)

mutual
/-- A member of an action's body as statements of the step. -/
def stepD (c : Ctx) : DStmt → List (Option Nat) → List SStmt × List (Option Nat)
  | .plain s, u => stepR c s u
  | .letS k e, u => ([.letS k e], u)
  | .ite cond thn els, u =>
    let (e, u) := c.cond cond u
    let (t, u) := stepDs c thn u
    let (f, u) := stepDs c els u
    ([.ifS e t f], u)
  -- §7.12.13: each value, for every entity of the list before the step,
  -- then the loop with the values read.
  | .forEachD l vals body, u =>
    (c.eachLets l vals ++ (c.forEachStep l vals body u).1, (c.forEachStep l vals body u).2)

def stepDs (c : Ctx) : List DStmt → List (Option Nat) → List SStmt × List (Option Nat)
  | [], u => ([], u)
  | s :: rest, u =>
    let (here, u) := stepD c s u
    let (more, u) := stepDs c rest u
    (here ++ more, u)
end

/-- A value given in a member: a parameter of the action, or a let that
came before (`next` is the first let slot not yet set). -/
def valFits (c : Ctx) (next : Nat) : Val → Bool
  | .param p => p < c.n || p - c.n < next
  | .some p => p < c.n
  | _ => true

/-- Every test of the aggregate's own states in a condition of a `for each`
member is of one of its dimensions. -/
def memberDims (dims : Nat) : LExpr → Bool
  | .is d _ => d < dims
  | .value _ => false
  | .not e => memberDims dims e
  | .and a b => memberDims dims a && memberDims dims b
  | .or a b => memberDims dims a && memberDims dims b
  | _ => true

/-- Every condition on data in a condition of a `for each` member reads a
value of the action's data worked out before (`next` is the first let slot
not yet set, §7.56). -/
def dataFits (n next : Nat) : LExpr → Bool
  | .data _ p => n ≤ p && p - n < next
  | .value _ => false
  | .not e => dataFits n next e
  | .and a b => dataFits n next a && dataFits n next b
  | .or a b => dataFits n next a && dataFits n next b
  | _ => true

mutual
/-- The values the members of a `for each` give fit (`valFits`), and its
conditions test dimensions there are (`memberDims`). -/
def eachFits (c : Ctx) (next : Nat) : List EStmt → Bool
  | [] => true
  | s :: rest => oneFits c next s && eachFits c next rest

def oneFits (c : Ctx) (next : Nat) : EStmt → Bool
  | .set _ v => valFits c next v
  | .ite cond thn els => memberDims c.dims cond && dataFits c.n next cond &&
    eachFits c next thn && eachFits c next els
  | .byKey _ _ x => oneFits c next x
  | .forEach _ body => eachFits c next body
  | .setEach _ _ p => c.n ≤ p && p - c.n < next
  | _ => true
end

/-- What the steps read a plain member of a body as: its fields, lists
and dimensions are the aggregate's, a parameter it gives is one of the
action's or a let that came before (`next` is the first let slot not yet
set), and it is neither an `if` nor a `fail`. -/
def plainFits (c : Ctx) (next : Nat) : RStmt → Bool
  | .move d _ _ _ => d < c.dims
  | .set f (.param p) => f < c.fields.length && (p < c.n || p - c.n < next)
  | .set f (.some p) => f < c.fields.length && p < c.n
  | .set f _ => f < c.fields.length
  | .append f p => f < c.fields.length && p < c.n &&
    (match c.fields.getD f .bool with
     | .list _ => true
     | _ => false)
  | .remove f _ => f < c.fields.length
  | .add l p => c.lists.getD l 0 < c.fields.length && l < c.lists.length && p < c.n &&
    (match c.fields.getD (c.lists.getD l 0) .bool with
     | .list _ => true
     | _ => false)
  | .drop l k _ _ _ => c.lists.getD l 0 < c.fields.length && l < c.lists.length && k < c.n
  | .atMove l k _ _ _ _ => c.lists.getD l 0 < c.fields.length && l < c.lists.length && k < c.n
  | .atSet l k _ v => c.lists.getD l 0 < c.fields.length && l < c.lists.length && k < c.n &&
    valFits c next v
  | .forEach l body => c.lists.getD l 0 < c.fields.length && l < c.lists.length &&
    eachFits c next body
  | .atE l _ x => c.lists.getD l 0 < c.fields.length && oneFits c next x
  | .ite _ _ _ => false
  | .fail _ _ => false

/-- The let slots of the values of a `for each` (§7.12.13) are numbered in
order, below `ok`: the first let slot not set after them. -/
def slotsFit (c : Ctx) : List (Nat × Expr) → Nat → Option Nat
  | [], next => some next
  | (k, _) :: rest, next => if next ≤ k ∧ k < c.ok then slotsFit c rest (k + 1) else none

mutual
/-- The body is one the steps read right (`plainFits`), and its lets are
numbered in the order written, below `ok`: the first let slot not set
after the member, none when the member does not fit. -/
def fits (c : Ctx) : DStmt → Nat → Option Nat
  | .plain s, next => if plainFits c next s then some next else none
  | .letS k _, next => if next ≤ k ∧ k < c.ok then some (k + 1) else none
  | .ite _ thn els, next =>
    match allFit c thn next with
    | some next => allFit c els next
    | none => none
  | .forEachD l vals body, next =>
    match slotsFit c vals next with
    | some next => if plainFits c next (.forEach l body) then some next else none
    | none => none

def allFit (c : Ctx) : List DStmt → Nat → Option Nat
  | [], next => some next
  | s :: rest, next =>
    match fits c s next with
    | some next => allFit c rest next
    | none => none
end

def actionCtx (r : RAggregate) (fields : List Ty) (n ok : Nat) (d : DAction) : Ctx :=
  { fields, lists := r.lists.map (·.1), keys := r.lists.map (·.2.key), ents := r.lists.map (·.2), n,
    tags := 1 + n + d.tests.length + d.reads.length, dims := r.dims.length, ok }

/-- The owned list at `path` from the aggregate's lists: its entity. -/
def entityAt : List (Nat × REntity) → List Nat → Option REntity
  | _, [] => none
  | lists, [l] => (lists[l]?).map (·.2)
  | lists, l :: rest => (lists[l]?).bind fun (_, e) => entityAt e.lists rest

/-- The owned lists of an aggregate at any depth, a list before the lists
of its entity, whose entity `has` rules (§7.45.3). -/
partial def entityPaths (has : Name → Bool) (lists : List (Nat × REntity)) (pre : List Nat) :
    List (List Nat × REntity) :=
  lists.zipIdx.flatMap fun ((_, e), l) =>
    let path := pre ++ [l]
    (if has e.name then [(path, e)] else []) ++ entityPaths has e.lists path

mutual
/-- The statements give let slot `k` a value. -/
def SStmt.assigns (k : Nat) : SStmt → Bool
  | .letS j _ => j == k
  | .ifS _ thn els => SStmt.assignsAll k thn || SStmt.assignsAll k els

def SStmt.assignsAll (k : Nat) : List SStmt → Bool
  | [] => false
  | s :: rest => SStmt.assigns k s || SStmt.assignsAll k rest
end

/-- The invariants of the entities of owned lists at any depth in the step
of a change action (§7.45.3): per list of the aggregate whose field the
body (`body`, after the lets that start every field) changes, and per
entity below it at any depth with `count` such invariants, every one of
them of every such entity before the step, and after it. -/
def entityGoals (r : RAggregate) (count : Name → Nat) (body : List SStmt) (ok : Nat) :
    List EntityRuleAt × List EntityRuleAt :=
  (entityPaths (fun nm => count nm != 0) r.lists []).foldl (fun (hs, gs) (path, e) =>
    let field := (r.lists.getD (path.headD 0) default).1
    if SStmt.assignsAll (ok + 1 + field) body then
      let rules := List.range (count e.name)
      (hs ++ rules.map fun k => { entity := e.name, rule := k, path, list := .field (.param 0) field },
       gs ++ rules.map fun k => { entity := e.name, rule := k, path, list := .letVal (ok + 1 + field) })
    else (hs, gs)) ([], [])

/-- The step of a change action (§7.44.3). Its parameters: the aggregate
before the step, the action's `n` parameters, its tests of states and the
fields of states it reads (§7.12.11); then per dimension the state it is
in before the step; then the unknown ones. Let slot `ok` and the ones
after it are the step's own: `ok`, then per field its value after the
step, then per dimension its state after the step. -/
def actionStep (r : RAggregate) (fields : List Ty) (n ok : Nat) (act : RAction) (d : DAction)
    (invariants : List LExpr) (rules : List DataRule) (count : Name → Nat := fun _ => 0) : PStep :=
  let c := actionCtx r fields n ok d
  let ranges := r.dims.zipIdx.map fun (dim, i) =>
    Expr.and (.order .ge false (c.tag i) (.int 0))
      (.order .lt false (c.tag i) (.int dim.states.length))
  let tests := d.tests.zipIdx.filterMap fun (t, k) =>
    (testExpr c.dims c.tag t).map fun e => Expr.equal (.param (1 + n + k)) e
  -- The action's rules hold, or it fails (§12.3).
  -- Each part on data is the rule's value (§7.7.1).
  let guards := act.guards.filterMap (testExpr c.dims c.tag · (d.rules[·]?))
  -- The invariants on states hold in every state the aggregate reaches
  -- (§7.8).
  let known := invariants.filterMap (testExpr c.dims c.tag)
  let before := (List.range fields.length).map fun k => Expr.field (.param 0) k
  let start : List SStmt :=
    [.letS ok (.bool true)] ++
    (List.range fields.length).map (fun k => .letS (c.fieldSlot k) (.field (.param 0) k)) ++
    (List.range r.dims.length).map (fun i => .letS (c.tagSlot i) (c.tag i))
  let (body, unknown) := stepDs c d.body []
  { extra := r.dims.map (fun _ => Ty.int) ++ c.types unknown,
    requires := ranges ++ tests ++ guards ++ known,
    holds := rulesAt c.dims rules before c.tag,
    body := start ++ body, ok,
    goals := rulesAt c.dims rules ((List.range fields.length).map fun k => .letVal (c.fieldSlot k))
      fun i => .letVal (c.tagSlot i),
    entityHolds := (entityGoals r count body ok).1,
    entityGoals := (entityGoals r count body ok).2 }

/-- The action is one whose step says what it does (`fits`). -/
def actionFits (r : RAggregate) (fields : List Ty) (n ok : Nat) (d : DAction) : Bool :=
  (allFit (actionCtx r fields n ok d) d.body 0).isSome

/-! ## The rules of drops filled in

`work` fills in the parts on data of a drop's rules (`RStmt.fillValues`,
§7.25.2); the steps do not read them. -/

theorem oneFits_fillValues (c : Ctx) (next : Nat) (o : LExpr → Bool) :
    ∀ s : EStmt, oneFits c next (s.fillValues o) = oneFits c next s
  | .byKey l k x => by simp [EStmt.fillValues, oneFits, oneFits_fillValues c next o x]
  | .drop _ _ _ _ _ | .move _ _ _ _ | .set _ _ | .setEach _ _ _ | .ite _ _ _ | .fail _ _
  | .add _ _ | .atMove _ _ _ _ _ _ | .forEach _ _ => rfl

theorem plainFits_fillValues (c : Ctx) (next : Nat) (o : LExpr → Bool) (s : RStmt) :
    plainFits c next (s.fillValues o) = plainFits c next s := by
  cases s <;> simp [RStmt.fillValues, plainFits, oneFits_fillValues]

theorem byLeaf_fillValues (c : Ctx) (ent : REntity) (one found : Expr) (depth : Nat)
    (o : LExpr → Bool) (s : EStmt) :
    byLeaf c ent one found depth (s.fillValues o) = byLeaf c ent one found depth s := by
  cases s <;> simp [EStmt.fillValues, byLeaf]

theorem byIdentity_fillValues (c : Ctx) (o : LExpr → Bool) :
    ∀ (s : EStmt) (ent : REntity) (list : Expr) (k depth : Nat),
      byIdentity c ent list k depth (s.fillValues o) = byIdentity c ent list k depth s
  | .byKey l k' x, ent, list, k, depth => by
    simp only [EStmt.fillValues, byIdentity, byIdentity_fillValues c o x]
  | .drop _ _ _ _ _, _, _, _, _ => by simp [EStmt.fillValues, byIdentity, byLeaf]
  | .move _ _ _ _, _, _, _, _ | .set _ _, _, _, _, _ | .setEach _ _ _, _, _, _, _
  | .ite _ _ _, _, _, _, _ | .fail _ _, _, _, _, _ | .add _ _, _, _, _, _
  | .atMove _ _ _ _ _ _, _, _, _, _ | .forEach _ _, _, _, _, _ => rfl

theorem stepR_fillValues (c : Ctx) (o : LExpr → Bool) (s : RStmt) (u : List (Option Nat)) :
    stepR c (s.fillValues o) u = stepR c s u := by
  cases s <;> simp [RStmt.fillValues, stepR, Ctx.atStep, byIdentity_fillValues]

end Entia.Verify
