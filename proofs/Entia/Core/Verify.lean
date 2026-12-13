import Entia.Core.ActionData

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

TRUSTED DEFINITIONS: `DataRule`, `RuleAt`, `SStmt`, `PStep`, `testExpr`,
`createStep`, `actionStep`, and for entities (§7.45.3) `memberTest`,
`ECtx`, `eStep`, `entityStep`, `entityPaths`. They are the meaning of
§7.44.3 and §7.45.3; review them like spec text.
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

/-- A step (§7.44.3). Its parameters are those the constructor or the
action's values have, then the ones of types `extra`. -/
structure PStep where
  extra : List Ty := []
  requires : List Expr := []
  holds : List RuleAt := []
  body : List SStmt := []
  ok : Nat := 0
  goals : List RuleAt := []
  deriving Repr, Inhabited

/-- `t` is one of the states `ss`. -/
def isAny (t : Expr) : List Nat → Expr
  | [] => .bool false
  | s :: rest => rest.foldl (fun acc (s' : Nat) => .or acc (.equal t (.int s'))) (.equal t (.int s))

/-- A test of the aggregate's own states as an expression, `tag d` being
the state dimension `d` (one of the `dims` dimensions) is in; none for a
test that reads an owned list or a loop's entity. -/
def testExpr (dims : Nat) (tag : Nat → Expr) : LExpr → Option Expr
  | .is d ss => if d < dims then some (isAny (tag d) ss) else none
  | .not e => (testExpr dims tag e).map .not
  | .and a b =>
    match testExpr dims tag a, testExpr dims tag b with
    | some x, some y => some (.and x y)
    | _, _ => none
  | .or a b =>
    match testExpr dims tag a, testExpr dims tag b with
    | some x, some y => some (.or x y)
    | _, _ => none
  | .lit b => some (.bool b)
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

/-- The step of a constructor with `params` parameters (§7.44.3): its rules
on data hold, its values `d.lets` are worked out in the let slots, then
`ok`; every field is a parameter or a value and every dimension starts in
the state named. With `draft` the identity, field `key` of type `keyTy`, is
left out (§7.34.2): it is one more parameter. -/
def createStep (dims : Nat) (rules : List DataRule) (params : Nat) (c : RCreate)
    (d : DCreate) (draft : Option (Nat × Ty)) : PStep :=
  let fields := c.fields.map (createField params)
  let (fields, extra) := match draft with
    | some (key, keyTy) => (fields.insertIdx key (.param params), [keyTy])
    | none => (fields, [])
  let ok := d.lets.length
  { extra, requires := d.rules.map (·.2),
    body := d.lets.zipIdx.map (fun (e, k) => .letS k e) ++ [.letS ok (.bool true)], ok,
    goals := rulesAt dims rules fields fun d => .int ((c.start.getD d (0, [])).1) }

/-- A test of states inside the members that change the entity of a step:
`is` reads the aggregate's states, `line` the states of the `for each`'s
entity when that is the step's (`line`), and nothing else is read. -/
def memberTest (tag : Nat → Expr) (line : Option (Nat → Expr)) : LExpr → Option Expr
  | .is d ss => some (isAny (tag d) ss)
  | .lit b => some (.bool b)
  | .line d ss => line.map fun l => isAny (l d) ss
  | .not e => (memberTest tag line e).map .not
  | .and a b =>
    match memberTest tag line a, memberTest tag line b with
    | some x, some y => some (.and x y)
    | _, _ => none
  | .or a b =>
    match memberTest tag line a, memberTest tag line b with
    | some x, some y => some (.or x y)
    | _, _ => none
  | _ => none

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

/-- A condition on states, or a parameter when it reads an owned list. -/
def Ctx.cond (c : Ctx) (cond : LExpr) (unknown : List (Option Nat)) : Expr × List (Option Nat) :=
  match testExpr c.dims c.tag cond with
  | some e => (e, unknown)
  | none => (c.unknown unknown, unknown ++ [none])

/-- The types of the unknown parameters. -/
def Ctx.types (c : Ctx) (unknown : List (Option Nat)) : List Ty :=
  unknown.map fun
    | some f => c.fields.getD f .bool
    | none => .bool

/-- The field of an owned list before the step. -/
def Ctx.before (c : Ctx) (l : Nat) : Expr := .field (.param 0) (c.lists.getD l 0)

/-- The position from 1 of the entity of owned list `l` whose identity is
argument `k`, in the list before the step (`findKey`); 0 when none is. -/
def Ctx.find (c : Ctx) (l k : Nat) : Expr :=
  .listFind (c.before l) (c.keys.getD l 0) (.param (1 + k))

/-- A position was found. -/
def found (e : Expr) : Expr := .order .ge false e (.int 1)

/-- A value given to a field of an entity inside `listUpdate` or
`listMap`, where the parameters are one place further on. -/
def Ctx.inner (c : Ctx) : Val → Option Expr
  | .param p => some (if p < c.n then .param (2 + p) else .letVal (p - c.n))
  | .some p => some (.some (.param (2 + p)))
  | _ => none

mutual
/-- What a member of `for each` makes of the entity `item`, with the
entity before the step as parameter 0 (§7.45.9): a set field, a move into
a state without fields where the entity is in a source, and `if`. -/
def oneItem (c : Ctx) : EStmt → Expr → Option Expr
  | .set f v, item => (c.inner v).map fun e => .entityWith item [(f, e)]
  | .move d ss t fill, item =>
    if fill.isEmpty then
      some (.choose (isAny (.entityState (.param 0) d) ss) (.entityMove item d t) item)
    else none
  | .ite cond thn els, item =>
    match memberTest (fun d => .param (1 + c.tags + d))
        (some fun d => .entityState (.param 0) d) cond,
      eachItem c thn item, eachItem c els item with
    | some e, some a, some b => some (.choose e a b)
    | _, _, _ => none
  | _, _ => none

def eachItem (c : Ctx) : List EStmt → Expr → Option Expr
  | [], item => some item
  | s :: rest, item =>
    match oneItem c s item with
    | some item => eachItem c rest item
    | none => none
end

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
  | .atMove l k d ss t fill, u =>
    if fill.isEmpty then
      ([.ifS (found (c.find l k))
        [.letS c.ok (.and (.letVal c.ok)
          (isAny (.entityState (.itemAt (c.before l) (c.find l k)) d) ss)),
         .letS (c.fieldSlot (c.lists.getD l 0)) (.listUpdate
          (.letVal (c.fieldSlot (c.lists.getD l 0))) (c.find l k) (.entityMove (.param 0) d t))]
        [.letS c.ok (.bool false)]], u)
    else c.unknownField (c.lists.getD l 0) u
  | .atSet l k f v, u =>
    match c.inner v with
    | some e =>
      ([.ifS (found (c.find l k))
        [.letS (c.fieldSlot (c.lists.getD l 0)) (.listUpdate
          (.letVal (c.fieldSlot (c.lists.getD l 0))) (c.find l k) (.entityWith (.param 0) [(f, e)]))]
        [.letS c.ok (.bool false)]], u)
    | none => c.unknownField (c.lists.getD l 0) u
  | .forEach l body, u =>
    match eachItem c body (.param 0) with
    | some item => ([.letS (c.fieldSlot (c.lists.getD l 0)) (.listMap (c.before l) item)], u)
    | none => c.unknownField (c.lists.getD l 0) u
  | .atE l _ _, u => c.unknownField (c.lists.getD l 0) u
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
  | .ifData k thn els, u =>
    let (t, u) := stepDs c thn u
    let (f, u) := stepDs c els u
    ([.ifS (.letVal k) t f], u)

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
  | .not e => memberDims dims e
  | .and a b => memberDims dims a && memberDims dims b
  | .or a b => memberDims dims a && memberDims dims b
  | _ => true

mutual
/-- The values the members of a `for each` give fit (`valFits`), and its
conditions test dimensions there are (`memberDims`). -/
def eachFits (c : Ctx) (next : Nat) : List EStmt → Bool
  | [] => true
  | s :: rest => oneFits c next s && eachFits c next rest

def oneFits (c : Ctx) (next : Nat) : EStmt → Bool
  | .set _ v => valFits c next v
  | .ite cond thn els => memberDims c.dims cond && eachFits c next thn && eachFits c next els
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
  | .atE l _ _ => c.lists.getD l 0 < c.fields.length
  | .ite _ _ _ => false
  | .fail _ _ => false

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
  | .ifData k thn els, next =>
    if k < next then
      match allFit c thn next with
      | some next => allFit c els next
      | none => none
    else none

def allFit (c : Ctx) : List DStmt → Nat → Option Nat
  | [], next => some next
  | s :: rest, next =>
    match fits c s next with
    | some next => allFit c rest next
    | none => none
end

def actionCtx (r : RAggregate) (fields : List Ty) (n ok : Nat) (d : DAction) : Ctx :=
  { fields, lists := r.lists.map (·.1), keys := r.lists.map (·.2.key), n,
    tags := 1 + n + d.tests.length + d.reads.length, dims := r.dims.length, ok }

/-- The step of a change action (§7.44.3). Its parameters: the aggregate
before the step, the action's `n` parameters, its tests of states and the
fields of states it reads (§7.12.11); then per dimension the state it is
in before the step; then the unknown ones. Let slot `ok` and the ones
after it are the step's own: `ok`, then per field its value after the
step, then per dimension its state after the step. -/
def actionStep (r : RAggregate) (fields : List Ty) (n ok : Nat) (act : RAction) (d : DAction)
    (invariants : List LExpr) (rules : List DataRule) : PStep :=
  let c := actionCtx r fields n ok d
  let ranges := r.dims.zipIdx.map fun (dim, i) =>
    Expr.and (.order .ge false (c.tag i) (.int 0))
      (.order .lt false (c.tag i) (.int dim.states.length))
  let tests := d.tests.zipIdx.filterMap fun (t, k) =>
    (testExpr c.dims c.tag t).map fun e => Expr.equal (.param (1 + n + k)) e
  -- The action's rules hold, or it fails (§12.3).
  let guards := (act.guards.zip d.rules).filterMap fun (g, rule) =>
    match rule with
    | some e => some e
    | none => testExpr c.dims c.tag g
  let later := (act.guards.drop d.rules.length).filterMap (testExpr c.dims c.tag)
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
    requires := ranges ++ tests ++ guards ++ later ++ known,
    holds := rulesAt c.dims rules before c.tag,
    body := start ++ body, ok,
    goals := rulesAt c.dims rules ((List.range fields.length).map fun k => .letVal (c.fieldSlot k))
      fun i => .letVal (c.tagSlot i) }

/-- The action is one whose step says what it does (`fits`). -/
def actionFits (r : RAggregate) (fields : List Ty) (n ok : Nat) (d : DAction) : Bool :=
  (allFit (actionCtx r fields n ok d) d.body 0).isSome

/-! ## Entities (§7.45)

The invariants of an entity that read data are `DataRule`s over the
entity's fields and its own states. A constructor of an entity is a
`createStep` like an aggregate's, its rules being its `requires`. A change
action has one step per owned list (at any depth) whose entity has such
invariants, when it changes an entity there: the step is about one entity
of that list, the one a member by identity names or any one a `for each`
walks. -/

/-- What making a step for the entities of one owned list reads: the let
slot of `ok`, the first parameter that is a state of the aggregate, the
types of the entity's fields, the field of each of its owned lists, the
first parameter that is a state of the entity, the first unknown one, the
path from the aggregate to the list, and the parameter count of the
action. -/
structure ECtx where
  ok : Nat
  aTags : Nat
  fields : List Ty
  lists : List Nat
  eTags : Nat
  unknown0 : Nat
  path : List Nat
  n : Nat

def ECtx.fieldSlot (c : ECtx) (f : Nat) : Nat := c.ok + 1 + f

def ECtx.tagSlot (c : ECtx) (d : Nat) : Nat := c.ok + 1 + c.fields.length + d

/-- The state of dimension `d` of the entity before the step. -/
def ECtx.eTag (c : ECtx) (d : Nat) : Expr := .param (c.eTags + d)

/-- A condition: an expression, or a parameter about which nothing is
known (one more unknown of type `Bool`). -/
def ECtx.cond (c : ECtx) (test : LExpr) (line : Bool) (u : List Ty) : Expr × List Ty :=
  let read := memberTest (fun d => .param (c.aTags + d))
    (if line then some c.eTag else none) test
  match read with
  | some e => (e, u)
  | none => (.param (c.unknown0 + u.length), u ++ [.bool])

/-- A field of the entity left unknown: a change of one of its owned lists
(§7.45.5). -/
def ECtx.unknownField (c : ECtx) (f : Nat) (u : List Ty) : List SStmt × List Ty :=
  ([.letS (c.fieldSlot f) (.param (c.unknown0 + u.length))], u ++ [c.fields.getD f .bool])

/-- The value of `field := v` on the entity. -/
def ECtx.value (c : ECtx) (f : Nat) : Val → List Ty → List SStmt × List Ty
  | .param p, u => ([.letS (c.fieldSlot f) (if p < c.n then .param (1 + p) else .letVal (p - c.n))], u)
  | .some p, u => ([.letS (c.fieldSlot f) (.some (.param (1 + p)))], u)
  | _, u => c.unknownField f u

/-- A move of the entity's dimension `d`: by identity the entity is in a
source or the action fails; in `for each` it is a filter. -/
def ECtx.move (c : ECtx) (each : Bool) (d : Nat) (ss : List Nat) (t : Nat) : List SStmt :=
  let src := isAny (c.eTag d) ss
  if each then [.ifS src [.letS (c.tagSlot d) (.int t)] []]
  else [.letS c.ok (.and (.letVal c.ok) src), .letS (c.tagSlot d) (.int t)]

/-- A change of an owned list of the step's entity leaves that field
unknown; below the entity, nothing changes it. -/
def ECtx.own (c : ECtx) (l dep : Nat) (u : List Ty) : List SStmt × List Ty × Bool :=
  if dep == c.path.length then
    let (s, u) := c.unknownField (c.lists.getD l 0) u
    (s, u, true)
  else ([], u, false)

/-- What the steps say of the members of a `for each` or a change by
identity, `dep` lists down the path (the entity there being the step's
when `dep` is the path's length; `each`: reached by `for each`). Gives
the statements, the unknowns so far and whether the entity changes. -/
def eStep (c : ECtx) : EStmt → Nat → Bool → List Ty → List SStmt × List Ty × Bool
  | .move d ss t _, dep, each, u =>
    if dep == c.path.length then (c.move each d ss t, u, true) else ([], u, false)
  | .set f v, dep, _, u =>
    if dep == c.path.length then let (s, u) := c.value f v u; (s, u, true) else ([], u, false)
  | .ite cond thn els, dep, each, u =>
    let (e, u) := c.cond cond (dep == c.path.length && each) u
    let (t, u, ch1) := eSteps c thn dep each u
    let (f, u, ch2) := eSteps c els dep each u
    ([.ifS e t f], u, ch1 || ch2)
  | .fail _ _, _, _, u => ([], u, false)
  | .add l _, dep, _, u => c.own l dep u
  | .drop l _ _ _ _, dep, _, u => c.own l dep u
  | .atMove l _ d ss t _, dep, _, u =>
    if dep == c.path.length then c.own l dep u
    else if c.path[dep]? == some l ∧ dep + 1 == c.path.length then (c.move false d ss t, u, true)
    else ([], u, false)
  | .byKey l _ e, dep, _, u =>
    if dep == c.path.length then c.own l dep u
    else if c.path[dep]? == some l then eStep c e (dep + 1) false u
    else ([], u, false)
  | .forEach l body, dep, _, u =>
    if dep == c.path.length then c.own l dep u
    else if c.path[dep]? == some l then eSteps c body (dep + 1) true u
    else ([], u, false)
where
  eSteps (c : ECtx) : List EStmt → Nat → Bool → List Ty → List SStmt × List Ty × Bool
    | [], _, _, u => ([], u, false)
    | s :: rest, dep, each, u =>
      let (here, u, ch1) := eStep c s dep each u
      let (more, u, ch2) := eSteps c rest dep each u
      (here ++ more, u, ch1 || ch2)

/-- A member of the aggregate's own body. -/
def rStep (c : ECtx) : RStmt → List Ty → List SStmt × List Ty × Bool
  | .atMove l _ d ss t _, u =>
    if c.path[0]? == some l ∧ c.path.length == 1 then (c.move false d ss t, u, true) else ([], u, false)
  | .atSet l _ f v, u =>
    if c.path[0]? == some l ∧ c.path.length == 1 then
      let (s, u) := c.value f v u
      (s, u, true)
    else ([], u, false)
  | .atE l _ e, u => if c.path[0]? == some l then eStep c e 1 false u else ([], u, false)
  | .forEach l body, u =>
    if c.path[0]? == some l then eStep.eSteps c body 1 true u else ([], u, false)
  | .ite cond thn els, u =>
    let (e, u) := c.cond cond false u
    let (t, u, ch1) := rSteps c thn u
    let (f, u, ch2) := rSteps c els u
    ([.ifS e t f], u, ch1 || ch2)
  | _, u => ([], u, false)
where
  rSteps (c : ECtx) : List RStmt → List Ty → List SStmt × List Ty × Bool
    | [], u => ([], u, false)
    | s :: rest, u =>
      let (here, u, ch1) := rStep c s u
      let (more, u, ch2) := rSteps c rest u
      (here ++ more, u, ch1 || ch2)

mutual
def dStep (c : ECtx) : DStmt → List Ty → List SStmt × List Ty × Bool
  | .plain s, u => rStep c s u
  | .letS k e, u => ([.letS k e], u, false)
  | .ite cond thn els, u =>
    let (e, u) := c.cond cond false u
    let (t, u, ch1) := dSteps c thn u
    let (f, u, ch2) := dSteps c els u
    ([.ifS e t f], u, ch1 || ch2)
  | .ifData k thn els, u =>
    let (t, u, ch1) := dSteps c thn u
    let (f, u, ch2) := dSteps c els u
    ([.ifS (.letVal k) t f], u, ch1 || ch2)

def dSteps (c : ECtx) : List DStmt → List Ty → List SStmt × List Ty × Bool
  | [], u => ([], u, false)
  | s :: rest, u =>
    let (here, u, ch1) := dStep c s u
    let (more, u, ch2) := dSteps c rest u
    (here ++ more, u, ch1 || ch2)
end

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

/-- The step of a change action for the entities of the owned list at
`path`, of entity `e` with fields of types `eFields` (§7.45.3); `none`
when the action changes no entity there. The parameters after the
action's own (as for `actionStep`): per aggregate dimension its state,
the entity's fields, per entity dimension its state, then the unknown
ones. -/
def entityStep (r : RAggregate) (n ok : Nat) (act : RAction) (d : DAction)
    (invariants : List LExpr) (path : List Nat) (e : REntity) (eFields : List Ty)
    (rules : List DataRule) : Option PStep :=
  let aTags := 1 + n + d.tests.length + d.reads.length
  let fields0 := aTags + r.dims.length
  let eTags := fields0 + eFields.length
  let c : ECtx := { ok, aTags, fields := eFields, lists := e.lists.map (·.1), eTags,
                    unknown0 := eTags + e.dims.length, path, n }
  let aTag := fun i => Expr.param (aTags + i)
  let ranges (tag : Nat → Expr) (dims : List Dimension) : List Expr := dims.zipIdx.map fun (dim, i) =>
    Expr.and (.order .ge false (tag i) (.int 0)) (.order .lt false (tag i) (.int dim.states.length))
  let tests := d.tests.zipIdx.filterMap fun (t, k) =>
    (testExpr r.dims.length aTag t).map fun x => Expr.equal (.param (1 + n + k)) x
  let guards := (act.guards.zip d.rules).filterMap fun (g, rule) =>
    match rule with
    | some x => some x
    | none => testExpr r.dims.length aTag g
  let later := (act.guards.drop d.rules.length).filterMap (testExpr r.dims.length aTag)
  let known := invariants.filterMap (testExpr r.dims.length aTag)
  let before := (List.range eFields.length).map fun k => Expr.param (fields0 + k)
  let start : List SStmt :=
    [.letS ok (.bool true)] ++
    (List.range eFields.length).map (fun k => .letS (c.fieldSlot k) (.param (fields0 + k))) ++
    (List.range e.dims.length).map (fun i => .letS (c.tagSlot i) (c.eTag i))
  let (body, unknown, changed) := dSteps c d.body []
  if !changed then none else
  some { extra := r.dims.map (fun _ => Ty.int) ++ eFields ++ e.dims.map (fun _ => Ty.int) ++ unknown,
         requires := ranges aTag r.dims ++ ranges c.eTag e.dims ++ tests ++ guards ++ later ++ known,
         holds := rulesAt e.dims.length rules before c.eTag,
         body := start ++ body, ok,
         goals := rulesAt e.dims.length rules
           ((List.range eFields.length).map fun k => .letVal (c.fieldSlot k))
           fun i => .letVal (c.tagSlot i) }

end Entia.Verify
