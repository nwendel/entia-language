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
  | .sub _ _ _ _ => none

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

/-- A value given to a field of an entity inside `listUpdate` or
`listMap`, where the parameters are one place further on. -/
def Ctx.inner (c : Ctx) : Val → Option Expr
  | .param p => some (if p < c.n then .param (2 + p) else .letVal (p - c.n))
  | .some p => some (.some (.param (2 + p)))
  | _ => none

mutual
/-- What a member of `for each` over owned list `l0` makes of the entity
`item`, with the entity before the step as parameter 0 (§7.45.9): a set
field, a move into a state without fields where the entity is in a source,
and `if`. A field given a value worked out for the entity (§7.12.13) is
that value's expression among `vals`. -/
def oneItem (c : Ctx) (l0 : Nat) (vals : List (Nat × Expr)) : EStmt → Expr → Option Expr
  | .set f v, item => (c.inner v).map fun e => .entityWith item [(f, e)]
  | .setEach f l p, item =>
    if l == l0 && c.n ≤ p then (vals.lookup (p - c.n)).map fun e => .entityWith item [(f, e)]
    else none
  | .move d ss t fill, item =>
    if fill.isEmpty then
      some (.choose (isAny (.entityState (.param 0) d) ss) (.entityMove item d t) item)
    else none
  | .ite cond thn els, item =>
    match memberTest (fun d => .param (1 + c.tags + d))
        (some fun d => .entityState (.param 0) d)
        (fun l p => if l == l0 && c.n ≤ p then vals.lookup (p - c.n) else none) cond,
      eachItem c l0 vals thn item, eachItem c l0 vals els item with
    | some e, some a, some b => some (.choose e a b)
    | _, _, _ => none
  | _, _ => none

def eachItem (c : Ctx) (l0 : Nat) (vals : List (Nat × Expr)) : List EStmt → Expr → Option Expr
  | [], item => some item
  | s :: rest, item =>
    match oneItem c l0 vals s item with
    | some item => eachItem c l0 vals rest item
    | none => none
end

/-- A `for each` over owned list `l`: the list after it is the entity
`eachItem` makes of each entity before the step, or unknown where the
steps do not follow the body. -/
def Ctx.forEachStep (c : Ctx) (l : Nat) (vals : List (Nat × Expr)) (body : List EStmt)
    (u : List (Option Nat)) : List SStmt × List (Option Nat) :=
  match eachItem c l vals body (.param 0) with
  | some item => ([.letS (c.fieldSlot (c.lists.getD l 0)) (.listMap (c.before l) item)], u)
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
  | .forEach l body, u => c.forEachStep l [] body u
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
  /-- The field of each owned list of the aggregate. -/
  aLists : List Nat := []
  /-- The first parameter that is a field of the entity before the step. -/
  fields0 : Nat := 0
  /-- The parameter that is the entity before the step as a whole. -/
  whole : Nat := 0
  /-- The values of the loop the members are in, by let slot, and the
  loop's list (§7.12.13). -/
  vals : List (Nat × Expr) := []
  vList : Nat := 0
  /-- The aggregate's owned lists with their entities (for the loops
  nested in a loop over one of them, at any depth). -/
  aRoot : List (Nat × REntity) := []

def ECtx.fieldSlot (c : ECtx) (f : Nat) : Nat := c.ok + 1 + f

def ECtx.tagSlot (c : ECtx) (d : Nat) : Nat := c.ok + 1 + c.fields.length + d

/-- The state of dimension `d` of the entity before the step. -/
def ECtx.eTag (c : ECtx) (d : Nat) : Expr := .param (c.eTags + d)

/-- The value `e` of a loop (parameter 0 the entity, the step's parameters
after it) read on the entity before the step: the entity `whole` with every
field the field's parameter (§7.12.13). -/
def ECtx.eachValue (c : ECtx) (e : Expr) : Expr :=
  .itemAt (.listMap (.list [.entityWith (.param c.whole)
    ((List.range c.fields.length).map fun j => (j, .param (c.fields0 + j)))]) e) (.int 0)

/-- `e` wrapped in `d` maps over a one-item list whose item is never read:
inside, parameters 1 to `d` are stand-ins (§7.12.13). -/
def standIns : Nat → Expr → Expr
  | 0, e => e
  | d + 1, e => .itemAt (.listMap (.list [.int 0]) (standIns d e)) (.int 0)

/-- The value `item` of a loop nested `d` deep (parameter 0 the entity,
parameters 1 to `d` the entities of the loops around it, the step's
parameters after them) read on the entity before the step, where `item`
reads none of the loops' entities around it: parameters 1 to `d` are
stand-ins that are never read (§7.12.13). -/
def ECtx.eachNested (c : ECtx) (d : Nat) (item : Expr) : Expr :=
  standIns d ({ c with whole := d + c.whole, fields0 := d + c.fields0 }.eachValue item)

/-- `.listMap (.field (.param 0) f) inner` taken apart. -/
def asNestMap : Expr → Option (Nat × Expr)
  | .listMap (.field (.param 0) f) inner => some (f, inner)
  | _ => none

/-- The value of a loop at path `q` below an entity of type `ent`, as the
outermost loop works it out per entity (§7.12.13): for the empty path the
value `item` itself; for `i :: q`, a map over the entity's list `i` of the
value at `q` below it. Gives `item`, or none when `v` is not of that
form. -/
def nestedItem (ent : REntity) : List Nat → Expr → Option Expr
  | [], v => some v
  | i :: q, v =>
    match asNestMap v with
    | some (f, inner) => if f = (ent.list i).1 then nestedItem (ent.list i).2 q inner else none
    | none => none

/-- Whether `e` reads none of the parameters 1 to `d`. -/
def skipsUpTo (d : Nat) (e : Expr) : Bool := (List.range d).all fun j => e.skips (j + 1)

/-- What the step reads for value `p` of loop `l` at any depth, when the
step's entity is one of that loop's (path `o :: q` inside the loop over
owned list `o`, `q` empty for that loop itself; one rule at every depth):
the value worked out for it, when it reads only the entity and the step's
parameters, none of the entities of the loops around it; otherwise
nothing. -/
def ECtx.loopExpr (c : ECtx) (l p : Nat) : Option Expr :=
  match c.path with
  | o :: q =>
    if o = c.vList ∧ (loopPaths c.aRoot)[l]? = some (o :: q) ∧ c.n ≤ p then
      match c.vals.lookup (p - c.n) with
      | some v =>
        match nestedItem (c.aRoot.getD o default).2 q v with
        | some item => if skipsUpTo q.length item then some (c.eachNested q.length item) else none
        | none => none
      | none => none
    else none
  | [] => none

/-- What the step reads for a condition on data `.data l p` of its own
entity (`line`): the loop's value for it (`loopExpr`). -/
def ECtx.dataRead (c : ECtx) (line : Bool) (l p : Nat) : Option Expr :=
  if line then c.loopExpr l p else none

/-- A condition: an expression, each test over an owned list one more
unknown `Bool`, or a parameter about which nothing is known (one more
unknown of type `Bool`). A condition on data of the
step's entity, in a loop over a list of the aggregate, is the loop's value
read on the entity before the step (§7.56, as `eachSet`). -/
def ECtx.cond (c : ECtx) (test : LExpr) (line : Bool) (u : List Ty) : Expr × List Ty :=
  let qs := test.quants
  let read := memberTest (fun d => .param (c.aTags + d))
    (if line then some c.eTag else none) (c.dataRead line) test
    (quantParam qs (c.unknown0 + u.length))
  match read with
  | some e => (e, u ++ qs.map fun _ => .bool)
  | none => (.param (c.unknown0 + u.length), u ++ [.bool])

/-- A field of the entity left unknown: a change of one of its owned lists
(§7.45.5). -/
def ECtx.unknownField (c : ECtx) (f : Nat) (u : List Ty) : List SStmt × List Ty :=
  ([.letS (c.fieldSlot f) (.param (c.unknown0 + u.length))], u ++ [c.fields.getD f .bool])

/-- A field given the value a loop worked out (`setEach`): the value's
expression on the entity before the step, or unknown. -/
def ECtx.eachSet (c : ECtx) (f l p : Nat) (u : List Ty) : List SStmt × List Ty :=
  match c.loopExpr l p with
  | some e => ([.letS (c.fieldSlot f) e], u)
  | none => c.unknownField f u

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
  | .setEach f l p, dep, _, u =>
    if dep == c.path.length then let (s, u) := c.eachSet f l p u; (s, u, true) else ([], u, false)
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
  -- §7.12.13: the values of the loop, as in `stepD`.
  | .forEachD l vals body, u =>
    let (s, u, ch) := rStep { c with vals, vList := l } (.forEach l body) u
    (vals.map (fun (k, e) => SStmt.letS k (.listMap (.field (.param 0) (c.aLists.getD l 0)) e)) ++ s,
      u, ch)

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
                    unknown0 := eTags + e.dims.length + 1, path, n, aLists := r.lists.map (·.1),
                    aRoot := r.lists,
                    fields0, whole := eTags + e.dims.length }
  let aTag := fun i => Expr.param (aTags + i)
  let ranges (tag : Nat → Expr) (dims : List Dimension) : List Expr := dims.zipIdx.map fun (dim, i) =>
    Expr.and (.order .ge false (tag i) (.int 0)) (.order .lt false (tag i) (.int dim.states.length))
  let tests := d.tests.zipIdx.filterMap fun (t, k) =>
    (testExpr r.dims.length aTag t).map fun x => Expr.equal (.param (1 + n + k)) x
  let guards := act.guards.filterMap (testExpr r.dims.length aTag · (d.rules[·]?))
  let known := invariants.filterMap (testExpr r.dims.length aTag)
  let before := (List.range eFields.length).map fun k => Expr.param (fields0 + k)
  let start : List SStmt :=
    [.letS ok (.bool true)] ++
    (List.range eFields.length).map (fun k => .letS (c.fieldSlot k) (.param (fields0 + k))) ++
    (List.range e.dims.length).map (fun i => .letS (c.tagSlot i) (c.eTag i))
  let (body, unknown, changed) := dSteps c d.body []
  if !changed then none else
  -- The entity before the step as a whole has the states of the
  -- parameters above (§7.12.13).
  let same := (List.range e.dims.length).map fun i =>
    Expr.equal (.entityState (.param c.whole) i) (c.eTag i)
  some { extra := r.dims.map (fun _ => Ty.int) ++ eFields ++ e.dims.map (fun _ => Ty.int) ++
           [.entityRef e.name] ++ unknown,
         requires := ranges aTag r.dims ++ ranges c.eTag e.dims ++ same ++ tests ++ guards ++
           known,
         holds := rulesAt e.dims.length rules before c.eTag,
         body := start ++ body, ok,
         goals := rulesAt e.dims.length rules
           ((List.range eFields.length).map fun k => .letVal (c.fieldSlot k))
           fun i => .letVal (c.tagSlot i) }

/-! ## Which actions the proofs of entity steps cover (V2d)

The proof that a valid entity step means the invariant holds after the
action (`Entia/Core/VerifyEntity.lean`) follows one entity of the list at
`path` through the run. It needs what the checker already demands of an
action (SPEC §7.14.3, `E0222`, `E0234`), read here on every branch at
once: each owned list on the way to the entity is changed by one member
as a whole (`for each`, `append`, `remove`) or by members that name one
entity by one identity; no field holding such a list is set; an entity
added is an argument; a member by identity is never a plain move
(`atMove` is); the owned lists of each entity on the way are in fields of
their own; and a condition tests dimensions there are. -/

/-- How a member uses an owned list on the way to the step's entity. -/
inductive LUse where
  | key (k : Nat)
  | each
  | whole
  deriving DecidableEq, Repr

/-- The field of each owned list of `path`, in what owns it. -/
def pathFields : List (Nat × REntity) → List Nat → List Nat
  | _, [] => []
  | lists, l :: rest =>
    match lists[l]? with
    | some (f, e) => f :: pathFields e.lists rest
    | none => []

/-- How many owned lists the aggregate and each entity on the way have. -/
def pathCounts : List (Nat × REntity) → List Nat → List Nat
  | lists, [] => [lists.length]
  | lists, l :: rest =>
    lists.length ::
    match lists[l]? with
    | some (_, e) => pathCounts e.lists rest
    | none => []

/-- The owned lists of the aggregate and of every entity on the way are in
fields of their own. -/
def listsApart : List (Nat × REntity) → List Nat → Bool
  | lists, [] => decide (lists.map (·.1)).Nodup
  | lists, l :: rest =>
    decide (lists.map (·.1)).Nodup &&
    match lists[l]? with
    | some (_, e) => listsApart e.lists rest
    | none => false


/-- `dep` lists down `path`, on it. -/
def onPath (path : List Nat) (dep l : Nat) : Bool := dep < path.length && path[dep]? == some l

/-- What reading the uses needs: the path, the field of each of its lists,
the action's parameter count, and the dimensions of the aggregate and of
the step's entity. -/
structure UCtx where
  path : List Nat
  pf : List Nat
  n : Nat
  aDims : Nat
  eDims : Nat
  /-- How many fields the step's entity has. -/
  eF : Nat
  counts : List Nat

/-- A list a member at depth `dep` names is one its entity has, where that
entity is on the way. -/
def UCtx.inRange (c : UCtx) (dep l : Nat) : Bool := !(dep ≤ c.path.length) || l < c.counts.getD dep 0

mutual
/-- The uses of the lists of `path` by a member at depth `dep` (`each`:
the entity there was reached by `for each`); none when the proofs do not
cover the member. -/
def eUses (c : UCtx) : EStmt → Nat → Bool → Option (List (Nat × LUse))
  | .move d _ _ _, dep, each =>
    if dep == c.path.length && (!each || !(d < c.eDims)) then none else some []
  | .set f _, dep, _ =>
    if dep < c.path.length && c.pf[dep]? == some f then none
    else if dep == c.path.length && !(f < c.eF) then none else some []
  | .setEach f _l _, dep, _ =>
    if dep < c.path.length && c.pf[dep]? == some f then none
    else if dep == c.path.length && !(f < c.eF) then none else some []
  | .ite cond thn els, dep, each =>
    if !condOk c.aDims c.eDims (dep == c.path.length && each) cond then none else
    match eUsesAll c thn dep each, eUsesAll c els dep each with
    | some a, some b => some (a ++ b)
    | _, _ => none
  | .fail _ _, _, _ => some []
  | .add l p, dep, _ =>
    if !c.inRange dep l then none else
    if onPath c.path dep l then (if p < c.n then some [(dep, .whole)] else none) else some []
  | .drop l _ _ _ _, dep, _ =>
    if !c.inRange dep l then none else
    if onPath c.path dep l then some [(dep, .whole)] else some []
  | .atMove l k d _ _ _, dep, _ =>
    if !c.inRange dep l then none else
    if onPath c.path dep l then
      (if dep + 1 == c.path.length && !(d < c.eDims) then none else some [(dep, .key k)])
    else some []
  | .byKey l k x, dep, _ =>
    if !c.inRange dep l then none else
    if onPath c.path dep l then (eUses c x (dep + 1) false).map ((dep, .key k) :: ·)
    else some []
  | .forEach l body, dep, _ =>
    if !c.inRange dep l then none else
    if onPath c.path dep l then (eUsesAll c body (dep + 1) true).map ((dep, .each) :: ·)
    else some []

def eUsesAll (c : UCtx) : List EStmt → Nat → Bool → Option (List (Nat × LUse))
  | [], _, _ => some []
  | s :: rest, dep, each =>
    match eUses c s dep each, eUsesAll c rest dep each with
    | some a, some b => some (a ++ b)
    | _, _ => none
end

mutual
def rUses (c : UCtx) : RStmt → Option (List (Nat × LUse))
  | .set f _ => if c.pf[0]? == some f then none else some []
  | .append f _ => if c.pf[0]? == some f then none else some []
  | .remove f _ => if c.pf[0]? == some f then none else some []
  | .add l p => if onPath c.path 0 l then (if p < c.n then some [(0, .whole)] else none) else some []
  | .drop l _ _ _ _ => if onPath c.path 0 l then some [(0, .whole)] else some []
  | .atMove l k d _ _ _ =>
    if onPath c.path 0 l then
      (if c.path.length == 1 && !(d < c.eDims) then none else some [(0, .key k)])
    else some []
  | .atSet l k f _ =>
    if onPath c.path 0 l then
      (if c.pf[1]? == some f || (c.path.length == 1 && !(f < c.eF)) then none
       else some [(0, .key k)])
    else some []
  | .atE l k e =>
    if onPath c.path 0 l then (eUses c e 1 false).map ((0, .key k) :: ·) else some []
  | .forEach l body =>
    if onPath c.path 0 l then (eUsesAll c body 1 true).map ((0, .each) :: ·) else some []
  | .ite cond thn els =>
    if !condOk c.aDims c.eDims false cond then none else
    match rUsesAll c thn, rUsesAll c els with
    | some a, some b => some (a ++ b)
    | _, _ => none
  | .move _ _ _ _ => some []
  | .fail _ _ => some []

def rUsesAll (c : UCtx) : List RStmt → Option (List (Nat × LUse))
  | [] => some []
  | s :: rest =>
    match rUses c s, rUsesAll c rest with
    | some a, some b => some (a ++ b)
    | _, _ => none
end

mutual
def dUses (c : UCtx) : DStmt → Option (List (Nat × LUse))
  | .plain s => rUses c s
  | .letS _ _ => some []
  | .ite cond thn els =>
    if !condOk c.aDims c.eDims false cond then none else
    match dUsesAll c thn, dUsesAll c els with
    | some a, some b => some (a ++ b)
    | _, _ => none
  | .forEachD l _ body => rUses c (.forEach l body)

def dUsesAll (c : UCtx) : List DStmt → Option (List (Nat × LUse))
  | [] => some []
  | s :: rest =>
    match dUses c s, dUsesAll c rest with
    | some a, some b => some (a ++ b)
    | _, _ => none
end

/-- The uses of one list: none, one as a whole, or all by one identity. -/
def oneUse : List LUse → Bool
  | [] => true
  | [.whole] => true
  | [.each] => true
  | .key k :: rest => rest.all (· == .key k)
  | _ => false

/-- The uses at depth `j`. -/
def usesAt (us : List (Nat × LUse)) (j : Nat) : List LUse :=
  us.filterMap fun (d, u) => if d == j then some u else none

/-- The action's body is one the proofs of the entity steps for `path`,
of entity `e`, cover. -/
def pathFits (r : RAggregate) (path : List Nat) (e : REntity) (eF n : Nat) (body : List DStmt) :
    Bool :=
  listsApart r.lists path && e.lists.all (·.1 < eF) &&
  match dUsesAll { path, pf := pathFields r.lists path, n, aDims := r.dims.length,
                   eDims := e.dims.length, eF, counts := pathCounts r.lists path } body with
  | some us => (List.range path.length).all fun j => oneUse (usesAt us j)
  | none => false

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

theorem stepR_fillValues (c : Ctx) (o : LExpr → Bool) (s : RStmt) (u : List (Option Nat)) :
    stepR c (s.fillValues o) u = stepR c s u := by
  cases s <;> simp [RStmt.fillValues, stepR]

theorem eStep_fillValues (c : ECtx) (o : LExpr → Bool) :
    ∀ (s : EStmt) (dep : Nat) (each : Bool) (u : List Ty),
      eStep c (s.fillValues o) dep each u = eStep c s dep each u
  | .byKey l k x, dep, each, u => by
    simp only [EStmt.fillValues, eStep, eStep_fillValues c o x]
  | .drop _ _ _ _ _, _, _, _ | .move _ _ _ _, _, _, _ | .set _ _, _, _, _
  | .setEach _ _ _, _, _, _ | .ite _ _ _, _, _, _ | .fail _ _, _, _, _ | .add _ _, _, _, _
  | .atMove _ _ _ _ _ _, _, _, _ | .forEach _ _, _, _, _ => rfl

theorem rStep_fillValues (c : ECtx) (o : LExpr → Bool) (s : RStmt) (u : List Ty) :
    rStep c (s.fillValues o) u = rStep c s u := by
  cases s <;> simp [RStmt.fillValues, rStep, eStep_fillValues]

theorem eUses_fillValues (c : UCtx) (o : LExpr → Bool) :
    ∀ (s : EStmt) (dep : Nat) (each : Bool),
      eUses c (s.fillValues o) dep each = eUses c s dep each
  | .byKey l k x, dep, each => by
    simp only [EStmt.fillValues, eUses, eUses_fillValues c o x]
  | .drop _ _ _ _ _, _, _ | .move _ _ _ _, _, _ | .set _ _, _, _ | .setEach _ _ _, _, _
  | .ite _ _ _, _, _ | .fail _ _, _, _ | .add _ _, _, _ | .atMove _ _ _ _ _ _, _, _
  | .forEach _ _, _, _ => rfl

theorem rUses_fillValues (c : UCtx) (o : LExpr → Bool) (s : RStmt) :
    rUses c (s.fillValues o) = rUses c s := by
  cases s <;> simp [RStmt.fillValues, rUses, eUses_fillValues]

end Entia.Verify
