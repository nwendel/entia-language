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
`createStep`, `actionStep`. They are the meaning of §7.44.3; review them
like spec text.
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

/-- A member of an expanded body as statements of the step. An `if` is
never a member here (it is a `DStmt.ite`, `stepD`), nor is a `fail`. -/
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
  | .add l _, u => c.unknownField (c.lists.getD l 0) u
  | .drop l _ _ _ _, u => c.unknownField (c.lists.getD l 0) u
  | .atMove l _ _ _ _ _, u => c.unknownField (c.lists.getD l 0) u
  | .atSet l _ _ _, u => c.unknownField (c.lists.getD l 0) u
  | .forEach l _, u => c.unknownField (c.lists.getD l 0) u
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
  | .add l _ => c.lists.getD l 0 < c.fields.length
  | .drop l _ _ _ _ => c.lists.getD l 0 < c.fields.length
  | .atMove l _ _ _ _ _ => c.lists.getD l 0 < c.fields.length
  | .atSet l _ _ _ => c.lists.getD l 0 < c.fields.length
  | .forEach l _ => c.lists.getD l 0 < c.fields.length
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
  { fields, lists := r.lists.map (·.1), n,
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

end Entia.Verify
