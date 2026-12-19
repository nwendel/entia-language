import Entia.Core.Eval

/-!
# Constants run with their rules checked (SPEC.md §7.42.6.2, N6b)

A constant has no parameters, so its value is worked out when the program
is built, and that run checks its own rules: wherever its expression makes
a value, calls a function with `requires`, reads `at`, `remainder` or
`toInt`, or views a value as a refinement, the rule that a proof would
prove there is worked out on the value the run has, and the first that is
false ends the run (§7.42.6.2). The compiled code does that for `entia
check`; with `--certify` this reference does it again, with the evaluator
of `Entia.Core.Eval`, and the two must agree (`Entia.Certify.Constants`).

A place that checks is a call of a *guard*: a function index past the
program's functions. Its arguments are what the place works on (the value
made, the arguments of the call, the list and the position); the guard
tests each of its rules on them, each a function of the same arguments,
and then gives the place's value with its `result` function. The rule
tests and results are functions too (`Rules.extras`), after the program's
own; the guards come after them (`Rules.guards`).

TRUSTED DEFINITIONS: `Check`, `Guard`, `brokenRule`, `testAll`,
`checkedFn`, `runChecked`, `Invariant`, `Rules`, the tests and results
(`itself` to `toIntResult`), `fieldsOf`, `returning`, `Rules.extras`, `Rules.requiresStart`, `Rules.guards`,
the guard indices (`Rules.guardIndex` to `Rules.functionGuard`) and
`Rules.runConstant`. They are the meaning of §7.42.6.2; review them like
spec text. Which places of a constant's expression call which guard is
read from the run form by the glue of `Entia.Certify.Constants`.

This file imports only `Entia.Core.Eval`, so `entia check --certify` hands
it to `lean` as it is.
-/

namespace Entia.Run
open Entia.Core

/-! ## Guards -/

/-- A rule tested at a place: `test` is the function that gives its `Bool`
of the place's arguments; `kind` (`invariant` or `requires`), `of` (the
value, the refinement or the function) and `name` say which rule it is. -/
structure Check where
  test : Nat
  kind : Name
  of : Name
  name : Name
  deriving Repr, Inhabited

/-- A place that checks: its rules, in order, and the function that gives
the place's value from its arguments. -/
structure Guard where
  checks : List Check
  result : Nat
  deriving Repr, Inhabited

/-- The failure of a run that met a rule that is false. -/
def brokenRule (c : Check) : Failure :=
  { name := "BrokenRule",
    fields := [("kind", .text c.kind), ("of", .text c.of), ("rule", .text c.name)] }

/-- Tests the rules in order on `args`: the first that is false ends the
run. -/
def testAll (call : Nat → List Value → Except Failure Value) (args : List Value) :
    List Check → Except Failure Unit
  | [] => .ok ()
  | c :: cs => do
    match ← call c.test args with
    | .bool true => testAll call args cs
    | .bool false => .error (brokenRule c)
    | _ => .error stuck

/-- `callFn` with guards: function `i` of `fns` on its arguments, or, past
them, guard `i - fns.length`, which tests its rules on the arguments and
then gives its result. Calls nest at most `depth` deep, as in `callFn`. -/
def checkedFn (fns : List RFunction) (guards : List Guard) :
    Nat → Nat → List Value → Except Failure Value
  | 0, _, _ => .error tooDeep
  | depth + 1, i, args =>
    match fns[i]? with
    | .some f => runBody (checkedFn fns guards depth) f args
    | .none =>
      match guards[i - fns.length]? with
      | .some g => do
        testAll (checkedFn fns guards depth) args g.checks
        checkedFn fns guards depth g.result args
      | .none => .error stuck

/-- Running function `i`, without parameters, with guards (as
`runFunction`). -/
def runChecked (fns : List RFunction) (guards : List Guard) (i : Nat) :
    Except Failure Value :=
  checkedFn fns guards callDepth i []

/-! ## The rules of a program -/

/-- An invariant of a value (SPEC.md §7.19.1), whose `expr` reads the
value's fields as its parameters, or with `refinement` of a refinement
(§7.23.2), whose `expr` reads the value itself as parameter 0. `of` is the
value's or the refinement's index. -/
structure Invariant where
  of : Nat
  refinement : Bool
  name : Name
  expr : Expr
  deriving Repr, Inhabited

/-- What the guards read of a program: per value its name and number of
fields, the names of the refinements, the invariants, and per function its
name and what it requires (each a name and a `Bool` over its
parameters, §7.19.2). -/
structure Rules where
  values : List (Name × Nat)
  refinements : List Name
  invariants : List Invariant
  requires : List (Name × List (Name × Expr))
  deriving Repr, Inhabited

/-- The arguments as they are: the result of a place that only checks. -/
def itself : Expr := .param 0

/-- `at`'s rule `inRange` (SPEC.md §7.40.2) of the list and the position. -/
def inRangeTest : Expr :=
  .and (.order .ge false (.param 1) (.int 1)) (.order .le false (.param 1) (.count (.param 0)))

def itemAtResult : Expr := .itemAt (.param 0) (.param 1)

/-- `remainder`'s rule `positiveDivisor` (SPEC.md §7.26.7). -/
def divisorTest : Expr := .order .gt false (.param 1) (.int 0)

def remainderResult : Expr := .remainder (.param 0) (.param 1)

/-- `toInt`'s rule `isNumber` (SPEC.md §7.27.2). -/
def isNumberTest : Expr := .isInt (.param 0)

def toIntResult : Expr := .toInt (.param 0)

/-- The `k` fields of the value in parameter 0. -/
def fieldsOf (k : Nat) : List Expr := (List.range k).map (Expr.field (.param 0))

/-- A function that gives `e` of its parameters. -/
def returning (e : Expr) : RFunction := { name := "", body := .ret e }

/-- The tests and results, put after the `n` functions of the program: the
seven fixed ones; per invariant its `expr` and the test of it on a value
(on the fields of a value, on the value itself for a refinement); then
every rule a function requires, function by function. -/
def Rules.extras (r : Rules) (n : Nat) : List RFunction :=
  [returning itself, returning inRangeTest, returning itemAtResult, returning divisorTest,
    returning remainderResult,
    returning isNumberTest, returning toIntResult] ++
  (r.invariants.zipIdx.flatMap fun (inv, i) =>
    let own := n + 7 + 2 * i
    [returning inv.expr,
     returning (.call own (if inv.refinement then [.param 0]
       else fieldsOf ((r.values.getD inv.of ("", 0)).2)))]) ++
  r.requires.flatMap fun (_, rules) => rules.map fun (_, e) => returning e

/-- Where the tests of the rules function `f` requires start. -/
def Rules.requiresStart (r : Rules) (n f : Nat) : Nat :=
  n + 7 + 2 * r.invariants.length + ((r.requires.take f).map (·.2.length)).sum

/-- The guards: of `at`, `remainder` and `toInt`; per value, its
invariants; per refinement, its invariants; per function, what it
requires. -/
def Rules.guards (r : Rules) (n : Nat) : List Guard :=
  let invariant (inv : Invariant) (i : Nat) (of : Name) : Check :=
    { test := n + 7 + 2 * i + 1, kind := "invariant", of, name := inv.name }
  [{ checks := [{ test := n + 1, kind := "requires", of := "at", name := "inRange" }],
     result := n + 2 },
   { checks := [{ test := n + 3, kind := "requires", of := "remainder",
                  name := "positiveDivisor" }],
     result := n + 4 },
   { checks := [{ test := n + 5, kind := "requires", of := "toInt", name := "isNumber" }],
     result := n + 6 }] ++
  (r.values.zipIdx.map fun ((name, _), v) =>
    { checks := r.invariants.zipIdx.filterMap fun (inv, i) =>
        if inv.of == v && !inv.refinement then some (invariant inv i name) else none,
      result := n }) ++
  (r.refinements.zipIdx.map fun (name, k) =>
    { checks := r.invariants.zipIdx.filterMap fun (inv, i) =>
        if inv.of == k && inv.refinement then some (invariant inv i name) else none,
      result := n }) ++
  r.requires.zipIdx.map fun ((name, rules), f) =>
    { checks := rules.zipIdx.map fun ((rule, _), j) =>
        { test := r.requiresStart n f + j, kind := "requires", of := name, name := rule },
      result := f }

/-- The function index of guard `g`, for a program of `n` functions. -/
def Rules.guardIndex (r : Rules) (n g : Nat) : Nat := n + (r.extras n).length + g

def Rules.atGuard (r : Rules) (n : Nat) : Nat := r.guardIndex n 0

def Rules.remainderGuard (r : Rules) (n : Nat) : Nat := r.guardIndex n 1

def Rules.toIntGuard (r : Rules) (n : Nat) : Nat := r.guardIndex n 2

/-- Where value `v` is made. -/
def Rules.valueGuard (r : Rules) (n v : Nat) : Nat := r.guardIndex n (3 + v)

/-- Where a value is viewed as refinement `k`. -/
def Rules.refinementGuard (r : Rules) (n k : Nat) : Nat :=
  r.guardIndex n (3 + r.values.length + k)

/-- Where function `f` is called. -/
def Rules.functionGuard (r : Rules) (n f : Nat) : Nat :=
  r.guardIndex n (3 + r.values.length + r.refinements.length + f)

/-- Running the constant `i` of the functions `fns`, whose constants'
places call the guards, with its rules checked. -/
def Rules.runConstant (r : Rules) (fns : List RFunction) (i : Nat) : Except Failure Value :=
  runChecked (fns ++ r.extras fns.length) (r.guards fns.length) i

end Entia.Run
