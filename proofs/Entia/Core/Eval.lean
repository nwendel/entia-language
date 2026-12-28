import Entia.Core.Syntax
import Entia.Core.Value
import Entia.Text.Trim
import Entia.Text.Int
import Entia.Text.Order

/-!
# Expressions and functions: the reference evaluator (SPEC.md §7.17, §11.3, §12.8, X1)

The expressions of the run form (SPEC.md §11.3) and what they mean
(§12.8). This is the second implementation of running a function: the code
generator (`crates/entia_codegen`, WebAssembly) is compared with it on every
function of the conformance suite and on random expressions.

TRUSTED DEFINITIONS: `Expr`, `allTrue`, `Failure.isLimit`, `unchecked`, `stuck`, `unproved`, `RFunction`, `inRange`, `remainder`, `intArith`, `decUnits`,
`decScale`, `decMake`, `decArith`, `decNeg`, `decOrder`, `replaceFields`,
`partText`, `joinTexts`,
`pickFields`,
`Makes`, `Keeping`, `Keeping.made`, `Block`, `Flow`, `setSlot`, `eval`, `iterate`, `evalBlock`, `runBody`, `callDepth`, `callFn`
and `runFunction`. They are the meaning of §12.8; review them like spec
text.

An expression the checker accepted never reaches `stuck`: that is type
soundness, proved in `Entia.Types` (`type_soundness`) against the typing
rules of §7.17.5. `stuck` is also the answer for a block that ends without
a `return`, which the checker does not accept (§7.17.2). A rule the
prover proves (`remainder`'s divisor, `toInt`'s text, an option's value)
that does not hold is the failure `Unproved`, not `stuck`. When the depth allowed for calls runs
out the answer is the failure `TooDeep` (§12.8).

Not modelled here (done by the unverified glue of `Main.lean` and
`Entia.RunForm`): JSON. This file imports only `Entia.Core.Value` and
`Entia.Text`, so `entia check --certify` hands it to `lean` as it is to run
the constants of a program (SPEC.md §7.42.6.2); what is proved about it is
in `Entia.Core.Expr`.
-/

namespace Entia.Run
open Entia.Core

/-! ## The run form of expressions -/

inductive ArithOp where
  | add | sub | mul
  deriving Repr, DecidableEq, Inhabited

inductive OrderOp where
  | lt | le | gt | ge
  deriving Repr, DecidableEq, Inhabited

/-- A typed expression (SPEC §11.3). `dec` says that an operator works on
`Decimal`; a `record` names its value type; `withFields` and `field` give
fields by index. -/
inductive Expr where
  | bool (b : Bool)
  | int (n : Int)
  | text (s : String)
  | dec (digits : String)
  | none
  | some (e : Expr)
  | list (items : List Expr)
  | record (name : Name) (fields : List Expr)
  | withFields (base : Expr) (fields : List (Nat × Expr))
  /-- The fields `fields` of `of`, as the shape `name` (SPEC §7.18). -/
  | shape (of : Expr) (name : Name) (fields : List Nat)
  | field (of : Expr) (field : Nat)
  | param (p : Nat)
  | letVal (k : Nat)
  | call (function : Nat) (args : List Expr)
  | neg (dec : Bool) (of : Expr)
  | arith (op : ArithOp) (dec : Bool) (left right : Expr)
  | order (op : OrderOp) (dec : Bool) (left right : Expr)
  /-- `<` on two texts or two dates, or with `instant` on two instants
  (SPEC §7.17.7, `Entia.Text.before`). -/
  | textBefore (instant : Bool) (left right : Expr)
  | equal (left right : Expr)
  | not (e : Expr)
  /-- The number of characters of a text (SPEC §7.23.7). -/
  | length (e : Expr)
  /-- The text without blanks at its ends (SPEC §7.23.8, `Entia.Text.trim`). -/
  | trim (e : Expr)
  /-- How many items a list has (SPEC §7.40.1). -/
  | count (e : Expr)
  /-- The item of a list at a position, the first at 0, where the position
  is proved to be in the list (SPEC §7.40.2). -/
  | itemAt (e position : Expr)
  /-- The list with an item after its items (SPEC §7.40.3). -/
  | append (e item : Expr)
  | and (left right : Expr)
  | or (left right : Expr)
  | implies (left right : Expr)
  /-- `remainder(a, b)` for `b > 0` (SPEC §7.26.7, `remainder`). -/
  | remainder (left right : Expr)
  /-- Whether a text says a whole number (SPEC §7.27.2, `Entia.Text.isInt`). -/
  | isInt (e : Expr)
  /-- The number a text says, where `isInt` holds of it (SPEC §7.27.2). -/
  | toInt (e : Expr)
  /-- `name is none` (SPEC §7.27.3). -/
  | isNone (e : Expr)
  /-- Whether no two entities of one type in the entity or aggregate `e` of
  type `r` share an identity, at any depth (SPEC §7.14.1). -/
  | distinct (r : REntity) (e : Expr)
  /-- What an option holds, where a test told that it holds something
  (SPEC §7.27.4). -/
  | held (e : Expr)
  /-- `option else fallback` (SPEC §7.27.8): what `e` holds, or `d` when it
  holds nothing; with `keep`, `e` itself when it holds something. -/
  | orElse (keep : Bool) (e d : Expr)
  /-- The choice `choice` holding `e` as its case `index`, named `name`
  (SPEC §7.29.4). -/
  | inCase (choice : Name) (index : Nat) (name : Name) (e : Expr)
  /-- Whether the choice `e` holds its case `index` (how `Match` is read,
  `matchS`). -/
  | isCase (index : Nat) (e : Expr)
  /-- What the choice `e` holds, where a `when` told that it holds its case
  `index` (SPEC §7.29.5). -/
  | caseOf (index : Nat) (e : Expr)
  /-- A text with expressions inside (SPEC §7.30.3): the parts, each a value
  that is one word, written one after the other (`joinTexts`). -/
  | join (parts : List Expr)
  -- Only in the steps of the invariants that read data (SPEC §7.45.9),
  -- never in a function: what a change of an owned list makes, as
  -- `Entia.Run.execS` makes it.
  /-- A new entity or aggregate `name` (SPEC §7.12.4): its fields, and per
  dimension the state it starts in with the fields of that state. -/
  | entity (name : Name) (fields : List Expr) (dims : List Expr)
  /-- The index of the state dimension `dim` of the entity `e` is in. -/
  | entityState (e : Expr) (dim : Nat)
  /-- The entity `e` with the fields `fields` set, in order. -/
  | entityWith (e : Expr) (fields : List (Nat × Expr))
  /-- The entity `e` with dimension `dim` in state `target`, whose fields
  hold `fields`, one for each in order (SPEC §7.12.5). -/
  | entityMove (e : Expr) (dim target : Nat) (fields : List Expr)
  /-- Field `index` of the state `state` of dimension `dim` of the entity
  `e`, read where the dimension was told to be in that state. -/
  | stateField (e : Expr) (dim state index : Nat)
  /-- The position from 0 of the first item of the list `e` that is `key`,
  or, with a field, of the first entity whose field `field` is `key`
  (`Entia.Run.findKey`); -1 when there is none. -/
  | listFind (e : Expr) (field : Option Nat) (key : Expr)
  /-- The list `e` with its item at `position` (from 0) made into `item`,
  read with that item as parameter 0 before the others. -/
  | listUpdate (e position item : Expr)
  /-- The list `e` without its item at `position` (from 0). -/
  | listRemoveAt (e position : Expr)
  /-- Every item of the list `e` made into `item`, read with the item as
  parameter 0 before the others. -/
  | listMap (s t : Ty) (e item : Expr)
  /-- Whether `item` is true for every item of the list `e`, read with the
  item as parameter 0 before the others (§7.45.3). -/
  | listAll (e item : Expr)
  /-- `e`, of type `t`, worked out once; `item` reads it as parameter 0
  before the others (SPEC §7.17.2). -/
  | once (t : Ty) (e item : Expr)
  /-- `thn` when `c` is true, `els` when it is false. -/
  | choose (c thn els : Expr)
  deriving Repr, Inhabited

/-- A statement of a command about aggregates and entities (SPEC §7.28,
§7.54, §7.16), the operations of the stores among them: run by
`Entia.Effects.cmdBlock` through `Entia.Effects.aggRun`; a function never has
one (SPEC §7.17). `owner` is the place of the aggregate in the program, and a
store is named by its effect: every store is run by the same rules. -/
inductive AggStmt where
  /-- `let x := e` in a command, where `e` gives a new aggregate: the let
  slot `k` holds it. A step of its own in the trace (SPEC §12.4). -/
  | make (k : Nat) (e : Expr)
  /-- `x.action(args)` on the aggregate in let slot `k`: the result replaces
  it; a deletion leaves `none` (the aggregate is gone, SPEC §12.2). -/
  | act (k owner action : Nat) (args : List Expr)
  /-- `withIdentity(unidentified, e)` (SPEC §7.34.7): let slot `k` holds the
  `Unidentified<...>` of let slot `source` with the identity `e`. -/
  | identify (k source owner : Nat) (e : Expr)
  /-- `Store.insert(x)` of the aggregate in let slot `k` (SPEC §7.28.3). -/
  | insert (store : Name) (k owner : Nat)
  /-- `Store.save(x)` of the aggregate in let slot `k` (SPEC §7.28.3). -/
  | save (store : Name) (k owner : Nat)
  /-- `Store.insert(unidentified)` of the one in let slot `source` (SPEC
  §7.34.3): let slot `k` holds the aggregate with the number the store gives. -/
  | assign (store : Name) (k source owner : Nat)
  /-- `Store.get(e)`: let slot `k` holds the aggregate with that identity. -/
  | get (store : Name) (k owner : Nat) (e : Expr)
  /-- `Store.exists(e)`: let slot `k` says whether the store has one. -/
  | exist (store : Name) (k owner : Nat) (e : Expr)
  /-- `Store.all()`: let slot `k` holds every aggregate of one type. -/
  | all (store : Name) (k owner : Nat)
  /-- `Store.delete(gone)` of what a deletion gave, in let slot `k`. -/
  | delete (store : Name) (k owner : Nat)
  deriving Repr, Inhabited

/-- The effects whose operations a statement calls: the store it names. -/
def AggStmt.effects : AggStmt → List Name
  | .insert store .. | .save store .. | .assign store .. | .get store .. | .exist store .. | .all store ..
  | .delete store .. => [store]
  | .make .. | .act .. | .identify .. => []

/-- The let slot a statement leaves its value in. -/
def AggStmt.slot : AggStmt → Nat
  | .make k .. | .act k .. | .identify k .. | .insert _ k .. | .save _ k .. | .assign _ k ..
  | .get _ k .. | .exist _ k .. | .all _ k .. | .delete _ k .. => k

/-- The statements of a function body, in order (SPEC §7.17.2, §11.3):
`letS k e rest` puts the value of `e` in let slot `k` (a `let`, a `var` or
an assignment); `ifS c thn els rest` runs `thn` when `c` is true and `els`
when it is false, and `rest` when the block run did not return; `loop k a
b body rest` runs `body` for every integer from `a` to `b`, in slot `k`,
and then `rest`; `ret e` returns; `done` is the end of a block.

Only in the body of a command (SPEC §7.26.4, `Entia.Effects`):
`write e rest` is `Console.write(e)`, `ask k e rest` puts the answer of
`Console.ask(e)` in let slot `k`, `deferWrite e rest` is `defer
Console.write(e)` (SPEC §7.32.3: the text is computed here and written
after the command ended well), and `stop` is `return` without a value.
A function's body has none of them; there they are `stuck`. -/
inductive Block where
  | done
  | ret (e : Expr)
  | write (e : Expr) (rest : Block)
  | ask (k : Nat) (e : Expr) (rest : Block)
  | deferWrite (e : Expr) (rest : Block)
  | stop
  | letS (k : Nat) (e : Expr) (rest : Block)
  /-- Only in the body of an action, a constructor or a deletion (SPEC
  §12.3): `cond` is what is proved to be true there (§7.15.1), and `rest`
  runs. Where it is false, the proof was wrong: `Unproved`. -/
  | check (cond : Expr) (rest : Block)
  | ifS (c : Expr) (thn els rest : Block)
  | loop (k : Nat) (a b : Expr) (body rest : Block)
  /-- `repeat { body }` in a command (SPEC §7.51): rounds of
  `body` until one ends the command. The checker puts nothing after it, so
  `rest` is `done`. -/
  | repeatS (body rest : Block)
  /-- A call of another command from a command (SPEC §7.52): `args` are
  computed, the command at `callee` (its place in the program's commands)
  runs on them, and the value it gives goes in let slot `k` when there is
  one. -/
  | command (k : Option Nat) (callee : Nat) (args : List Expr) (rest : Block)
  /-- `fail e` in a command (SPEC §7.60.2): the command ends with the value
  of `e`, a value of the declared type `failure`. -/
  | fail (failure : Name) (e : Expr)
  /-- `try` before a call in a command (SPEC §7.60.4): `body` is the call.
  Slot `k` says how it ended: 0 when it ended well, and `n` when it failed
  with a value of the `n`th type of `failures`, which is then in that one's
  slot. Any other failure goes on. -/
  | tryS (body : Block) (k : Nat) (failures : List (Name × Nat)) (rest : Block)
  /-- A statement about aggregates or entities in a command (SPEC §7.28,
  §7.54). -/
  | agg (s : AggStmt) (rest : Block)
  deriving Repr, Inhabited

/-- A function (SPEC §7.17). -/
structure RFunction where
  name : Name
  body : Block
  /-- Whether it is a constructor of an aggregate (SPEC §7.25.4): what it
  gives is one the run made (SPEC §12.4). -/
  makes : Bool := false
  deriving Repr, Inhabited

/-! ## Numbers (SPEC §12.8) -/

def overflow : Failure := ⟨"Overflow", [], none⟩

/-- Calls nested deeper than `callDepth` (SPEC §12.8). -/
def tooDeep : Failure := ⟨"TooDeep", [], none⟩

/-- Whether a failure is a limit of the machine, `overflow` or `tooDeep`:
what was asked has an answer, which was not worked out. -/
def Failure.isLimit (f : Failure) : Bool :=
  f.name == overflow.name || f.name == tooDeep.name

/-- What evaluation answers on an expression the checker would not accept:
one that breaks the typing rules (`Entia.Types`, which proves that a
well-typed function never gets here). -/
def stuck : Failure := ⟨"Stuck", [], none⟩

/-- What evaluation answers when a rule that the prover proves, not the
types, does not hold: `remainder(a, b)` with `b <= 0`, `toInt` of a text
that is not a whole number, what a `none` holds, or what a choice holds as
a case it does not hold. Well-typed, so not `stuck`; the facts of the path
(`if`, `is none`, `when`) and the prover rule these out (`E0311`,
VERIFICATION.md §7). -/
def unproved : Failure := ⟨"Unproved", [], none⟩

/-- What evaluation answers where what is proved of a run could not be
worked out within the limits of the machine: `n + 1 > n` of the largest
`Int`. It is true, and the compiled run, which does not test it, goes on
(SPEC §12.3); how, this evaluator does not say. -/
def unchecked : Failure := ⟨"Unchecked", [], none⟩

/-- The range of `Int`: 64-bit signed. -/
def inRange (n : Int) : Bool := -9223372036854775808 ≤ n && n ≤ 9223372036854775807

def checked (n : Int) : Except Failure Int := if inRange n then .ok n else .error overflow

def ArithOp.apply : ArithOp → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

def OrderOp.holds : OrderOp → Int → Int → Bool
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .gt, a, b => a > b
  | .ge, a, b => a ≥ b

/-- `remainder(a, b)` (SPEC §7.26.7): the `r` with `0 <= r < b` such that
`a - r` is a multiple of `b`, Lean's `Int.emod` (`remainder_spec`). -/
def remainder (a b : Int) : Int := a % b

/-- Arithmetic on `Int`: the integer result, or `Overflow` out of range. -/
def intArith (op : ArithOp) (a b : Int) : Except Failure Int := checked (op.apply a b)

/-- The units of a decimal: its digits read as one integer (`12.50` is
1250, `-0.5` is -5). -/
def decUnits (digits : String) : Int :=
  let magnitude : Nat :=
    (digits.toList.filter Char.isDigit).foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0
  if digits.toList.head? == some '-' then -(magnitude : Int) else magnitude

/-- The scale of a decimal: the number of digits after the point. -/
def decScale (digits : String) : Nat :=
  ((digits.toList.dropWhile (· != '.')).drop 1).length

/-- The text of a decimal with the given units and scale: `scale` digits
after the point, at least one before it, `-` in front below zero. -/
def decMake (units : Int) (scale : Nat) : String :=
  let digits := (toString units.natAbs).toList
  let padded := List.replicate (scale + 1 - digits.length) '0' ++ digits
  let whole := padded.take (padded.length - scale)
  let fraction := padded.drop (padded.length - scale)
  let body := if scale == 0 then whole else whole ++ ['.'] ++ fraction
  String.mk (if units < 0 then '-' :: body else body)

/-- Both sides at the larger of the two scales: their units and that scale. -/
def decAligned (a b : String) : Except Failure (Int × Int × Nat) := do
  let ua ← checked (decUnits a)
  let ub ← checked (decUnits b)
  let scale := max (decScale a) (decScale b)
  let ua ← checked (ua * 10 ^ (scale - decScale a))
  let ub ← checked (ub * 10 ^ (scale - decScale b))
  return (ua, ub, scale)

def decArith (op : ArithOp) (a b : String) : Except Failure String :=
  match op with
  | .mul => do
    let ua ← checked (decUnits a)
    let ub ← checked (decUnits b)
    let r ← checked (ua * ub)
    return decMake r (decScale a + decScale b)
  | op => do
    let (ua, ub, scale) ← decAligned a b
    let r ← checked (op.apply ua ub)
    return decMake r scale

def decNeg (a : String) : Except Failure String := do
  let u ← checked (decUnits a)
  let r ← checked (-u)
  return decMake r (decScale a)

def decOrder (op : OrderOp) (a b : String) : Except Failure Bool := do
  let (ua, ub, _) ← decAligned a b
  return op.holds ua ub

/-! ## Evaluation (SPEC §12.8) -/

/-- The word a value is (SPEC §7.30.3), as a text with expressions inside shows
it: a text, a `Date` or an `Instant` as itself, a `Decimal` as its digits, an
`Int` in decimal with `-` below zero (`Entia.Text.decimal`), a `Bool` as `true`
or `false`. Any other value is no word. It is what a store keeps of the value,
without the quotes, and what is typed for it (`Entia.Effects.boundary_word`). -/
def partText : Value → Option (List Char)
  | .text s | .dec s => some s.toList
  | .int n => some (Entia.Text.decimal n)
  | .bool b => some (if b then ['t', 'r', 'u', 'e'] else ['f', 'a', 'l', 's', 'e'])
  | _ => none

/-- The parts of a text with names inside, written one after the other. -/
def joinTexts : List Value → Option (List Char)
  | [] => some []
  | v :: vs =>
    match partText v, joinTexts vs with
    | some a, some b => some (a ++ b)
    | _, _ => none

/-- The fields a shape names, in the shape's order (SPEC §7.18.5). -/
def pickFields (fields : List Value) : List Nat → Option (List Value)
  | [] => some []
  | i :: rest =>
    match fields[i]?, pickFields fields rest with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- The fields of a value with the given ones replaced, in order. -/
def replaceFields (fields : List Value) : List (Nat × Value) → List Value
  | [] => fields
  | (i, v) :: rest => replaceFields (fields.set i v) rest

/-- Whether every one of the `Bool`s is true; `stuck` for a value that is
no `Bool` (§7.45.3). -/
def allTrue : List Value → Except Failure Value
  | [] => .ok (.bool true)
  | .bool b :: rest =>
    match allTrue rest with
    | .ok (.bool c) => .ok (.bool (b && c))
    | _ => .error stuck
  | _ :: _ => .error stuck

/-- What a list is searched for in an item (`Expr.listFind`): field `field`
of an entity, or the item itself. -/
def _root_.Entia.Run.Value.part (v : Value) : Option Nat → Value
  | .some f => v.toEnt.fields.getD f .none
  | .none => v

/-! ## Where evaluation happens

Evaluation is written once, for every monad `m` that says what a failure is
and what happens where a constructor gives an aggregate (`Makes`). There are
two: `Except Failure` works out a value and nothing else (a constant, a rule,
an argument, what the theorems about functions are about), and `Keeping` also
keeps the aggregates that were made, for the result of a run (SPEC §12.4).
That both give the same value is `callFn_keeping` in `Entia.Core.Keeping`. -/

class Makes (m : Type → Type) where
  /-- A value that was worked out, or a failure. -/
  worked {α : Type} : Except Failure α → m α
  /-- A constructor gives this aggregate. -/
  made : Value → m Value
  /-- How `x` ends, without ending here and without making anything: a
  `check` is proved, and no compiled run works it out (SPEC §12.3). -/
  asked {α : Type} : m α → m (Except Failure α)

export Makes (worked made asked)

/-- Ends with the failure `f`. -/
abbrev stop {m : Type → Type} [Makes m] {α : Type} (f : Failure) : m α := worked (.error f)

instance : Makes (Except Failure) where
  worked x := x
  made v := .ok v
  asked x := .ok x

/-- The aggregates a run made, in the order they were made (SPEC §12.4): each
as it is now, or `none` once it was deleted. The one with the number `n` is
at `n - 1`. -/
abbrev Held := Array (Option Value)

/-- Evaluation that keeps what it makes. -/
abbrev Keeping := StateT Held (Except Failure)

/-- An aggregate that nobody holds gets the next number and is kept; one that
another constructor made has its number. -/
def Keeping.made : Value → Keeping Value
  | .entity name fields dims .nobody => fun held =>
    let v := Value.entity name fields dims (.run (held.size + 1))
    .ok (v, held.push (some v))
  | v => fun held => .ok (v, held)

instance : Makes Keeping where
  worked x := fun held => x.map (·, held)
  made := Keeping.made
  asked x := fun held => .ok ((x held).map (·.1), held)

section
variable {m : Type → Type} [Monad m] [Makes m]

mutual
/-- The value of an expression. `call` runs a function of the program on
its arguments; `params` and `lets` are the values in scope. -/
def eval (call : Nat → List Value → m Value) (params lets : List Value) :
    Expr → m Value
  | .bool b => return (.bool b)
  | .int n => return (.int n)
  | .text s => return (.text s)
  | .dec digits => return (.dec digits)
  | .none => return .none
  | .some e => do return .some (← eval call params lets e)
  | .list items => do return .list (← evalAll call params lets items)
  | .record name fields => do return .record name (← evalAll call params lets fields)
  | .withFields base fields => do
    match ← eval call params lets base with
    | .record name old =>
      return .record name (replaceFields old (← evalFields call params lets fields))
    | _ => stop stuck
  | .shape of name fields => do
    match ← eval call params lets of with
    | .record _ own =>
      match pickFields own fields with
      | .some picked => return .record name picked
      | .none => stop stuck
    | _ => stop stuck
  | .field of field => do
    match ← eval call params lets of with
    | .record _ fields =>
      match fields[field]? with
      | .some v => return v
      | .none => stop stuck
    -- A field of an entity (SPEC §7.45.8), read as the run reads it
    -- (`Entia.Run.execE`): every entity has the fields of its type.
    | .entity _ fields _ _ => return fields.getD field .none
    | _ => stop stuck
  | .param p =>
    match params[p]? with
    | .some v => return v
    | .none => stop stuck
  | .letVal k =>
    match lets[k]? with
    | .some v => return v
    | .none => stop stuck
  | .call function args => do call function (← evalAll call params lets args)
  | .neg dec of => do
    match dec, ← eval call params lets of with
    | false, .int n => return .int (← worked (checked (-n)))
    | true, .dec a => return .dec (← worked (decNeg a))
    | _, _ => stop stuck
  | .arith op dec left right => do
    let l ← eval call params lets left
    let r ← eval call params lets right
    match dec, l, r with
    | false, .int a, .int b => return .int (← worked (intArith op a b))
    | true, .dec a, .dec b => return .dec (← worked (decArith op a b))
    | _, _, _ => stop stuck
  | .order op dec left right => do
    let l ← eval call params lets left
    let r ← eval call params lets right
    match dec, l, r with
    | false, .int a, .int b => return .bool (op.holds a b)
    | true, .dec a, .dec b => return .bool (← worked (decOrder op a b))
    | _, _, _ => stop stuck
  | .textBefore instant left right => do
    let l ← eval call params lets left
    let r ← eval call params lets right
    match l, r with
    | .text a, .text b =>
      return .bool (if instant then Entia.Text.instantBefore a.toList b.toList
        else Entia.Text.before a.toList b.toList)
    | _, _ => stop stuck
  | .equal left right => do
    let l ← eval call params lets left
    let r ← eval call params lets right
    return .bool (Value.eq l r)
  | .not e => do
    match ← eval call params lets e with
    | .bool b => return .bool (!b)
    | _ => stop stuck
  | .length e => do
    match ← eval call params lets e with
    | .text s => return .int s.length
    | _ => stop stuck
  | .trim e => do
    match ← eval call params lets e with
    | .text s => return .text (String.mk (Entia.Text.trim s.toList))
    | _ => stop stuck
  | .count e => do
    match ← eval call params lets e with
    | .list vs => return .int vs.length
    | _ => stop stuck
  | .itemAt e position => do
    let l ← eval call params lets e
    let p ← eval call params lets position
    match l, p with
    | .list vs, .int n =>
      if 0 ≤ n then
        match vs[n.toNat]? with
        | .some v => return v
        | .none => stop unproved
      else stop unproved
    | _, _ => stop stuck
  | .append e item => do
    let l ← eval call params lets e
    let v ← eval call params lets item
    -- As the run appends (`Entia.Run.Val.eval`).
    return .list (l.items ++ [v])
  | .remainder left right => do
    let l ← eval call params lets left
    let r ← eval call params lets right
    match l, r with
    | .int a, .int b => if 0 < b then return .int (remainder a b) else stop unproved
    | _, _ => stop stuck
  | .isInt e => do
    match ← eval call params lets e with
    | .text s => return .bool (Entia.Text.isInt s.toList)
    | _ => stop stuck
  | .toInt e => do
    match ← eval call params lets e with
    | .text s =>
      match Entia.Text.readInt s.toList with
      | .some n => return .int n
      | .none => stop unproved
    | _ => stop stuck
  | .isNone e => do
    match ← eval call params lets e with
    | .none => return .bool true
    | .some _ => return .bool false
    | _ => stop stuck
  | .distinct r e => do
    let v ← eval call params lets e
    return .bool (clash r v.toEnt.fields).isNone
  | .held e => do
    match ← eval call params lets e with
    | .some v => return v
    | .none => stop unproved
    | _ => stop stuck
  | .orElse keep e d => do
    match ← eval call params lets e with
    | .some v => return (if keep then .some v else v)
    | .none => eval call params lets d
    | _ => stop stuck
  | .inCase _ index name e => do return .case name index (← eval call params lets e)
  | .isCase index e => do
    match ← eval call params lets e with
    | .case _ i _ => return .bool (i == index)
    | _ => stop stuck
  | .caseOf index e => do
    match ← eval call params lets e with
    | .case _ i v => if i == index then return v else stop unproved
    | _ => stop stuck
  | .join parts => do
    match joinTexts (← evalAll call params lets parts) with
    | .some cs => return .text (String.mk cs)
    | .none => stop stuck
  | .entity name fields dims => do
    let vs ← evalAll call params lets fields
    return .entity name vs ((← evalAll call params lets dims).map Value.state)
  | .entityState e d => do
    let v ← eval call params lets e
    return .int (stateOf v.toEnt.dims d)
  | .entityWith e fs => do
    let v ← eval call params lets e
    let cs ← evalFields call params lets fs
    let ent := v.toEnt
    return Ent.toValue { ent with fields := replaceFields ent.fields cs }
  | .entityMove e d t fields => do
    let v ← eval call params lets e
    let held ← evalAll call params lets fields
    let ent := v.toEnt
    return Ent.toValue { ent with dims := ent.dims.set d (t, held) }
  | .stateField e d t i => do
    let v ← eval call params lets e
    let at_ := v.toEnt.dims.getD d (0, [])
    if at_.1 == t then
      match at_.2[i]? with
      | .some x => return x
      | .none => stop stuck
    else stop unproved
  | .listFind e f key => do
    let l ← eval call params lets e
    let k ← eval call params lets key
    return .int (match findIdx (fun v => (v.part f).eq k) l.items with
      | .some i => (i : Int)
      | .none => -1)
  | .listUpdate e position item => do
    let l ← eval call params lets e
    match ← eval call params lets position with
    | .int n =>
      if 0 ≤ n then
        match l.items[n.toNat]? with
        | .some x => return .list (l.items.set n.toNat (← eval call (x :: params) lets item))
        | .none => stop unproved
      else stop unproved
    | _ => stop stuck
  | .listRemoveAt e position => do
    let l ← eval call params lets e
    match ← eval call params lets position with
    | .int n => return .list (l.items.eraseIdx n.toNat)
    | _ => stop stuck
  | .listMap _ _ e item => do
    let l ← eval call params lets e
    return .list (← l.items.mapM fun v => eval call (v :: params) lets item)
  | .listAll e item => do
    let l ← eval call params lets e
    worked <| allTrue (← l.items.mapM fun v => eval call (v :: params) lets item)
  | .once _ e item => do
    let v ← eval call params lets e
    eval call (v :: params) lets item
  | .choose c thn els => do
    match ← eval call params lets c with
    | .bool true => eval call params lets thn
    | .bool false => eval call params lets els
    | _ => stop stuck
  -- The right side is not evaluated when the left side decides.
  | .and left right => do
    match ← eval call params lets left with
    | .bool false => return .bool false
    | .bool true =>
      match ← eval call params lets right with
      | .bool b => return .bool b
      | _ => stop stuck
    | _ => stop stuck
  | .or left right => do
    match ← eval call params lets left with
    | .bool true => return .bool true
    | .bool false =>
      match ← eval call params lets right with
      | .bool b => return .bool b
      | _ => stop stuck
    | _ => stop stuck
  | .implies left right => do
    match ← eval call params lets left with
    | .bool false => return .bool true
    | .bool true =>
      match ← eval call params lets right with
      | .bool b => return .bool b
      | _ => stop stuck
    | _ => stop stuck

def evalAll (call : Nat → List Value → m Value) (params lets : List Value) :
    List Expr → m (List Value)
  | [] => return []
  | e :: rest => do
    let v ← eval call params lets e
    return v :: (← evalAll call params lets rest)

def evalFields (call : Nat → List Value → m Value) (params lets : List Value) :
    List (Nat × Expr) → m (List (Nat × Value))
  | [] => return []
  | (i, e) :: rest => do
    let v ← eval call params lets e
    return (i, v) :: (← evalFields call params lets rest)
end

/-- The state `index` of a dimension with its fields, as an entity starts in
it (SPEC §7.12.4). -/
@[reducible] def Expr.state (index : Nat) (fields : List Expr) : Expr :=
  .inCase "" index "" (.record "" fields)

/-- The let slots with slot `k` set to `v`. Slots are numbered in the
order the lets are written, so a slot before `k` may be unset (its let is
in a block that did not run); nothing reads it then. -/
def setSlot (lets : List Value) (k : Nat) (v : Value) : List Value :=
  if k < lets.length then lets.set k v
  else lets ++ List.replicate (k - lets.length) Value.none ++ [v]

/-- How running a block ended: it returned a value, or it reached its end
with these let slots. -/
inductive Flow where
  | returned (v : Value)
  | next (lets : List Value)

/-- `n` rounds of a loop, the first with the integer `i`: each round gets
the let slots the one before left, and a round that returns ends the loop. -/
def iterate (round : List Value → Int → m Flow) :
    Nat → Int → List Value → m Flow
  | 0, _, lets => return (.next lets)
  | n + 1, i, lets => do
    match ← round lets i with
    | .returned v => return .returned v
    | .next lets => iterate round n (i + 1) lets

/-- Runs a block. -/
def evalBlock (call : Nat → List Value → m Value) (params : List Value) :
    List Value → Block → m Flow
  | lets, .done => return (.next lets)
  | lets, .ret e => do return .returned (← eval call params lets e)
  -- Operations of effects are not in a function's body (SPEC §7.26.4).
  | _, .write _ _ => stop stuck
  | _, .ask _ _ _ => stop stuck
  | _, .deferWrite _ _ => stop stuck
  | _, .stop => stop stuck
  -- `repeat` is not in a function's body (SPEC §7.51).
  | _, .repeatS _ _ => stop stuck
  | _, .fail _ _ => stop stuck
  | _, .tryS _ _ _ _ => stop stuck
  -- Commands are not called in a function's body (SPEC §7.52).
  | _, .command _ _ _ _ => stop stuck
  -- Aggregates and entities are not made or changed in a function (SPEC §7.17).
  | _, .agg _ _ => stop stuck
  | lets, .letS k e rest => do
    let v ← eval call params lets e
    evalBlock call params (setSlot lets k v) rest
  -- No compiled run tests it (SPEC §12.3): only a false one says that a
  -- proof was wrong. Where a limit of the machine keeps it from being
  -- worked out, the run ends as it does without it when it meets a limit
  -- too, as where the line after it works out the same; otherwise this
  -- evaluator does not say how it ends.
  | lets, .check cond rest => do
    match ← asked (eval call params lets cond) with
    | .ok (.bool true) => evalBlock call params lets rest
    | .ok (.bool false) => stop unproved
    | .ok _ => stop stuck
    | .error f =>
      if f.isLimit then
        match ← asked (evalBlock call params lets rest) with
        | .error g => if g.isLimit then stop g else stop unchecked
        | .ok _ => stop unchecked
      else stop f
  | lets, .ifS c thn els rest => do
    match ← eval call params lets c with
    | .bool true =>
      match ← evalBlock call params lets thn with
      | .returned v => return .returned v
      | .next lets => evalBlock call params lets rest
    | .bool false =>
      match ← evalBlock call params lets els with
      | .returned v => return .returned v
      | .next lets => evalBlock call params lets rest
    | _ => stop stuck
  -- Both ends are evaluated once, before the first round.
  | lets, .loop k a b body rest => do
    let first ← eval call params lets a
    let last ← eval call params lets b
    match first, last with
    | .int x, .int y =>
      match ← iterate (fun lets i => evalBlock call params (setSlot lets k (.int i)) body)
          (y - x + 1).toNat x lets with
      | .returned v => return .returned v
      | .next lets => evalBlock call params lets rest
    | _, _ => stop stuck

def runBody (call : Nat → List Value → m Value) (f : RFunction)
    (args : List Value) : m Value := do
  match ← evalBlock call args [] f.body with
  | .returned v => return v
  | .next _ => stop stuck

/-- How deep calls may nest (SPEC §12.8). -/
def callDepth : Nat := 1000

/-- Function `i` on its arguments, with calls nested at most `depth` deep:
deeper is the failure `TooDeep`. What a constructor gives is new
(`Makes.made`). -/
def callFn (fns : List RFunction) : Nat → Nat → List Value → m Value
  | 0, _, _ => stop tooDeep
  | depth + 1, i, args =>
    match fns[i]? with
    | .some f => do
      let v ← runBody (callFn fns depth) f args
      if f.makes then made v else return v
    | .none => stop stuck

end

/-- Running a function without parameters (SPEC §12.8). -/
def runFunction (fns : List RFunction) (i : Nat) : Except Failure Value :=
  callFn fns callDepth i []

/-- `Match (of, arms)` of the run form (SPEC §7.29.5) as a block: a chain
of tests of the case, the last case untested, followed by `rest`. A
choice has at least two cases; `go i arms rest` reads `arms` as the cases
from `i` on. -/
def matchS.go (e : Expr) : Nat → List Block → Block → Block
  | _, [], rest => rest
  | _, [a], rest => .ifS (.bool true) a .done rest
  | i, a :: b :: more, rest => .ifS (.isCase i e) a (matchS.go e (i + 1) (b :: more) .done) rest

def matchS (e : Expr) (arms : List Block) (rest : Block) : Block := matchS.go e 0 arms rest

end Entia.Run
