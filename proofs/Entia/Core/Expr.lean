import Entia.Core.Run
import Entia.Text.Trim
import Entia.Text.Int

/-!
# Expressions and functions: the reference evaluator (SPEC.md §7.17, §11.3, §12.8, X1)

The expressions of the run form (SPEC.md §11.3) and what they mean
(§12.8). This is the second implementation of running a function: the code
generator (`crates/entia_codegen`, WebAssembly) is compared with it on every
function of the conformance suite and on random expressions.

TRUSTED DEFINITIONS: `Expr`, `stuck`, `unproved`, `RFunction`, `inRange`, `remainder`, `intArith`, `decUnits`,
`decScale`, `decMake`, `decArith`, `decNeg`, `decOrder`, `replaceFields`,
`partText`, `joinTexts`,
`pickFields`,
`Block`, `Flow`, `setSlot`, `eval`, `iterate`, `evalBlock`, `runBody`, `callDepth`, `callFn`
and `runFunction`. They are the meaning of §12.8; review them like spec
text.

An expression the checker accepted never reaches `stuck`: that is type
soundness, proved in `Entia.Types` (`type_soundness`) against the typing
rules of §7.17.5. `stuck` is also the answer for a block that ends without
a `return`, which the checker does not accept (§7.17.2). A rule the
prover proves (`remainder`'s divisor, `toInt`'s text, an option's value)
that does not hold is the failure `Unproved`, not `stuck`. When the depth allowed for calls runs
out the answer is the failure `TooDeep` (§12.8).

Not modelled here (done by the unverified glue of `Main.lean`): JSON.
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
  | equal (left right : Expr)
  | not (e : Expr)
  /-- The number of characters of a text (SPEC §7.23.7). -/
  | length (e : Expr)
  /-- The text without blanks at its ends (SPEC §7.23.8, `Entia.Text.trim`). -/
  | trim (e : Expr)
  /-- How many items a list has (SPEC §7.40.1). -/
  | count (e : Expr)
  /-- The item of a list at a position, the first at 1, where the position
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
  /-- What an option holds, where a test told that it holds something
  (SPEC §7.27.4). -/
  | held (e : Expr)
  /-- `option else fallback` (SPEC §7.27.8): what `e` holds, or `d` when it
  holds nothing; with `keep`, `e` itself when it holds something. -/
  | orElse (keep : Bool) (e d : Expr)
  /-- The choice holding `e` as its case `index`, named `name` (SPEC
  §7.29.4). -/
  | inCase (index : Nat) (name : Name) (e : Expr)
  /-- Whether the choice `e` holds its case `index` (how `Match` is read,
  `matchS`). -/
  | isCase (index : Nat) (e : Expr)
  /-- What the choice `e` holds, where a `when` told that it holds its case
  `index` (SPEC §7.29.5). -/
  | caseOf (index : Nat) (e : Expr)
  /-- A text with names inside (SPEC §7.30.3): the parts, each a text, an
  `Int` or a `Bool`, written one after the other (`joinTexts`). -/
  | join (parts : List Expr)
  -- Only in the steps of the invariants that read data (SPEC §7.45.9),
  -- never in a function: what a change of an owned list makes, as
  -- `Entia.Run.execS` makes it.
  /-- The index of the state dimension `dim` of the entity `e` is in. -/
  | entityState (e : Expr) (dim : Nat)
  /-- The entity `e` with the fields `fields` set, in order. -/
  | entityWith (e : Expr) (fields : List (Nat × Expr))
  /-- The entity `e` with dimension `dim` in state `target`, a state
  without fields (`Entia.Run.setDim` with nothing to fill). -/
  | entityMove (e : Expr) (dim target : Nat)
  /-- The position from 1 of the first entity of the list `e` whose field
  `field` is `key` (`Entia.Run.findKey`); 0 when there is none. -/
  | listFind (e : Expr) (field : Nat) (key : Expr)
  /-- The list `e` with its item at `position` (from 1) made into `item`,
  read with that item as parameter 0 before the others. -/
  | listUpdate (e position item : Expr)
  /-- The list `e` without its item at `position` (from 1). -/
  | listRemoveAt (e position : Expr)
  /-- Every item of the list `e` made into `item`, read with the item as
  parameter 0 before the others. -/
  | listMap (e item : Expr)
  /-- `thn` when `c` is true, `els` when it is false. -/
  | choose (c thn els : Expr)
  deriving Repr, Inhabited

/-- The statements of a function body, in order (SPEC §7.17.2, §11.3):
`letS k e rest` puts the value of `e` in let slot `k` (a `let`, a `var` or
an assignment); `ifS c thn els rest` runs `thn` when `c` is true and `els`
when it is false, and `rest` when the block run did not return; `loop k a
b body rest` runs `body` for every integer from `a` to `b`, in slot `k`,
and then `rest`; `ret e` returns; `done` is the end of a block.

Only in the body of a command with effects (SPEC §7.26.4, `Entia.Effects`):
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
  | ifS (c : Expr) (thn els rest : Block)
  | loop (k : Nat) (a b : Expr) (body rest : Block)
  deriving Repr, Inhabited

/-- A function (SPEC §7.17). -/
structure RFunction where
  name : Name
  body : Block
  deriving Repr, Inhabited

/-! ## Numbers (SPEC §12.8) -/

def overflow : Failure := ⟨"Overflow", [], []⟩

/-- Calls nested deeper than `callDepth` (SPEC §12.8). -/
def tooDeep : Failure := ⟨"TooDeep", [], []⟩

/-- What evaluation answers on an expression the checker would not accept:
one that breaks the typing rules (`Entia.Types`, which proves that a
well-typed function never gets here). -/
def stuck : Failure := ⟨"Stuck", [], []⟩

/-- What evaluation answers when a rule that the prover proves, not the
types, does not hold: `remainder(a, b)` with `b <= 0`, `toInt` of a text
that is not a whole number, what a `none` holds, or what a choice holds as
a case it does not hold. Well-typed, so not `stuck`; the facts of the path
(`if`, `is none`, `when`) and the prover rule these out (`E0311`,
VERIFICATION.md §7). -/
def unproved : Failure := ⟨"Unproved", [], []⟩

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

/-- How a value is written inside a text (SPEC §7.30.3): a text as itself,
an `Int` in decimal with `-` below zero (`Entia.Text.decimal`), a `Bool` as
`true` or `false`. Any other value has no text here. -/
def partText : Value → Option (List Char)
  | .text s => some s.toList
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

mutual
/-- The value of an expression. `call` runs a function of the program on
its arguments; `params` and `lets` are the values in scope. -/
def eval (call : Nat → List Value → Except Failure Value) (params lets : List Value) :
    Expr → Except Failure Value
  | .bool b => .ok (.bool b)
  | .int n => .ok (.int n)
  | .text s => .ok (.text s)
  | .dec digits => .ok (.dec digits)
  | .none => .ok .none
  | .some e => do return .some (← eval call params lets e)
  | .list items => do return .list (← evalAll call params lets items)
  | .record name fields => do return .record name (← evalAll call params lets fields)
  | .withFields base fields => do
    match ← eval call params lets base with
    | .record name old =>
      return .record name (replaceFields old (← evalFields call params lets fields))
    | _ => .error stuck
  | .shape of name fields => do
    match ← eval call params lets of with
    | .record _ own =>
      match pickFields own fields with
      | .some picked => return .record name picked
      | .none => .error stuck
    | _ => .error stuck
  | .field of field => do
    match ← eval call params lets of with
    | .record _ fields =>
      match fields[field]? with
      | .some v => return v
      | .none => .error stuck
    -- A field of an entity (SPEC §7.45.8).
    | .entity _ fields _ =>
      match fields[field]? with
      | .some v => return v
      | .none => .error stuck
    | _ => .error stuck
  | .param p =>
    match params[p]? with
    | .some v => .ok v
    | .none => .error stuck
  | .letVal k =>
    match lets[k]? with
    | .some v => .ok v
    | .none => .error stuck
  | .call function args => do call function (← evalAll call params lets args)
  | .neg dec of => do
    match dec, ← eval call params lets of with
    | false, .int n => return .int (← checked (-n))
    | true, .dec a => return .dec (← decNeg a)
    | _, _ => .error stuck
  | .arith op dec left right => do
    let l ← eval call params lets left
    let r ← eval call params lets right
    match dec, l, r with
    | false, .int a, .int b => return .int (← intArith op a b)
    | true, .dec a, .dec b => return .dec (← decArith op a b)
    | _, _, _ => .error stuck
  | .order op dec left right => do
    let l ← eval call params lets left
    let r ← eval call params lets right
    match dec, l, r with
    | false, .int a, .int b => return .bool (op.holds a b)
    | true, .dec a, .dec b => return .bool (← decOrder op a b)
    | _, _, _ => .error stuck
  | .equal left right => do
    let l ← eval call params lets left
    let r ← eval call params lets right
    return .bool (Value.eq l r)
  | .not e => do
    match ← eval call params lets e with
    | .bool b => return .bool (!b)
    | _ => .error stuck
  | .length e => do
    match ← eval call params lets e with
    | .text s => return .int s.length
    | _ => .error stuck
  | .trim e => do
    match ← eval call params lets e with
    | .text s => return .text (String.mk (Entia.Text.trim s.toList))
    | _ => .error stuck
  | .count e => do
    match ← eval call params lets e with
    | .list vs => return .int vs.length
    | _ => .error stuck
  | .itemAt e position => do
    let l ← eval call params lets e
    let p ← eval call params lets position
    match l, p with
    | .list vs, .int n =>
      if 1 ≤ n then
        match vs[(n - 1).toNat]? with
        | .some v => return v
        | .none => .error unproved
      else .error unproved
    | _, _ => .error stuck
  | .append e item => do
    let l ← eval call params lets e
    let v ← eval call params lets item
    match l with
    | .list vs => return .list (vs ++ [v])
    | _ => .error stuck
  | .remainder left right => do
    let l ← eval call params lets left
    let r ← eval call params lets right
    match l, r with
    | .int a, .int b => if 0 < b then return .int (remainder a b) else .error unproved
    | _, _ => .error stuck
  | .isInt e => do
    match ← eval call params lets e with
    | .text s => return .bool (Entia.Text.isInt s.toList)
    | _ => .error stuck
  | .toInt e => do
    match ← eval call params lets e with
    | .text s =>
      match Entia.Text.readInt s.toList with
      | .some n => return .int n
      | .none => .error unproved
    | _ => .error stuck
  | .isNone e => do
    match ← eval call params lets e with
    | .none => return .bool true
    | .some _ => return .bool false
    | _ => .error stuck
  | .held e => do
    match ← eval call params lets e with
    | .some v => return v
    | .none => .error unproved
    | _ => .error stuck
  | .orElse keep e d => do
    match ← eval call params lets e with
    | .some v => return (if keep then .some v else v)
    | .none => eval call params lets d
    | _ => .error stuck
  | .inCase index name e => do return .case name index (← eval call params lets e)
  | .isCase index e => do
    match ← eval call params lets e with
    | .case _ i _ => return .bool (i == index)
    | _ => .error stuck
  | .caseOf index e => do
    match ← eval call params lets e with
    | .case _ i v => if i == index then return v else .error unproved
    | _ => .error stuck
  | .join parts => do
    match joinTexts (← evalAll call params lets parts) with
    | .some cs => return .text (String.mk cs)
    | .none => .error stuck
  | .entityState e d => do
    let v ← eval call params lets e
    return .int (stateOf v.toEnt.dims d)
  | .entityWith e fs => do
    let v ← eval call params lets e
    let cs ← evalFields call params lets fs
    let ent := v.toEnt
    return Ent.toValue { ent with fields := replaceFields ent.fields cs }
  | .entityMove e d t => do
    let v ← eval call params lets e
    let ent := v.toEnt
    return Ent.toValue { ent with dims := ent.dims.set d (t, []) }
  | .listFind e f key => do
    let l ← eval call params lets e
    let k ← eval call params lets key
    return .int (match findIdx (fun v => (v.toEnt.fields.getD f .none).eq k) l.items with
      | .some i => (i + 1 : Nat)
      | .none => 0)
  | .listUpdate e position item => do
    let l ← eval call params lets e
    match ← eval call params lets position with
    | .int n =>
      let i := n.toNat - 1
      let v ← eval call (l.items.getD i .none :: params) lets item
      return .list (l.items.set i v)
    | _ => .error stuck
  | .listRemoveAt e position => do
    let l ← eval call params lets e
    match ← eval call params lets position with
    | .int n => return .list (l.items.eraseIdx (n.toNat - 1))
    | _ => .error stuck
  | .listMap e item => do
    let l ← eval call params lets e
    return .list (← l.items.mapM fun v => eval call (v :: params) lets item)
  | .choose c thn els => do
    match ← eval call params lets c with
    | .bool true => eval call params lets thn
    | .bool false => eval call params lets els
    | _ => .error stuck
  -- The right side is not evaluated when the left side decides.
  | .and left right => do
    match ← eval call params lets left with
    | .bool false => return .bool false
    | .bool true =>
      match ← eval call params lets right with
      | .bool b => return .bool b
      | _ => .error stuck
    | _ => .error stuck
  | .or left right => do
    match ← eval call params lets left with
    | .bool true => return .bool true
    | .bool false =>
      match ← eval call params lets right with
      | .bool b => return .bool b
      | _ => .error stuck
    | _ => .error stuck
  | .implies left right => do
    match ← eval call params lets left with
    | .bool false => return .bool true
    | .bool true =>
      match ← eval call params lets right with
      | .bool b => return .bool b
      | _ => .error stuck
    | _ => .error stuck

def evalAll (call : Nat → List Value → Except Failure Value) (params lets : List Value) :
    List Expr → Except Failure (List Value)
  | [] => .ok []
  | e :: rest => do
    let v ← eval call params lets e
    return v :: (← evalAll call params lets rest)

def evalFields (call : Nat → List Value → Except Failure Value) (params lets : List Value) :
    List (Nat × Expr) → Except Failure (List (Nat × Value))
  | [] => .ok []
  | (i, e) :: rest => do
    let v ← eval call params lets e
    return (i, v) :: (← evalFields call params lets rest)
end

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
def iterate (round : List Value → Int → Except Failure Flow) :
    Nat → Int → List Value → Except Failure Flow
  | 0, _, lets => .ok (.next lets)
  | n + 1, i, lets => do
    match ← round lets i with
    | .returned v => return .returned v
    | .next lets => iterate round n (i + 1) lets

/-- Runs a block. -/
def evalBlock (call : Nat → List Value → Except Failure Value) (params : List Value) :
    List Value → Block → Except Failure Flow
  | lets, .done => .ok (.next lets)
  | lets, .ret e => do return .returned (← eval call params lets e)
  -- Operations of effects are not in a function's body (SPEC §7.26.4).
  | _, .write _ _ => .error stuck
  | _, .ask _ _ _ => .error stuck
  | _, .deferWrite _ _ => .error stuck
  | _, .stop => .error stuck
  | lets, .letS k e rest => do
    let v ← eval call params lets e
    evalBlock call params (setSlot lets k v) rest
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
    | _ => .error stuck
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
    | _, _ => .error stuck

def runBody (call : Nat → List Value → Except Failure Value) (f : RFunction)
    (args : List Value) : Except Failure Value := do
  match ← evalBlock call args [] f.body with
  | .returned v => .ok v
  | .next _ => .error stuck

/-- How deep calls may nest (SPEC §12.8). -/
def callDepth : Nat := 1000

/-- Function `i` on its arguments, with calls nested at most `depth` deep:
deeper is the failure `TooDeep`. -/
def callFn (fns : List RFunction) : Nat → Nat → List Value → Except Failure Value
  | 0, _, _ => .error tooDeep
  | depth + 1, i, args =>
    match fns[i]? with
    | .some f => runBody (callFn fns depth) f args
    | .none => .error stuck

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

/-! ## What is proved -/

/-- Arithmetic on `Int` that succeeds gives the integer result, in range. -/
theorem arith_exact (op : ArithOp) (a b r : Int) :
    intArith op a b = .ok r ↔ r = op.apply a b ∧ inRange r = true := by
  unfold intArith checked
  by_cases h : inRange (op.apply a b) = true
  · simp only [h, if_true, Except.ok.injEq]
    constructor
    · intro e; subst e; exact ⟨rfl, h⟩
    · intro ⟨e, _⟩; exact e.symm
  · simp only [h]
    constructor
    · intro e; cases e
    · intro ⟨e, hr⟩; subst e; exact absurd hr h

/-- Arithmetic on `Int` fails exactly when the integer result is out of
range, and then with `Overflow`. -/
theorem arith_overflow (op : ArithOp) (a b : Int) :
    intArith op a b = .error overflow ↔ inRange (op.apply a b) = false := by
  unfold intArith checked
  by_cases h : inRange (op.apply a b) = true
  · simp [h]
  · simp [h]

/-- After `a with { f := v }`, `.f` reads `v`. -/
theorem with_same (fields : List Value) (i : Nat) (v : Value) (h : i < fields.length) :
    (replaceFields fields [(i, v)])[i]? = some v := by
  simp [replaceFields, h]

/-- After `a with { f := v }`, every other field reads as in `a`. -/
theorem with_other (fields : List Value) (i j : Nat) (v : Value) (h : i ≠ j) :
    (replaceFields fields [(i, v)])[j]? = fields[j]? := by
  simp [replaceFields, List.getElem?_set_ne h]

/-- `with` keeps the number of fields. -/
theorem with_length (fields : List Value) (changes : List (Nat × Value)) :
    (replaceFields fields changes).length = fields.length := by
  induction changes generalizing fields with
  | nil => rfl
  | cons c rest ih => obtain ⟨i, v⟩ := c; simp [replaceFields, ih]

/-- A function that takes a shape reads, in field `k` of the shape, the
field of the argument that the shape names there. -/
theorem shape_field (fields picked : List Value) (indices : List Nat) (k : Nat)
    (h : pickFields fields indices = some picked) (hk : k < indices.length) :
    picked[k]? = fields[indices[k]]? := by
  induction indices generalizing picked k with
  | nil => cases hk
  | cons i rest ih =>
    unfold pickFields at h
    split at h
    · rename_i v vs hv hrest
      cases h
      cases k with
      | zero => simp [hv]
      | succ k => simpa using ih vs k hrest (by simpa using hk)
    · cases h

/-- A shape has as many fields as it names. -/
theorem shape_length (fields picked : List Value) (indices : List Nat)
    (h : pickFields fields indices = some picked) : picked.length = indices.length := by
  induction indices generalizing picked with
  | nil => cases h; rfl
  | cons i rest ih =>
    unfold pickFields at h
    split at h
    · rename_i v vs hv hrest
      cases h
      simp [ih vs hrest]
    · cases h

/-- `and`, `or` and `implies` do not evaluate their right side when the
left side decides: whatever it is, also a failure, the result stands. -/
theorem and_short (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (left right : Expr) (h : eval call params lets left = .ok (.bool false)) :
    eval call params lets (.and left right) = .ok (.bool false) := by
  simp [eval, h, bind, Except.bind, pure, Except.pure]

theorem or_short (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (left right : Expr) (h : eval call params lets left = .ok (.bool true)) :
    eval call params lets (.or left right) = .ok (.bool true) := by
  simp [eval, h, bind, Except.bind, pure, Except.pure]

theorem implies_short (call : Nat → List Value → Except Failure Value)
    (params lets : List Value) (left right : Expr)
    (h : eval call params lets left = .ok (.bool false)) :
    eval call params lets (.implies left right) = .ok (.bool true) := by
  simp [eval, h, bind, Except.bind, pure, Except.pure]

/-- An `if` whose condition is true runs its first block, and when that
block returns, so does the `if`: what follows is not run. -/
theorem if_true (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (c : Expr) (thn els rest : Block) (v : Value)
    (hc : eval call params lets c = .ok (.bool true))
    (ht : evalBlock call params lets thn = .ok (.returned v)) :
    evalBlock call params lets (.ifS c thn els rest) = .ok (.returned v) := by
  simp [evalBlock, hc, ht, bind, Except.bind, pure, Except.pure]

/-- An `if` whose condition is false runs its `else` block, and when that
block returns, so does the `if`. -/
theorem if_false (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (c : Expr) (thn els rest : Block) (v : Value)
    (hc : eval call params lets c = .ok (.bool false))
    (he : evalBlock call params lets els = .ok (.returned v)) :
    evalBlock call params lets (.ifS c thn els rest) = .ok (.returned v) := by
  simp [evalBlock, hc, he, bind, Except.bind, pure, Except.pure]

/-- An `if` without `else` whose condition is false goes on with what
follows it, the let slots unchanged. -/
theorem if_skipped (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (c : Expr) (thn rest : Block)
    (hc : eval call params lets c = .ok (.bool false)) :
    evalBlock call params lets (.ifS c thn .done rest) = evalBlock call params lets rest := by
  simp [evalBlock, hc, bind, Except.bind]

/-- A block that does not return hands its let slots, so also what it
assigned, to what follows the `if`. -/
theorem if_falls_through (call : Nat → List Value → Except Failure Value)
    (params lets after : List Value) (c : Expr) (thn els rest : Block)
    (hc : eval call params lets c = .ok (.bool true))
    (ht : evalBlock call params lets thn = .ok (.next after)) :
    evalBlock call params lets (.ifS c thn els rest) = evalBlock call params after rest := by
  simp [evalBlock, hc, ht, bind, Except.bind]

/-- A loop whose last number is below its first runs no round. -/
theorem loop_empty (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (k : Nat) (a b : Expr) (body rest : Block) (x y : Int)
    (ha : eval call params lets a = .ok (.int x)) (hb : eval call params lets b = .ok (.int y))
    (h : y < x) :
    evalBlock call params lets (.loop k a b body rest) = evalBlock call params lets rest := by
  have : (y - x + 1).toNat = 0 := by omega
  simp [evalBlock, ha, hb, this, iterate, bind, Except.bind]

/-- A round that does not return is followed by the next round, with the
next integer and the let slots the round left. -/
theorem loop_round (round : List Value → Int → Except Failure Flow) (n : Nat) (i : Int)
    (lets after : List Value) (h : round lets i = .ok (.next after)) :
    iterate round (n + 1) i lets = iterate round n (i + 1) after := by
  simp [iterate, h, bind, Except.bind]

/-- A round that returns ends the loop with that value. -/
theorem loop_returns (round : List Value → Int → Except Failure Flow) (n : Nat) (i : Int)
    (lets : List Value) (v : Value) (h : round lets i = .ok (.returned v)) :
    iterate round (n + 1) i lets = .ok (.returned v) := by
  simp [iterate, h, bind, Except.bind, pure, Except.pure]

/-- A let is read back from its slot. -/
theorem slot_read (lets : List Value) (k : Nat) (v : Value) : (setSlot lets k v)[k]? = some v := by
  unfold setSlot
  split
  · rename_i h; simp [h]
  · rename_i h
    have : lets.length ≤ k := Nat.le_of_not_lt h
    simp [List.getElem?_append, this]

/-- `remainder(a, b)` for `b > 0` is the `r` with `0 <= r < b` such that
`a - r` is a multiple of `b` (SPEC §7.26.7): it is between 0 and `b`, ... -/
theorem remainder_bounds (a b : Int) (hb : 0 < b) :
    0 ≤ remainder a b ∧ remainder a b < b :=
  ⟨Int.emod_nonneg a (by omega), Int.emod_lt_of_pos a hb⟩

/-- ... `a - remainder(a, b)` is a multiple of `b`, ... -/
theorem remainder_dvd (a b : Int) : b ∣ a - remainder a b := by
  unfold remainder
  exact ⟨a / b, by rw [Int.emod_def]; omega⟩

/-- ... and it is the only such number. -/
theorem remainder_unique (a b r : Int) (h0 : 0 ≤ r) (hb : r < b) (hd : b ∣ a - r) :
    r = remainder a b := by
  obtain ⟨q, hq⟩ := hd
  unfold remainder
  have : a = r + b * q := by omega
  rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 hb]

/-- So `remainder` never leaves the range of `Int` for a divisor in it: it
never fails with `Overflow`. -/
theorem remainder_inRange (a b : Int) (hb : 0 < b) (hr : inRange b = true) :
    inRange (remainder a b) = true := by
  have := remainder_bounds a b hb
  simp [inRange] at hr ⊢
  omega

/-- `is none` of an option that holds a value is false, and `held` gives
that value (SPEC §7.27.4): after the test, the name is what it holds. -/
theorem isNone_some (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (e : Expr) (v : Value) (h : eval call params lets e = .ok (.some v)) :
    eval call params lets (.isNone e) = .ok (.bool false) ∧
      eval call params lets (.held e) = .ok v := by
  simp [eval, h, bind, Except.bind, pure, Except.pure]

/-- A case where its choice is expected becomes the choice holding it, and
a `when` (`CaseOf`) reads it back (SPEC §7.29.4, §7.29.5). -/
theorem caseOf_case (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (e : Expr) (i : Nat) (name : Name) (v : Value) (h : eval call params lets e = .ok v) :
    eval call params lets (.caseOf i (.inCase i name e)) = .ok v := by
  simp [eval, h, bind, Except.bind, pure, Except.pure]

theorem isNone_none (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (e : Expr) (h : eval call params lets e = .ok .none) :
    eval call params lets (.isNone e) = .ok (.bool true) := by
  simp [eval, h, bind, Except.bind, pure, Except.pure]

/-- `toInt` of a text that `isInt` holds of gives the number the text
says, so a call the prover allowed (its `requires`) never gets stuck. -/
theorem toInt_guarded (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (e : Expr) (s : String) (h : eval call params lets e = .ok (.text s))
    (hi : eval call params lets (.isInt e) = .ok (.bool true)) :
    eval call params lets (.toInt e) = .ok (.int (Entia.Text.toInt s.toList)) := by
  simp [eval, h, bind, Except.bind, pure, Except.pure] at hi ⊢
  rw [Entia.Text.toInt_of_isInt _ hi]

/-- A name of type `Int` inside a text is written in decimal (SPEC
§7.30.3), the text that `toInt` reads back as the same number
(`Entia.Text.readInt_decimal`). -/
theorem join_int (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (e : Expr) (n : Int) (h : eval call params lets e = .ok (.int n)) :
    eval call params lets (.join [e]) = .ok (.text (String.mk (Entia.Text.decimal n))) := by
  simp [eval, evalAll, h, joinTexts, partText, bind, Except.bind, pure, Except.pure]

/-- The parts of a text with names inside, one after the other (SPEC
§7.30.3): the sentence of examples/guess. -/
theorem join_guesses (call : Nat → List Value → Except Failure Value) (lets : List Value) :
    eval call [.int 7, .bool false] lets
        (.join [.text "It took ", .param 0, .text " guesses, ", .param 1, .text "."]) =
      .ok (.text "It took 7 guesses, false.") := by
  simp only [eval, evalAll, joinTexts, partText, bind, Except.bind, pure, Except.pure,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  rfl

/-- A call nested deeper than the depth allowed fails with `TooDeep`. -/
theorem call_too_deep (fns : List RFunction) (i : Nat) (args : List Value) :
    callFn fns 0 i args = .error tooDeep := rfl


/-! ## Choices (SPEC §7.29) -/

/-- Running `a`, then `rest` when `a` did not return. -/
def seqRun (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (a rest : Block) : Except Failure Flow := do
  match ← evalBlock call params lets a with
  | .returned v => return .returned v
  | .next lets => evalBlock call params lets rest

theorem seqRun_done (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (a rest : Block) :
    (do
      match ← seqRun call params lets a .done with
      | .returned v => return .returned v
      | .next lets => evalBlock call params lets rest : Except Failure Flow) =
      seqRun call params lets a rest := by
  unfold seqRun
  cases h : evalBlock call params lets a with
  | error f => simp [bind, Except.bind]
  | ok flow =>
    cases flow <;> simp [bind, Except.bind, pure, Except.pure, evalBlock]

theorem matchS_go (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (e : Expr) (name : Name) (v : Value) :
    ∀ (arms : List Block) (i j : Nat) (rest : Block),
      eval call params lets e = .ok (.case name (i + j) v) → (hj : j < arms.length) →
      evalBlock call params lets (matchS.go e i arms rest) =
        seqRun call params lets (arms[j]'hj) rest := by
  intro arms
  induction arms with
  | nil => intro i j rest _ hj; simp at hj
  | cons a more ih =>
    intro i j rest h hj
    cases more with
    | nil =>
      have : j = 0 := by simp at hj; omega
      subst this
      simp [matchS.go, evalBlock, eval, seqRun, bind, Except.bind, pure, Except.pure]
    | cons b more' =>
      cases j with
      | zero =>
        simp [matchS.go, evalBlock, eval, h, seqRun, bind, Except.bind, pure, Except.pure]
      | succ j =>
        have h' : eval call params lets e = .ok (.case name ((i + 1) + j) v) := by
          rw [h]; congr 2; omega
        have hj' : j < (b :: more').length := by simp at hj ⊢; omega
        have step := ih (i + 1) j .done h' hj'
        have hne : (i + (j + 1) == i) = false := by simp
        simp only [matchS.go, evalBlock]
        simp only [eval, h, bind, Except.bind, pure, Except.pure, hne]
        rw [← seqRun_done]
        simp only [bind, Except.bind, pure, Except.pure] at step ⊢
        rw [step]
        rfl

/-- **Exhaustive match** (SPEC §7.29.5): on a choice that holds its case
`k`, `Match` runs the block of case `k` and then what follows it. The
checker gives one block per case, so `k` is below their number. -/
theorem match_case (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (e : Expr) (arms : List Block) (rest : Block) (name : Name) (k : Nat) (v : Value)
    (h : eval call params lets e = .ok (.case name k v)) (hk : k < arms.length) :
    evalBlock call params lets (matchS e arms rest) = seqRun call params lets (arms[k]'hk) rest :=
  matchS_go call params lets e name v arms 0 k rest (by rw [h, Nat.zero_add]) hk

end Entia.Run
