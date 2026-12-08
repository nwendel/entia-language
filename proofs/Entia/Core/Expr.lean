import Entia.Core.Run

/-!
# Expressions and functions: the reference evaluator (SPEC.md §7.17, §11.3, §12.8, X1)

The expressions of the run form (SPEC.md §11.3) and what they mean
(§12.8). This is the second implementation of running a function: the code
generator (`crates/entia_codegen`, WebAssembly) is compared with it on every
function of the conformance suite and on random expressions.

TRUSTED DEFINITIONS: `Expr`, `RFunction`, `inRange`, `intArith`, `decUnits`,
`decScale`, `decMake`, `decArith`, `decNeg`, `decOrder`, `replaceFields`,
`pickFields`,
`eval`, `evalLets`, `runBody`, `callFn` and `runFunction`. They are the
meaning of §12.8; review them like spec text.

An expression the checker accepted never reaches `stuck`: that needs the
typing rules of §7.17.5 in Lean and is not stated yet (PLAN.md X1). `stuck`
is also the answer when the depth allowed for calls runs out, which it does
not for functions without call cycles (§7.17.4) at the depth `runFunction`
gives.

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
  | and (left right : Expr)
  | or (left right : Expr)
  | implies (left right : Expr)
  deriving Repr, Inhabited

/-- A function (SPEC §7.17): `lets[k]` may use the parameters and the lets
before it. -/
structure RFunction where
  name : Name
  lets : List Expr
  body : Expr
  deriving Repr, Inhabited

/-! ## Numbers (SPEC §12.8) -/

def overflow : Failure := ⟨"Overflow", []⟩

/-- What evaluation answers on an expression the checker would not accept. -/
def stuck : Failure := ⟨"Stuck", []⟩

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

/-- The lets of a function, in order: each may use the ones before it. -/
def evalLets (call : Nat → List Value → Except Failure Value) (params : List Value) :
    List Value → List Expr → Except Failure (List Value)
  | done, [] => .ok done
  | done, e :: rest => do
    let v ← eval call params done e
    evalLets call params (done ++ [v]) rest

def runBody (call : Nat → List Value → Except Failure Value) (f : RFunction)
    (args : List Value) : Except Failure Value := do
  let lets ← evalLets call args [] f.lets
  eval call args lets f.body

/-- Function `i` on its arguments, with calls nested at most `depth` deep. -/
def callFn (fns : List RFunction) : Nat → Nat → List Value → Except Failure Value
  | 0, _, _ => .error stuck
  | depth + 1, i, args =>
    match fns[i]? with
    | .some f => runBody (callFn fns depth) f args
    | .none => .error stuck

/-- Running a function without parameters (SPEC §12.8). Without call cycles
(§7.17.4) a chain of calls is at most as long as the program has functions. -/
def runFunction (fns : List RFunction) (i : Nat) : Except Failure Value :=
  callFn fns (fns.length + 1) i []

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

end Entia.Run
