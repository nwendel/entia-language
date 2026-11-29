/-!
# Entia Core IR v0 — syntax (entities fragment)

Mirrors SPEC.md §11 exactly. TRUSTED DEFINITION: changes here need
fresh-eyes review (PLAN.md working rule 7).
-/

namespace Entia.Core

abbrev Name := String

inductive Ty where
  | bool | int | decimal | string | date | instant
  | list (elem : Ty)
  | option (elem : Ty)
  | valueRef (name : Name)
  | entityRef (name : Name)
  deriving Repr, DecidableEq

structure Field where
  name : Name
  ty : Ty
  deriving Repr, DecidableEq

structure ValueDecl where
  name : Name
  fields : List Field
  deriving Repr

structure State where
  name : Name
  fields : List Field := []
  deriving Repr

/-- A state dimension. Its head state is the initial state (SPEC §7.1).
Nonemptiness is required by `EntityDecl.Wf`, which every theorem assumes. -/
structure Dimension where
  name : Name
  states : List State
  deriving Repr

/-- Tag expressions over the abstract state (SPEC §7.7).
`implies a b` is elaborated to `or (not a) b`. -/
inductive TagExpr where
  | is (dim : Nat) (states : List Nat)
  | not (e : TagExpr)
  | and (a b : TagExpr)
  | or (a b : TagExpr)
  | lit (b : Bool)
  deriving Repr, DecidableEq

/-- `dim: sources -> target when guard` (SPEC §7.3). A missing `when` is `lit true`. -/
structure Transition where
  dim : Nat
  sources : List Nat
  target : Nat
  guard : TagExpr := .lit true
  deriving Repr, DecidableEq

structure Invariant where
  name : Name
  expr : TagExpr
  deriving Repr

structure EntityDecl where
  name : Name
  fields : List Field := []
  dims : List Dimension
  transitions : List Transition := []
  invariants : List Invariant := []
  deriving Repr

structure Program where
  values : List ValueDecl
  entities : List EntityDecl
  deriving Repr

end Entia.Core
