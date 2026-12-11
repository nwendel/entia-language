/-!
# Entia Core IR v1 — syntax (aggregates fragment)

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
  | aggregateRef (name : Name)
  /-- A choice (SPEC.md §7.29): one of its cases. -/
  | choice (name : Name)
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

/-- A state dimension. Its head state is the default start state (SPEC §7.1).
Nonemptiness is required by `AggregateDecl.Wf`, which every theorem assumes. -/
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

/-- One dimension an action moves: `dim: sources -> target` (SPEC §7.12.3). -/
structure Move where
  dim : Nat
  sources : List Nat
  target : Nat
  deriving Repr, DecidableEq

/-- A change action (`delete = false`) or a delete action (SPEC §7.12).
A missing `when` is `lit true`. Field edits are not part of Core v1. -/
structure Action where
  name : Name := ""
  delete : Bool := false
  moves : List Move := []
  guard : TagExpr := .lit true
  deriving Repr, DecidableEq

/-- A `new` action: the start state it creates, one tag per dimension (§7.12.4). -/
structure Create where
  name : Name := ""
  start : List Nat
  deriving Repr, DecidableEq

structure Invariant where
  name : Name
  expr : TagExpr
  deriving Repr

structure AggregateDecl where
  name : Name
  fields : List Field := []
  dims : List Dimension
  creates : List Create := []
  actions : List Action := []
  invariants : List Invariant := []
  deriving Repr

structure Program where
  values : List ValueDecl
  aggregates : List AggregateDecl
  deriving Repr

end Entia.Core
