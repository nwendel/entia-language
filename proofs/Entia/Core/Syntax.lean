import Entia.Core.Name

/-!
# Types and declarations (SPEC.md §11)

TRUSTED DEFINITION: changes here need fresh-eyes review (PLAN.md working
rule 7).
-/

namespace Entia.Core

inductive Ty where
  | bool | int | decimal | string | date | instant
  | list (elem : Ty)
  | option (elem : Ty)
  | valueRef (name : Name)
  | entityRef (name : Name)
  /-- A choice (SPEC.md §7.29): one of its cases. -/
  | choice (name : Name)
  deriving Repr, DecidableEq, Inhabited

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

/-- A state dimension (SPEC §7.1). -/
structure Dimension where
  name : Name
  states : List State
  deriving Repr

end Entia.Core
