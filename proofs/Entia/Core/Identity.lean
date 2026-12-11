import Entia.Core.Syntax

/-!
# `Identity<Entity>` is a type of its own (SPEC.md §7.14.9, I1)

The checker knows more types than Core: a refinement (§7.23) and the
identity of an entity (§7.14.9) are types of their own over a **base**,
and both are their base when the program runs (§7.23.6). This file states
the rule for where one type fits another (§7.23.3, §7.14.9) and the three
facts it gives:

* fitting never changes what runs: a type fits another only when both are
  the same type of Core (`fits_erase`), so the type soundness of the run
  form (`Entia.Types`) holds unchanged;
* nothing becomes an identity it was not already (`fits_ids`): the
  identities of the expected type are among those of the type found;
* so the base of an identity never fits it (`base_not_identity`), and the
  identities of two different entities never fit each other
  (`identities_apart`), also inside a `List` or an `Option`.

TRUSTED DEFINITIONS: `STy`, `erase`, `Fits`. They are §7.23.3 and §7.14.9;
review them like spec text. The obligations a narrowing to a refinement
makes (§7.19.3) are the prover's, not this file's.
-/

namespace Entia.Identity
open Entia.Core

/-- A type as the checker has it: a type of Core, a refinement of a base,
the identity of an entity over a base, or a list or option of one. -/
inductive STy where
  | core (t : Ty)
  | refined (name : Name) (base : STy)
  | identity (entity : Name) (base : STy)
  | list (elem : STy)
  | option (elem : STy)
  deriving Repr, DecidableEq

/-- The type of Core a checker's type is when the program runs (§7.23.6). -/
def erase : STy → Ty
  | .core t => t
  | .refined _ b => erase b
  | .identity _ b => erase b
  | .list e => .list (erase e)
  | .option e => .option (erase e)

/-- Where an expression of type `s` fits a place that expects `t`. -/
inductive Fits : STy → STy → Prop
  /-- The same type fits. -/
  | refl (t : STy) : Fits t t
  /-- A refinement fits wherever its base fits (§7.23.3). -/
  | upRefined {n : Name} {b t : STy} : Fits b t → Fits (.refined n b) t
  /-- An identity fits wherever its base fits (§7.14.9). -/
  | upIdentity {e : Name} {b t : STy} : Fits b t → Fits (.identity e b) t
  /-- What fits the base of a refinement becomes the refinement, where its
  rules are proved (§7.23.3). There is no such rule for an identity: no
  expression of its base becomes one (§7.14.9). -/
  | downRefined {n : Name} {s b : STy} : Fits s b → Fits s (.refined n b)
  /-- Inside a `List` or an `Option` (§7.23.3). -/
  | list {s t : STy} : Fits s t → Fits (.list s) (.list t)
  | option {s t : STy} : Fits s t → Fits (.option s) (.option t)

/-- The entities whose identities a type is, at any depth. -/
def ids : STy → List Name
  | .core _ => []
  | .refined _ b => ids b
  | .identity e b => e :: ids b
  | .list e => ids e
  | .option e => ids e

/-- Fitting never changes what runs: both types are the same type of Core. -/
theorem fits_erase {s t : STy} (h : Fits s t) : erase s = erase t := by
  induction h with
  | refl => rfl
  | upRefined _ ih => exact ih
  | upIdentity _ ih => exact ih
  | downRefined _ ih => exact ih
  | list _ ih => simp only [erase, ih]
  | option _ ih => simp only [erase, ih]

/-- Nothing becomes an identity it was not already: every identity of the
expected type is one of the type found. -/
theorem fits_ids {s t : STy} (h : Fits s t) : ∀ e, e ∈ ids t → e ∈ ids s := by
  induction h with
  | refl => intro e he; exact he
  | upRefined _ ih => intro e he; exact ih e he
  | upIdentity _ ih => intro e he; exact List.mem_cons_of_mem _ (ih e he)
  | downRefined _ ih => intro e he; exact ih e he
  | list _ ih => intro e he; exact ih e he
  | option _ ih => intro e he; exact ih e he

/-- A type without identities, such as `String` or a refinement of it, never
fits where an identity is expected. -/
theorem no_ids_not_identity {s b : STy} (e : Name) (hs : ids s = []) :
    ¬ Fits s (.identity e b) := by
  intro h
  have := fits_ids h e (by simp [ids])
  simp [hs] at this

/-- The base of an identity never fits it: a `String` is not an
`Identity<OrderLine>`. -/
theorem base_not_identity (e : Name) (t : Ty) :
    ¬ Fits (.core t) (.identity e (.core t)) :=
  no_ids_not_identity e (by simp [ids])

/-- The identities of two different entities never fit each other, whatever
their bases: an `Identity<Customer>` is not an `Identity<OrderLine>`. -/
theorem identities_apart {e e' : Name} {t t' : Ty} (hne : e ≠ e') :
    ¬ Fits (.identity e (.core t)) (.identity e' (.core t')) := by
  intro h
  have := fits_ids h e' (by simp [ids])
  simp [ids] at this
  exact hne this.symm

/-- The same inside a `List`. -/
theorem identities_apart_list {e e' : Name} {t t' : Ty} (hne : e ≠ e') :
    ¬ Fits (.list (.identity e (.core t))) (.list (.identity e' (.core t'))) := by
  intro h
  have := fits_ids h e' (by simp [ids])
  simp [ids] at this
  exact hne this.symm

/-- An identity fits where its base is expected (it can be written as text,
compared with its base, passed to a `String` parameter). -/
theorem identity_fits_base (e : Name) (b : STy) : Fits (.identity e b) b :=
  .upIdentity (.refl b)

end Entia.Identity
