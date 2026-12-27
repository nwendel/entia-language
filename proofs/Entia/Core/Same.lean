import Entia.Core.Types

/-!
# Equal functions read the same values (SPEC.md §7.50.8, §7.30.5, G15)

`12.50 = 12.5` is true and their texts differ, so equal values may give a
function different results. What a `lambda` read is compared by its digits
(`Value.eqBy true`). This file proves that two values of one type that are equal
so are the same value, digits and all (`eqBy_digits_same`), and so that two equal
functions made by a `lambda` are of the same `lambda` and read the same values
(`equal_lambdas_same`). The proofs rest on this when they take the results of
equal functions, given the same arguments, for equal.

`unnamed` leaves out the names of cases, which a value carries for JSON only:
the type says which case the index is.
-/

namespace Entia.Types
open Entia.Core Entia.Run

mutual
/-- The value without the names of the cases in it. -/
def unnamed : Value → Value
  | .some v => .some (unnamed v)
  | .list vs => .list (unnamedAll vs)
  | .record n vs => .record n (unnamedAll vs)
  | .case _ i v => .case "" i (unnamed v)
  | v => v

def unnamedAll : List Value → List Value
  | [] => []
  | v :: vs => unnamed v :: unnamedAll vs
end

mutual
/-- Two values of one type that are equal by their digits are the same. -/
theorem eqBy_digits_same {env : Env} : ∀ {t : Ty} {a b : Value}, HasTy env a t → HasTy env b t →
    Value.eqBy true a b = true → unnamed a = unnamed b
  | _, _, _, .bool _, .bool _, h => by simp [Value.eqBy] at h; rw [h]
  | _, _, _, .int _, .int _, h => by simp [Value.eqBy] at h; rw [h]
  | _, _, _, .text _, .text _, h => by simp [Value.eqBy] at h; rw [h]
  | _, _, _, .date _, .date _, h => by simp [Value.eqBy] at h; rw [h]
  | _, _, _, .instant _, .instant _, h => by simp [Value.eqBy] at h; rw [h]
  | _, _, _, .dec _, .dec _, h => by simp [Value.eqBy] at h; rw [h]
  | _, _, _, .none _, .none _, _ => rfl
  | _, _, _, .none _, .some _, h => by simp [Value.eqBy] at h
  | _, _, _, .some _, .none _, h => by simp [Value.eqBy] at h
  | _, _, _, .some ha, .some hb, h => by
    simp only [Value.eqBy] at h
    simp only [unnamed, eqBy_digits_same ha hb h]
  | _, _, _, .list ha, .list hb, h => by
    simp only [Value.eqBy] at h
    simp only [unnamed, eqAll_digits_same ha hb h]
  | _, _, _, .record hn ha, .record hm hb, h => by
    simp only [Value.eqBy] at h
    have ht := Option.some.inj (hn.symm.trans hm)
    subst ht
    simp only [unnamed, eqAlls_digits_same ha hb h]
  | _, _, _, .entity .., .entity .., h => by simp [Value.eqBy] at h
  | _, _, _, .case hc hi ha, .case hd hj hb, h => by
    simp only [Value.eqBy, Bool.and_eq_true, beq_iff_eq, Bool.true_or] at h
    obtain ⟨hij, h⟩ := h
    subst hij
    have hs := Option.some.inj (hc.symm.trans hd)
    subst hs
    have ht := Option.some.inj (hi.symm.trans hj)
    subst ht
    simp only [unnamed, eqBy_digits_same ha hb h]

theorem eqAll_digits_same {env : Env} : ∀ {t : Ty} {as bs : List Value}, HasTyAll env as t →
    HasTyAll env bs t → Value.eqAll true as bs = true → unnamedAll as = unnamedAll bs
  | _, _, _, .nil _, .nil _, _ => rfl
  | _, _, _, .nil _, .cons _ _, h => by simp [Value.eqAll] at h
  | _, _, _, .cons _ _, .nil _, h => by simp [Value.eqAll] at h
  | _, _, _, .cons ha has, .cons hb hbs, h => by
    simp only [Value.eqAll, Bool.and_eq_true] at h
    simp only [unnamedAll, eqBy_digits_same ha hb h.1, eqAll_digits_same has hbs h.2]

theorem eqAlls_digits_same {env : Env} : ∀ {ts : List Ty} {as bs : List Value}, HasTys env as ts →
    HasTys env bs ts → Value.eqAll true as bs = true → unnamedAll as = unnamedAll bs
  | _, _, _, .nil, .nil, _ => rfl
  | _, _, _, .cons ha has, .cons hb hbs, h => by
    simp only [Value.eqAll, Bool.and_eq_true] at h
    simp only [unnamedAll, eqBy_digits_same ha hb h.1, eqAlls_digits_same has hbs h.2]
end

/-- Two functions made by a `lambda` that `=` finds equal (§7.50.8) are of the
same `lambda` and read the same values, digits and all. -/
theorem equal_lambdas_same {env : Env} {c n m : Name} {i j : Nat} {a b : Value}
    (hn : isLambda n = true) (ha : HasTy env (.case n i a) (.choice c))
    (hb : HasTy env (.case m j b) (.choice c)) (h : Value.eq (.case n i a) (.case m j b) = true) :
    unnamed (.case n i a) = unnamed (.case m j b) := by
  apply eqBy_digits_same ha hb
  simpa only [Value.eq, Value.eqBy, hn, Bool.or_true, Bool.true_or] using h

end Entia.Types
