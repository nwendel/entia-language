import Entia.Core.Eval

/-!
# Expressions that do not read a parameter (SPEC.md §7.12.13)

`skips d e`: the expression `e` never reads parameter `d` (under
`listMap` and `listUpdate`, whose item is read with one more parameter in
front, the same parameter is `d + 1` there). Such an expression works out
the same whatever parameter `d` is (`eval_skip`).

The steps of an entity in a loop nested in another read a value of the
nested loop on the entity alone, when it does not read the outer entity
(`Entia.Verify.ECtx.eachExpr`).
-/

namespace Entia.Run
open Entia.Core

mutual
/-- Whether `e` never reads parameter `d`. -/
def Expr.skips (d : Nat) : Expr → Bool
  | .bool _ | .int _ | .text _ | .dec _ | .none | .letVal _ => true
  | .param p => p != d
  | .some e | .shape e _ _ | .field e _ | .neg _ e | .not e | .length e | .trim e
  | .count e | .isInt e | .toInt e | .isNone e | .held e | .inCase _ _ e | .isCase _ e
  | .caseOf _ e | .entityState e _ | .entityMove e _ _ => Expr.skips d e
  | .list es | .record _ es | .call _ es | .join es => Expr.skipsAll d es
  | .withFields e fs | .entityWith e fs => Expr.skips d e && Expr.skipsFields d fs
  | .arith _ _ a b | .order _ _ a b | .equal a b | .itemAt a b | .append a b | .and a b
  | .or a b | .implies a b | .remainder a b | .orElse _ a b | .listFind a _ b
  | .listRemoveAt a b => Expr.skips d a && Expr.skips d b
  | .listUpdate a b item => Expr.skips d a && Expr.skips d b && Expr.skips (d + 1) item
  | .listMap a item | .listAll a item => Expr.skips d a && Expr.skips (d + 1) item
  | .choose c a b => Expr.skips d c && Expr.skips d a && Expr.skips d b

def Expr.skipsAll (d : Nat) : List Expr → Bool
  | [] => true
  | e :: rest => Expr.skips d e && Expr.skipsAll d rest

def Expr.skipsFields (d : Nat) : List (Nat × Expr) → Bool
  | [] => true
  | (_, e) :: rest => Expr.skips d e && Expr.skipsFields d rest
end

/-- Parameters that agree everywhere but at `d`. -/
def AgreeBut (d : Nat) (P P' : List Value) : Prop := ∀ i, i ≠ d → P[i]? = P'[i]?

theorem AgreeBut.cons {d : Nat} {P P' : List Value} (h : AgreeBut d P P') (w : Value) :
    AgreeBut (d + 1) (w :: P) (w :: P') := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact h i (by omega)

variable (call : Nat → List Value → Except Failure Value)

theorem mapM_skip (f g : Value → Except Failure Value) (hfg : ∀ v, f v = g v) (ws : List Value) :
    ws.mapM f = ws.mapM g := by
  have : f = g := funext hfg
  rw [this]

mutual
theorem eval_skip (d : Nat) : ∀ (e : Expr) (P P' L : List Value), AgreeBut d P P' →
    e.skips d = true → eval call P L e = eval call P' L e
  | .bool _, _, _, _, _, _ => rfl
  | .int _, _, _, _, _, _ => rfl
  | .text _, _, _, _, _, _ => rfl
  | .dec _, _, _, _, _, _ => rfl
  | .none, _, _, _, _, _ => rfl
  | .letVal _, _, _, _, _, _ => by simp only [eval]
  | .param p, P, P', L, hP, h => by
    simp only [Expr.skips, bne_iff_ne, ne_eq] at h
    simp only [eval, hP p h]
  | .some a, P, P', L, hP, h => by
    simp only [Expr.skips] at h; simp only [eval, eval_skip d a P P' L hP h]
  | .shape a _ _, P, P', L, hP, h => by
    simp only [Expr.skips] at h; simp only [eval, eval_skip d a P P' L hP h]
  | .field a _, P, P', L, hP, h => by
    simp only [Expr.skips] at h; simp only [eval, eval_skip d a P P' L hP h]
  | .neg _ a, P, P', L, hP, h => by
    simp only [Expr.skips] at h; simp only [eval, eval_skip d a P P' L hP h]
  | .not a, P, P', L, hP, h => by
    simp only [Expr.skips] at h; simp only [eval, eval_skip d a P P' L hP h]
  | .length a, P, P', L, hP, h => by
    simp only [Expr.skips] at h; simp only [eval, eval_skip d a P P' L hP h]
  | .trim a, P, P', L, hP, h => by
    simp only [Expr.skips] at h; simp only [eval, eval_skip d a P P' L hP h]
  | .count a, P, P', L, hP, h => by
    simp only [Expr.skips] at h; simp only [eval, eval_skip d a P P' L hP h]
  | .isInt a, P, P', L, hP, h => by
    simp only [Expr.skips] at h; simp only [eval, eval_skip d a P P' L hP h]
  | .toInt a, P, P', L, hP, h => by
    simp only [Expr.skips] at h; simp only [eval, eval_skip d a P P' L hP h]
  | .isNone a, P, P', L, hP, h => by
    simp only [Expr.skips] at h; simp only [eval, eval_skip d a P P' L hP h]
  | .held a, P, P', L, hP, h => by
    simp only [Expr.skips] at h; simp only [eval, eval_skip d a P P' L hP h]
  | .inCase _ _ a, P, P', L, hP, h => by
    simp only [Expr.skips] at h; simp only [eval, eval_skip d a P P' L hP h]
  | .isCase _ a, P, P', L, hP, h => by
    simp only [Expr.skips] at h; simp only [eval, eval_skip d a P P' L hP h]
  | .caseOf _ a, P, P', L, hP, h => by
    simp only [Expr.skips] at h; simp only [eval, eval_skip d a P P' L hP h]
  | .entityState a _, P, P', L, hP, h => by
    simp only [Expr.skips] at h; simp only [eval, eval_skip d a P P' L hP h]
  | .entityMove a _ _, P, P', L, hP, h => by
    simp only [Expr.skips] at h; simp only [eval, eval_skip d a P P' L hP h]
  | .list es, P, P', L, hP, h => by
    simp only [Expr.skips] at h; simp only [eval, evalAll_skip d es P P' L hP h]
  | .record _ es, P, P', L, hP, h => by
    simp only [Expr.skips] at h; simp only [eval, evalAll_skip d es P P' L hP h]
  | .call _ es, P, P', L, hP, h => by
    simp only [Expr.skips] at h; simp only [eval, evalAll_skip d es P P' L hP h]
  | .join es, P, P', L, hP, h => by
    simp only [Expr.skips] at h; simp only [eval, evalAll_skip d es P P' L hP h]
  | .withFields a fs, P, P', L, hP, h => by
    simp only [Expr.skips, Bool.and_eq_true] at h
    simp only [eval, eval_skip d a P P' L hP h.1, evalFields_skip d fs P P' L hP h.2]
  | .entityWith a fs, P, P', L, hP, h => by
    simp only [Expr.skips, Bool.and_eq_true] at h
    simp only [eval, eval_skip d a P P' L hP h.1, evalFields_skip d fs P P' L hP h.2]
  | .arith _ _ a b, P, P', L, hP, h => by
    simp only [Expr.skips, Bool.and_eq_true] at h
    simp only [eval, eval_skip d a P P' L hP h.1, eval_skip d b P P' L hP h.2]
  | .order _ _ a b, P, P', L, hP, h => by
    simp only [Expr.skips, Bool.and_eq_true] at h
    simp only [eval, eval_skip d a P P' L hP h.1, eval_skip d b P P' L hP h.2]
  | .equal a b, P, P', L, hP, h => by
    simp only [Expr.skips, Bool.and_eq_true] at h
    simp only [eval, eval_skip d a P P' L hP h.1, eval_skip d b P P' L hP h.2]
  | .itemAt a b, P, P', L, hP, h => by
    simp only [Expr.skips, Bool.and_eq_true] at h
    simp only [eval, eval_skip d a P P' L hP h.1, eval_skip d b P P' L hP h.2]
  | .append a b, P, P', L, hP, h => by
    simp only [Expr.skips, Bool.and_eq_true] at h
    simp only [eval, eval_skip d a P P' L hP h.1, eval_skip d b P P' L hP h.2]
  | .and a b, P, P', L, hP, h => by
    simp only [Expr.skips, Bool.and_eq_true] at h
    simp only [eval, eval_skip d a P P' L hP h.1, eval_skip d b P P' L hP h.2]
  | .or a b, P, P', L, hP, h => by
    simp only [Expr.skips, Bool.and_eq_true] at h
    simp only [eval, eval_skip d a P P' L hP h.1, eval_skip d b P P' L hP h.2]
  | .implies a b, P, P', L, hP, h => by
    simp only [Expr.skips, Bool.and_eq_true] at h
    simp only [eval, eval_skip d a P P' L hP h.1, eval_skip d b P P' L hP h.2]
  | .remainder a b, P, P', L, hP, h => by
    simp only [Expr.skips, Bool.and_eq_true] at h
    simp only [eval, eval_skip d a P P' L hP h.1, eval_skip d b P P' L hP h.2]
  | .orElse _ a b, P, P', L, hP, h => by
    simp only [Expr.skips, Bool.and_eq_true] at h
    simp only [eval, eval_skip d a P P' L hP h.1, eval_skip d b P P' L hP h.2]
  | .listFind a _ b, P, P', L, hP, h => by
    simp only [Expr.skips, Bool.and_eq_true] at h
    simp only [eval, eval_skip d a P P' L hP h.1, eval_skip d b P P' L hP h.2]
  | .listRemoveAt a b, P, P', L, hP, h => by
    simp only [Expr.skips, Bool.and_eq_true] at h
    simp only [eval, eval_skip d a P P' L hP h.1, eval_skip d b P P' L hP h.2]
  | .listUpdate a b item, P, P', L, hP, h => by
    simp only [Expr.skips, Bool.and_eq_true] at h
    have hi : ∀ v, eval call (v :: P) L item = eval call (v :: P') L item :=
      fun v => eval_skip (d + 1) item (v :: P) (v :: P') L (hP.cons v) h.2
    simp only [eval, eval_skip d a P P' L hP h.1.1, eval_skip d b P P' L hP h.1.2, hi]
  | .listMap a item, P, P', L, hP, h => by
    simp only [Expr.skips, Bool.and_eq_true] at h
    have hi : ∀ v, eval call (v :: P) L item = eval call (v :: P') L item :=
      fun v => eval_skip (d + 1) item (v :: P) (v :: P') L (hP.cons v) h.2
    simp only [eval, eval_skip d a P P' L hP h.1, mapM_skip _ _ hi]
  | .listAll a item, P, P', L, hP, h => by
    simp only [Expr.skips, Bool.and_eq_true] at h
    have hi : ∀ v, eval call (v :: P) L item = eval call (v :: P') L item :=
      fun v => eval_skip (d + 1) item (v :: P) (v :: P') L (hP.cons v) h.2
    simp only [eval, eval_skip d a P P' L hP h.1, mapM_skip _ _ hi]
  | .choose c a b, P, P', L, hP, h => by
    simp only [Expr.skips, Bool.and_eq_true] at h
    simp only [eval, eval_skip d c P P' L hP h.1.1, eval_skip d a P P' L hP h.1.2,
      eval_skip d b P P' L hP h.2]

theorem evalAll_skip (d : Nat) : ∀ (es : List Expr) (P P' L : List Value), AgreeBut d P P' →
    Expr.skipsAll d es = true → evalAll call P L es = evalAll call P' L es
  | [], _, _, _, _, _ => rfl
  | e :: rest, P, P', L, hP, h => by
    simp only [Expr.skipsAll, Bool.and_eq_true] at h
    simp only [evalAll, eval_skip d e P P' L hP h.1, evalAll_skip d rest P P' L hP h.2]

theorem evalFields_skip (d : Nat) : ∀ (fs : List (Nat × Expr)) (P P' L : List Value),
    AgreeBut d P P' → Expr.skipsFields d fs = true →
    evalFields call P L fs = evalFields call P' L fs
  | [], _, _, _, _, _ => rfl
  | (_, e) :: rest, P, P', L, hP, h => by
    simp only [Expr.skipsFields, Bool.and_eq_true] at h
    simp only [evalFields, eval_skip d e P P' L hP h.1, evalFields_skip d rest P P' L hP h.2]
end

end Entia.Run
