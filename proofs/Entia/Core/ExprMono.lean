import Entia.Core.Expr

/-!
# Expressions read the same in more scope (SPEC.md §12.8)

An expression that works out with the parameters `P` and the let slots
`L` works out to the same value with any parameters and let slots that
hold every one of them (`eval_mono`).
-/

namespace Entia.Run
open Entia.Core

/-- Every value of `xs` is in `ys`, at the same place. -/
def Holds (xs ys : List Value) : Prop := ∀ (i : Nat) (v : Value), xs[i]? = some v → ys[i]? = some v

theorem Holds.cons {xs ys : List Value} (h : Holds xs ys) (w : Value) : Holds (w :: xs) (w :: ys) := by
  unfold Holds
  intro i v hi
  cases i with
  | zero => simpa using hi
  | succ i => simpa using h i v (by simpa using hi)

theorem bind_ok {ε α β : Type} {m : Except ε α} {k : α → Except ε β} {v : β}
    (h : (m >>= k) = .ok v) : ∃ x, m = .ok x ∧ k x = .ok v := by
  cases m with
  | error e => simp [bind, Except.bind] at h
  | ok x => exact ⟨x, rfl, by simpa [bind, Except.bind] using h⟩

theorem ok_bind {ε α β : Type} (x : α) (k : α → Except ε β) : ((Except.ok x : Except ε α) >>= k) = k x := rfl

variable (call : Nat → List Value → Except Failure Value)

mutual
theorem eval_mono : ∀ (e : Expr) (P P' L L' : List Value) (v : Value), Holds P P' → Holds L L' →
    eval call P L e = .ok v → eval call P' L' e = .ok v
  | .bool _, _, _, _, _, _, _, _, h => h
  | .int _, _, _, _, _, _, _, _, h => h
  | .text _, _, _, _, _, _, _, _, h => h
  | .dec _, _, _, _, _, _, _, _, h => h
  | .none, _, _, _, _, _, _, _, h => h
  | .some a, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind]; exact h
  | .list items, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [evalAll_mono items P P' L L' x hP hL hx, ok_bind]; exact h
  | .record n fs, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [evalAll_mono fs P P' L L' x hP hL hx, ok_bind]; exact h
  | .withFields b fs, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [eval_mono b P P' L L' x hP hL hx, ok_bind]
    split at h
    · obtain ⟨y, hy, h⟩ := bind_ok h
      rw [evalFields_mono fs P P' L L' y hP hL hy, ok_bind]; exact h
    · cases h
  | .shape o n fs, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [eval_mono o P P' L L' x hP hL hx, ok_bind]; exact h
  | .field o f, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [eval_mono o P P' L L' x hP hL hx, ok_bind]; exact h
  | .param p, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    split at h
    · rename_i w hw; cases h; simp [hP p v hw, pure, Except.pure]
    · cases h
  | .letVal k, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    split at h
    · rename_i w hw; cases h; simp [hL k v hw, pure, Except.pure]
    · cases h
  | .call f args, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [evalAll_mono args P P' L L' x hP hL hx, ok_bind]; exact h
  | .neg d o, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [eval_mono o P P' L L' x hP hL hx, ok_bind]; exact h
  | .arith op d a b, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind, eval_mono b P P' L L' y hP hL hy, ok_bind]; exact h
  | .order op d a b, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind, eval_mono b P P' L L' y hP hL hy, ok_bind]; exact h
  | .textBefore i a b, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind, eval_mono b P P' L L' y hP hL hy, ok_bind]; exact h
  | .equal a b, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind, eval_mono b P P' L L' y hP hL hy, ok_bind]; exact h
  | .not a, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind]; exact h
  | .length a, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind]; exact h
  | .trim a, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind]; exact h
  | .count a, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind]; exact h
  | .itemAt a b, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind, eval_mono b P P' L L' y hP hL hy, ok_bind]; exact h
  | .append a b, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind, eval_mono b P P' L L' y hP hL hy, ok_bind]; exact h
  | .and a b, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind]
    split at h
    · exact h
    · obtain ⟨y, hy, h⟩ := bind_ok h
      rw [eval_mono b P P' L L' y hP hL hy, ok_bind]; exact h
    · cases h
  | .or a b, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind]
    split at h
    · exact h
    · obtain ⟨y, hy, h⟩ := bind_ok h
      rw [eval_mono b P P' L L' y hP hL hy, ok_bind]; exact h
    · cases h
  | .implies a b, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind]
    split at h
    · exact h
    · obtain ⟨y, hy, h⟩ := bind_ok h
      rw [eval_mono b P P' L L' y hP hL hy, ok_bind]; exact h
    · cases h
  | .remainder a b, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind, eval_mono b P P' L L' y hP hL hy, ok_bind]; exact h
  | .isInt a, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind]; exact h
  | .toInt a, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind]; exact h
  | .isNone a, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind]; exact h
  | .distinct r a, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind]; exact h
  | .held a, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind]; exact h
  | .orElse k a b, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind]
    split at h
    · exact h
    · exact eval_mono b P P' L L' v hP hL h
    · cases h
  | .inCase _ i n a, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind]; exact h
  | .isCase i a, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind]; exact h
  | .caseOf i a, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind]; exact h
  | .join ps, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [evalAll_mono ps P P' L L' x hP hL hx, ok_bind]; exact h
  | .entityState a d, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind]; exact h
  | .entityWith a fs, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind, evalFields_mono fs P P' L L' y hP hL hy, ok_bind]
    exact h
  | .entity n fs ds, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    rw [evalAll_mono fs P P' L L' x hP hL hx, ok_bind, evalDims_mono ds P P' L L' y hP hL hy, ok_bind]
    exact h
  | .entityMove a d t fs, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind, evalAll_mono fs P P' L L' y hP hL hy, ok_bind]
    exact h
  | .stateField a d t i, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind]; exact h
  | .listFind a f k, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind, eval_mono k P P' L L' y hP hL hy, ok_bind]; exact h
  | .listUpdate a pos item, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind, eval_mono pos P P' L L' y hP hL hy, ok_bind]
    split at h
    · split at h
      · split at h
        · rename_i hn _ _ _
          obtain ⟨z, hz, h⟩ := bind_ok h
          rw [eval_mono item _ _ L L' z (hP.cons _) hL hz, ok_bind, if_pos hn]; exact h
        · cases h
      · cases h
    · cases h
  | .listRemoveAt a pos, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind, eval_mono pos P P' L L' y hP hL hy, ok_bind]; exact h
  | .listMap s t a item, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind]
    have hmap : ∀ (ws : List Value) (out : List Value),
        ws.mapM (fun w => eval call (w :: P) L item) = .ok out →
        ws.mapM (fun w => eval call (w :: P') L' item) = .ok out := by
      intro ws
      induction ws with
      | nil => intro out h; simpa using h
      | cons w rest ih =>
        intro out h
        simp only [List.mapM_cons] at h ⊢
        obtain ⟨z, hz, h⟩ := bind_ok h
        obtain ⟨zs, hzs, h⟩ := bind_ok h
        rw [eval_mono item (w :: P) (w :: P') L L' z (hP.cons w) hL hz, ok_bind, ih zs hzs, ok_bind]
        exact h
    rw [hmap _ y hy, ok_bind]; exact h
  | .listAll a item, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind]
    have hmap : ∀ (ws : List Value) (out : List Value),
        ws.mapM (fun w => eval call (w :: P) L item) = .ok out →
        ws.mapM (fun w => eval call (w :: P') L' item) = .ok out := by
      intro ws
      induction ws with
      | nil => intro out h; simpa using h
      | cons w rest ih =>
        intro out h
        simp only [List.mapM_cons] at h ⊢
        obtain ⟨z, hz, h⟩ := bind_ok h
        obtain ⟨zs, hzs, h⟩ := bind_ok h
        rw [eval_mono item (w :: P) (w :: P') L L' z (hP.cons w) hL hz, ok_bind, ih zs hzs, ok_bind]
        exact h
    rw [hmap _ y hy, ok_bind]; exact h
  | .once t a item, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [eval_mono a P P' L L' x hP hL hx, ok_bind]
    exact eval_mono item _ _ L L' v (hP.cons _) hL h
  | .choose c a b, P, P', L, L', v, hP, hL, h => by
    simp only [eval] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    rw [eval_mono c P P' L L' x hP hL hx, ok_bind]
    split at h
    · exact eval_mono a P P' L L' v hP hL h
    · exact eval_mono b P P' L L' v hP hL h
    · cases h

theorem evalAll_mono : ∀ (es : List Expr) (P P' L L' : List Value) (vs : List Value), Holds P P' →
    Holds L L' → evalAll call P L es = .ok vs → evalAll call P' L' es = .ok vs
  | [], _, _, _, _, _, _, _, h => h
  | e :: rest, P, P', L, L', vs, hP, hL, h => by
    simp only [evalAll] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    rw [eval_mono e P P' L L' x hP hL hx, ok_bind, evalAll_mono rest P P' L L' y hP hL hy, ok_bind]
    exact h

theorem evalFields_mono : ∀ (fs : List (Nat × Expr)) (P P' L L' : List Value)
    (vs : List (Nat × Value)), Holds P P' → Holds L L' →
    evalFields call P L fs = .ok vs → evalFields call P' L' fs = .ok vs
  | [], _, _, _, _, _, _, _, h => h
  | (i, e) :: rest, P, P', L, L', vs, hP, hL, h => by
    simp only [evalFields] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    rw [eval_mono e P P' L L' x hP hL hx, ok_bind, evalFields_mono rest P P' L L' y hP hL hy, ok_bind]
    exact h

theorem evalDims_mono : ∀ (ds : List (Nat × List Expr)) (P P' L L' : List Value)
    (vs : List (Nat × List Value)), Holds P P' → Holds L L' →
    evalDims call P L ds = .ok vs → evalDims call P' L' ds = .ok vs
  | [], _, _, _, _, _, _, _, h => h
  | (s, es) :: rest, P, P', L, L', vs, hP, hL, h => by
    simp only [evalDims] at h ⊢
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    rw [evalAll_mono es P P' L L' x hP hL hx, ok_bind, evalDims_mono rest P P' L L' y hP hL hy, ok_bind]
    exact h
end

theorem Holds.refl (xs : List Value) : Holds xs xs := fun _ _ h => h

theorem Holds.trans {xs ys zs : List Value} (h1 : Holds xs ys) (h2 : Holds ys zs) : Holds xs zs :=
  fun i v h => h2 i v (h1 i v h)

theorem Holds.prefix (xs more : List Value) : Holds xs (xs ++ more) := by
  intro i v h
  rw [List.getElem?_append_left (by
    cases Nat.lt_or_ge i xs.length with
    | inl h' => exact h'
    | inr h' => simp [List.getElem?_eq_none h'] at h)]
  exact h

/-- Setting a slot past the end keeps every slot there is. -/
theorem Holds.setSlot (xs : List Value) (k : Nat) (v : Value) (h : xs.length ≤ k) :
    Holds xs (setSlot xs k v) := by
  unfold Entia.Run.setSlot
  rw [if_neg (by omega), List.append_assoc]
  exact Holds.prefix xs _

theorem mapM_mono {α : Type} (f g : α → Except Failure Value) :
    ∀ (xs : List α) (ys : List Value), xs.mapM f = .ok ys →
      (∀ x y, x ∈ xs → f x = .ok y → g x = .ok y) → xs.mapM g = .ok ys
  | [], ys, h, _ => by simpa using h
  | x :: rest, ys, h, hfg => by
    simp only [List.mapM_cons] at h ⊢
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨zs, hzs, h⟩ := bind_ok h
    rw [hfg x y (by simp) hy, ok_bind,
      mapM_mono f g rest zs hzs (fun a b ha hb => hfg a b (by simp [ha]) hb), ok_bind]
    exact h

/-! ## The same value (§7.12.13) -/

mutual
theorem same_refl : ∀ v : Value, v.same v = true
  | .bool _ => by simp [Value.same]
  | .int _ => by simp [Value.same]
  | .text _ => by simp [Value.same]
  | .dec _ => by simp [Value.same]
  | .none => by simp [Value.same]
  | .some v => by simp [Value.same, same_refl v]
  | .list vs => by simp [Value.same, sameAll_refl vs]
  | .record _ vs => by simp [Value.same, sameAll_refl vs]
  | .entity _ fs ds _ => by simp [Value.same, sameAll_refl fs, sameDims_refl ds]
  | .case _ _ v => by simp [Value.same, same_refl v]

theorem sameAll_refl : ∀ vs : List Value, Value.sameAll vs vs = true
  | [] => by simp [Value.sameAll]
  | v :: rest => by simp [Value.sameAll, same_refl v, sameAll_refl rest]

theorem sameDims_refl : ∀ ds : List (Nat × List Value), Value.sameDims ds ds = true
  | [] => by simp [Value.sameDims]
  | (_, vs) :: rest => by simp [Value.sameDims, sameAll_refl vs, sameDims_refl rest]
end

mutual
theorem same_sound : ∀ a b : Value, a.same b = true → a = b
  | .bool _, .bool _, h => by simpa [Value.same] using h
  | .int _, .int _, h => by simpa [Value.same] using h
  | .text _, .text _, h => by simpa [Value.same] using h
  | .dec _, .dec _, h => by simpa [Value.same] using h
  | .none, .none, _ => rfl
  | .some a, .some b, h => by
    simp only [Value.same] at h; rw [same_sound a b h]
  | .list as, .list bs, h => by
    simp only [Value.same] at h; rw [sameAll_sound as bs h]
  | .record n as, .record m bs, h => by
    simp only [Value.same, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, sameAll_sound as bs h.2]
  | .entity n fs ds i, .entity m gs es j, h => by
    simp only [Value.same, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1.1, h.1.1.2, sameAll_sound fs gs h.1.2, sameDims_sound ds es h.2]
  | .case n i a, .case m j b, h => by
    simp only [Value.same, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, h.1.2, same_sound a b h.2]
  | .bool _, .int _, h | .bool _, .text _, h | .bool _, .dec _, h | .bool _, .none, h
  | .bool _, .some _, h | .bool _, .list _, h | .bool _, .record _ _, h
  | .bool _, .entity _ _ _ _, h | .bool _, .case _ _ _, h => by simp [Value.same] at h
  | .int _, .bool _, h | .int _, .text _, h | .int _, .dec _, h | .int _, .none, h
  | .int _, .some _, h | .int _, .list _, h | .int _, .record _ _, h
  | .int _, .entity _ _ _ _, h | .int _, .case _ _ _, h => by simp [Value.same] at h
  | .text _, .bool _, h | .text _, .int _, h | .text _, .dec _, h | .text _, .none, h
  | .text _, .some _, h | .text _, .list _, h | .text _, .record _ _, h
  | .text _, .entity _ _ _ _, h | .text _, .case _ _ _, h => by simp [Value.same] at h
  | .dec _, .bool _, h | .dec _, .int _, h | .dec _, .text _, h | .dec _, .none, h
  | .dec _, .some _, h | .dec _, .list _, h | .dec _, .record _ _, h
  | .dec _, .entity _ _ _ _, h | .dec _, .case _ _ _, h => by simp [Value.same] at h
  | .none, .bool _, h | .none, .int _, h | .none, .text _, h | .none, .dec _, h
  | .none, .some _, h | .none, .list _, h | .none, .record _ _, h
  | .none, .entity _ _ _ _, h | .none, .case _ _ _, h => by simp [Value.same] at h
  | .some _, .bool _, h | .some _, .int _, h | .some _, .text _, h | .some _, .dec _, h
  | .some _, .none, h | .some _, .list _, h | .some _, .record _ _, h
  | .some _, .entity _ _ _ _, h | .some _, .case _ _ _, h => by simp [Value.same] at h
  | .list _, .bool _, h | .list _, .int _, h | .list _, .text _, h | .list _, .dec _, h
  | .list _, .none, h | .list _, .some _, h | .list _, .record _ _, h
  | .list _, .entity _ _ _ _, h | .list _, .case _ _ _, h => by simp [Value.same] at h
  | .record _ _, .bool _, h | .record _ _, .int _, h | .record _ _, .text _, h
  | .record _ _, .dec _, h | .record _ _, .none, h | .record _ _, .some _, h
  | .record _ _, .list _, h | .record _ _, .entity _ _ _ _, h
  | .record _ _, .case _ _ _, h => by simp [Value.same] at h
  | .entity _ _ _ _, .bool _, h | .entity _ _ _ _, .int _, h | .entity _ _ _ _, .text _, h
  | .entity _ _ _ _, .dec _, h | .entity _ _ _ _, .none, h | .entity _ _ _ _, .some _, h
  | .entity _ _ _ _, .list _, h | .entity _ _ _ _, .record _ _, h
  | .entity _ _ _ _, .case _ _ _, h => by simp [Value.same] at h
  | .case _ _ _, .bool _, h | .case _ _ _, .int _, h | .case _ _ _, .text _, h
  | .case _ _ _, .dec _, h | .case _ _ _, .none, h | .case _ _ _, .some _, h
  | .case _ _ _, .list _, h | .case _ _ _, .record _ _, h
  | .case _ _ _, .entity _ _ _ _, h => by simp [Value.same] at h

theorem sameAll_sound : ∀ as bs : List Value, Value.sameAll as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [Value.sameAll, Bool.and_eq_true] at h
    rw [same_sound a b h.1, sameAll_sound as bs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Value.sameAll] at h

theorem sameDims_sound : ∀ ds es : List (Nat × List Value), Value.sameDims ds es = true → ds = es
  | [], [], _ => rfl
  | (i, a) :: ds, (j, b) :: es, h => by
    simp only [Value.sameDims, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, sameAll_sound a b h.1.2, sameDims_sound ds es h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Value.sameDims] at h
end

/-- The value `pickEach` picks for an entity of the list is the one worked
out for it. -/
theorem pickEach_mapM (f : Value → Except Failure Value) :
    ∀ (vs xs : List Value), vs.mapM f = .ok xs → ∀ v, v ∈ vs → f v = .ok (pickEach vs xs v)
  | [], _, _, v, hv => by simp at hv
  | e :: es, xs, h, v, hv => by
    simp only [List.mapM_cons] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨xs', hxs', h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [pickEach]
    split
    · rename_i hs
      rw [← same_sound e v hs]; exact hx
    · rename_i hs
      have hne : v ≠ e := by
        intro he; subst he; exact hs (same_refl v)
      have hv' : v ∈ es := by
        rcases List.mem_cons.mp hv with h | h
        · exact absurd h hne
        · exact h
      exact pickEach_mapM f es xs' hxs' v hv'

theorem lookup_mem {β : Type} : ∀ (xs : List (Nat × β)) (k : Nat) (b : β),
    xs.lookup k = some b → (k, b) ∈ xs
  | [], _, _, h => by simp [List.lookup] at h
  | (j, c) :: rest, k, b, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hk
      simp only [Option.some.injEq] at h
      subst h
      have : k = j := by simpa using hk
      subst this; simp
    · exact List.mem_cons_of_mem _ (lookup_mem rest k b h)

end Entia.Run
