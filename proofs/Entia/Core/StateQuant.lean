import Entia.Core.StateBags
import Entia.Core.Quantifiers

/-!
# Calls of `all` and `any` on abstract states (SPEC.md §7.7, §7.14.7)

A test over an owned list calls an instance of `standard`'s `all` or `any`
with the list and what its lambda reads of the place it is written in. The
checker reads such a call as a question about the states of the entities
(`Quant`). `quantOf` finds the instances among a program's functions by
their bodies (`isAllBody`, `isAnyBody`), and `quantOf_sound` proves the
reading right of the program as it runs: nothing is taken from a
function's name.
-/

namespace Entia.States
open Entia.Core Entia.Run

/-- What is known of a value outside the root's own body. -/
def AVal.apart : AVal → AVal
  | .root => .any
  | a => a

theorem AVal.Holds.apart {R R' : Real} (hR : R'.at_ = R.at_) (hm : R'.made = R.made) {a : AVal} {v : Value}
    (h : a.Holds R v) : a.apart.Holds R' v := by
  cases a <;> simp_all [AVal.apart, AVal.Holds]

/-- What an instance gives its lambda after the item, from what is known of
what it was given after its list. -/
def given (as : List AVal) : Expr → AVal
  | .param (i + 1) => (as.getD i .any).apart
  | _ => .any

/-- The test of the lambda `f`, read by its body. -/
def testOf (fns : List RFunction) (quant : Nat → Option Quant) (f : Nat) (caps : List Expr) :
    Option (List AVal → AVal) :=
  match fns[f]? with
  | some ⟨_, .ret item⟩ => some fun
    | [] => .any
    | a :: as => (aEval { states := [], quant } (a.apart :: caps.map (given as)) [] item).apart
  | _ => none

/-- The instances of `all` and `any` in a program, lambdas that use others
inside read `n` deep. -/
def quantOf (fns : List RFunction) : Nat → Nat → Option Quant
  | 0, _ => none
  | n + 1, g =>
    match fns[g]? with
    | some ⟨_, body⟩ =>
      match body with
      | .loop _ _ _ (.ifS (.not (.call f (_ :: caps))) _ _ _) _ =>
        if isAllBody body then
          (testOf fns (quantOf fns n) f caps).map fun test => { every := true, test }
        else none
      | .loop _ _ _ (.ifS (.call f (_ :: caps)) _ _ _) _ =>
        if isAnyBody body then
          (testOf fns (quantOf fns n) f caps).map fun test => { every := false, test }
        else none
      | _ => none
    | none => none

/-! ## Proof -/

/-- What a run of the loop says of every round's condition. -/
theorem scan_run {call : Nat → List Value → Except Failure Value} {params : List Value}
    {c : Expr} {r : Bool} : ∀ (n : Nat) (i : Int) (lets : List Value) (flow : Flow),
      iterate (fun lets i => evalBlock call params (setSlot lets 0 (.int i))
        (.ifS c (.ret (.bool r)) .done .done)) n i lets = .ok flow →
      (flow = .returned (.bool r) ∧ ∃ j : Nat, j < n ∧ ∃ l,
        eval call params (setSlot l 0 (.int (i + j))) c = .ok (.bool true)) ∨
      (∃ l, flow = .next l) ∧ ∀ j : Nat, j < n → ∃ l,
        eval call params (setSlot l 0 (.int (i + j))) c = .ok (.bool false)
  | 0, i, lets, flow, h => by
    simp [iterate] at h
    exact .inr ⟨⟨_, h.symm⟩, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | n + 1, i, lets, flow, h => by
    rw [iterate] at h
    obtain ⟨o, ho, h⟩ := bind_ok h
    simp only [evalBlock] at ho
    obtain ⟨b, hb, ho⟩ := bind_ok ho
    split at ho
    · simp [eval, bind, Except.bind, pure, Except.pure] at ho
      subst ho
      simp [pure, Except.pure] at h
      exact .inl ⟨h.symm, 0, by omega, lets, by simpa using hb⟩
    · simp [bind, Except.bind] at ho
      subst ho
      rcases scan_run n (i + 1) _ flow h with ⟨hf, j, hj, l, hl⟩ | ⟨hf, hall⟩
      · exact .inl ⟨hf, j + 1, by omega, l, by
          rw [show i + ((j + 1 : Nat) : Int) = i + 1 + j by omega]; exact hl⟩
      · refine .inr ⟨hf, fun j hj => ?_⟩
        cases j with
        | zero => exact ⟨lets, by simpa using hb⟩
        | succ j =>
          obtain ⟨l, hl⟩ := hall j (by omega)
          exact ⟨l, by rw [show i + ((j + 1 : Nat) : Int) = i + 1 + j by omega]; exact hl⟩
    · cases ho

/-- What running `scanBody c r` says: it gives `r` and the condition was
true of some item, or `!r` and it was false of every one. -/
theorem scanBody_run {call : Nat → List Value → Except Failure Value} {l : Value}
    {vs : List Value} {c : Expr} {r : Bool} {v : Value}
    (h : evalBlock call (l :: vs) [] (scanBody c r) = .ok (.returned v)) :
    (v = .bool r ∧ ∃ j, j < l.items.length ∧ ∃ lets,
      eval call (l :: vs) (setSlot lets 0 (.int (j : Nat))) c = .ok (.bool true)) ∨
    (v = .bool (!r) ∧ ∀ j, j < l.items.length → ∃ lets,
      eval call (l :: vs) (setSlot lets 0 (.int (j : Nat))) c = .ok (.bool false)) := by
  unfold scanBody at h
  rw [evalBlock] at h
  obtain ⟨x, hx, h⟩ := bind_ok h
  obtain ⟨y, hy, h⟩ := bind_ok h
  simp [eval] at hx
  subst hx
  simp only [eval] at hy
  obtain ⟨n, hn, hy⟩ := bind_ok hy
  obtain ⟨xs, rfl⟩ : ∃ xs, l = .list xs := by
    cases l with
    | list xs => exact ⟨xs, rfl⟩
    | _ => simp [bind, Except.bind] at hn
  simp [bind, Except.bind, pure, Except.pure] at hn
  subst hn
  simp [bind, Except.bind, pure, Except.pure] at hy
  split at hy
  · cases hy
  rename_i m hm
  have hm : m = (xs.length : Int) - 1 := by
    simp only [intArith, checked, ArithOp.apply] at hm
    split at hm <;> simp at hm
    exact hm.symm
  subst hm
  cases hy
  simp only at h
  obtain ⟨o, ho, h⟩ := bind_ok h
  rw [show ((xs.length : Int) - 1 - 0 + 1).toNat = xs.length by omega] at ho
  rcases scan_run _ _ _ _ ho with ⟨rfl, j, hj, l, hl⟩ | ⟨⟨l, rfl⟩, hall⟩
  · simp [pure, Except.pure] at h
    exact .inl ⟨h.symm, j, hj, l, by simpa using hl⟩
  · simp [evalBlock, eval, bind, Except.bind, pure, Except.pure] at h
    exact .inr ⟨h.symm, fun j hj => by simpa using hall j hj⟩

theorem given_holds {call : Nat → List Value → Except Failure Value} {R R' : Real}
    (hR : R'.at_ = R.at_) (hm : R'.made = R.made) {l : Value} {as : List AVal} {vs lets : List Value}
    (h : HoldAll R as vs) {caps : List Expr} {cs : List Value}
    (hc : evalAll call (l :: vs) lets caps = .ok cs) : HoldAll R' (caps.map (given as)) cs := by
  refine evalAll_holds (fun e hmem v hv => ?_) hc
  unfold given
  split
  · clear hmem
    rename_i i
    simp only [eval, List.getElem?_cons_succ] at hv
    split at hv
    · rename_i w hw
      cases hv
      exact (h i _ hw).apart hR hm
    · cases hv
  · trivial

/-- The test an instance makes of the item at a position gives what the
lambda's body does, so its abstract value stands for it. -/
theorem testOf_holds {fns : List RFunction} {quant : Nat → Option Quant} {depth f : Nat}
    {caps : List Expr} {test : List AVal → AVal}
    (hq : ∀ d, Quants quant (callFn fns d)) (ht : testOf fns quant f caps = some test)
    {R : Real} {l : Value} {as : List AVal} {vs lets : List Value} (h : HoldAll R as vs)
    {j : Nat} (hj : j < l.items.length) {v : Value}
    (hv : eval (callFn fns depth) (l :: vs) (setSlot lets 0 (.int (j : Nat))) (itemTest f caps) = .ok v)
    {a : AVal} (ha : a.Holds R l.items[j]) : (test (a :: as)).Holds R v := by
  unfold itemTest at hv
  rw [eval, evalAll] at hv
  obtain ⟨ws, hws, hcall⟩ := bind_ok hv
  obtain ⟨x, hx, h'⟩ := bind_ok hws
  obtain ⟨cs, hcs, hres⟩ := bind_ok h'
  cases hres
  have hx : x = l.items[j] := by
    simp only [eval, List.getElem?_cons_zero, slot_read, bind, Except.bind] at hx
    cases l <;> simp [Value.items] at hj hx ⊢
    simpa [hj, pure, Except.pure] using hx.symm
  subst hx
  unfold testOf at ht
  split at ht
  case h_2 => cases ht
  rename_i n item hf
  cases ht
  cases depth with
  | zero => simp [callFn] at hcall
  | succ d =>
    simp only [callFn, hf, Run.runBody] at hcall
    obtain ⟨o, ho, hcall⟩ := bind_ok hcall
    simp only [evalBlock] at ho
    obtain ⟨w, hw, ho⟩ := bind_ok ho
    cases ho
    cases hcall
    let R' : Real := { root := .entity "" [] [], at_ := R.at_, made := R.made }
    have hK : ({ states := [], quant } : Known).Holds R' :=
      { states := ⟨"", [], [], rfl, rfl⟩, lists := fun _ _ h => by simp at h, focus := fun _ _ _ h => by simp at h }
    exact AVal.Holds.apart (R := R') (R' := R) rfl rfl (aEval_sound hK (hq d) item (a.apart :: caps.map (given as)) [] (R := R')
      (HoldAll.cons (AVal.Holds.apart (R := R) (R' := R') rfl rfl ha) (given_holds (R := R) (R' := R') rfl rfl h hcs)) (fun _ _ h => by simp at h) hw)

theorem not_true {call : Nat → List Value → Except Failure Value} {params lets : List Value}
    {e : Expr} {b : Bool} (h : eval call params lets (.not e) = .ok (.bool b)) :
    eval call params lets e = .ok (.bool (!b)) := by
  rw [eval] at h
  obtain ⟨x, hx, h⟩ := bind_ok h
  split at h
  · cases h; simpa using hx
  · cases h

/-- **Reading the calls of `all` and `any` as questions is right** of the
program as it runs. -/
theorem quantOf_sound (fns : List RFunction) :
    ∀ n depth, Quants (quantOf fns n) (callFn fns depth)
  | 0, _ => fun _ _ h => by simp [quantOf] at h
  | n + 1, depth => by
    intro g q hg R l as vs v hvs hrun
    have hq := quantOf_sound fns n
    unfold quantOf at hg
    split at hg
    case h_2 => cases hg
    rename_i name body hf
    cases depth with
    | zero => simp [callFn] at hrun
    | succ d =>
    simp only [callFn, hf, Run.runBody] at hrun
    obtain ⟨o, ho, hrun⟩ := bind_ok hrun
    split at hrun
    case h_2 => cases hrun
    cases hrun
    split at hg
    · split at hg
      · rename_i f _ caps _ _ _ _ hb
        obtain ⟨test, ht, rfl⟩ := Option.map_eq_some_iff.mp hg
        obtain ⟨f', caps', hbody, _⟩ := audited_all (callFn fns d) _ hb
        have hbody' := hbody
        simp only [allBody, scanBody, itemTest, Block.loop.injEq, Block.ifS.injEq, Expr.not.injEq,
          Expr.call.injEq, List.cons.injEq] at hbody'
        obtain ⟨-, -, -, ⟨⟨rfl, -, rfl⟩, -⟩, -⟩ := hbody'
        rw [hbody] at ho
        rcases scanBody_run ho with ⟨rfl, j, hj, lets, hc⟩ | ⟨rfl, hall⟩
        · refine ⟨false, rfl, fun h => (by cases h), fun _ => ⟨_, List.getElem_mem hj, fun a ha => ?_⟩⟩
          exact testOf_holds hq ht hvs hj (not_true hc) ha
        · refine ⟨true, rfl, fun _ x hx a ha => ?_, fun h => (by cases h)⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          obtain ⟨lets, hc⟩ := hall j hj
          exact testOf_holds hq ht hvs hj (not_true hc) ha
      · cases hg
    · split at hg
      · rename_i f _ caps _ _ _ _ hb
        obtain ⟨test, ht, rfl⟩ := Option.map_eq_some_iff.mp hg
        obtain ⟨f', caps', hbody, _⟩ := audited_any (callFn fns d) _ hb
        have hbody' := hbody
        simp only [anyBody, scanBody, itemTest, Block.loop.injEq, Block.ifS.injEq,
          Expr.call.injEq, List.cons.injEq] at hbody'
        obtain ⟨-, -, -, ⟨⟨rfl, -, rfl⟩, -⟩, -⟩ := hbody'
        rw [hbody] at ho
        rcases scanBody_run ho with ⟨rfl, j, hj, lets, hc⟩ | ⟨rfl, hall⟩
        · exact ⟨true, rfl, fun h => (by cases h), fun _ =>
            ⟨_, List.getElem_mem hj, fun a ha => testOf_holds hq ht hvs hj hc ha⟩⟩
        · refine ⟨false, rfl, fun _ x hx a ha => ?_, fun h => (by cases h)⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          obtain ⟨lets, hc⟩ := hall j hj
          exact testOf_holds hq ht hvs hj hc ha
      · cases hg
    · cases hg

/-- The checker reads the functions of a program as they run. -/
instance (fns : List RFunction) (lists : List Nat) (n depth : Nat) :
    Reads { lists, quant := quantOf fns n } (callFn fns depth) := ⟨quantOf_sound fns n depth⟩

end Entia.States
