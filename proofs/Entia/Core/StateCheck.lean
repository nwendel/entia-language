import Entia.Core.StateLoops

/-!
# The state checker on bodies (SPEC.md §7.5, §7.6, §7.14.7)

`explore` follows every action from every abstract state it finds, until
none is new; `explore_sound`: whatever aggregate real runs of the actions
make, one of the states found stands for it, so an invariant that is true
of them all (`invariantHolds`) is true of it (`invariant_sound`).

The aggregate is parameter 0 and, once the body's first line has put it in
slot 0, the root; parameter 0 stays what it was at the start.
-/

namespace Entia.States
open Entia.Core Entia.Run

/-- Between actions nothing is in focus, no slot is set and no loop runs. -/
def Abs.Resting (σ : Abs) : Prop := σ.foci = [] ∧ σ.slots = [] ∧ σ.looped = []

/-- The state an action leaves, in its one form between actions. -/
def Abs.rest (σ : Abs) : Abs :=
  { ({ σ with slots := [] } : Abs).tidyTo σ.foci.length with foci := [], looped := [] }

/-- What an action does from a state between actions: every state it may
leave, or `none` where the checker cannot follow it. -/
def aAction (fuel : Nat) (S : List Nat) (act : BodyAction) (σ : Abs) : Option Ends :=
  -- A deletion leaves no aggregate.
  if act.delete then some []
  else match act.body with
  | .letS 0 (.param 0) body =>
    match aBlock fuel S [.ent σ.states] body { σ with slots := [.root] } with
    | some ends =>
      -- An action gives its aggregate, nothing else.
      if ends.all fun o => o.2.isNone || o.2 = some .root then
        some (ends.filterMap fun o => o.2.map fun _ => (o.1.rest, none))
      else none
    | none => none
  | _ => none

/-- Every state the actions reach from `starts`. -/
def explore (fuel : Nat) (S : List Nat) (acts : List BodyAction) (starts : List Abs) :
    Option (List Abs) :=
  (close (fun σ => collect (fun act => aAction fuel S act σ) acts) fuel starts []).map
    (·.map (·.1))

/-- An invariant, read on the aggregate as parameter 0, is true in state `σ`. -/
def invariantHolds (S : List Nat) (inv : Expr) (σ : Abs) : Bool :=
  aEval (σ.known S) [.root] [] inv = .bool true

/-! ## Examples

Checked when this file is built. `Order` has the field 1 `lines`, each line
open (0) or picked (1), and is itself open (0) or placed (1). -/

namespace CheckExamples

def now : Expr := .letVal 0
def lines : Expr := .field now 1

/-- `line.status: _ to s` for the line at the position in slot `k`. -/
def moveLine (k s : Nat) (rest : Block) : Block :=
  .letS 0 (.entityWith now [(1, .listUpdate lines (.letVal k) (.entityMove (.param 0) 0 s []))]) rest

def action (body : Block) : BodyAction := { body := .letS 0 (.param 0) body }

/-- `for each line in lines { line.status: _ to Picked }`, then `Placed`. -/
def place : BodyAction := action
  (.loop 1 (.int 0) (.arith .sub false (.count lines) (.int 1)) (moveLine 1 1 .done)
    (.letS 0 (.entityMove now 0 1 []) (.ret now)))

/-- Every line is picked. -/
def picked (order : Expr) : Expr :=
  .listAll (.field order 1) (.equal (.entityState (.param 0) 0) (.int 1))

/-- `requires lines |> all(picked)`, then `Placed`. -/
def placeWhere : BodyAction := action
  (.check "NotEnabled" [] [(picked now, [])] (.letS 0 (.entityMove now 0 1 []) (.ret now)))

/-- `lines[line].status: _ to s`. -/
def one (s : Nat) : BodyAction := action
  (.letS 1 (.listFind lines (some 0) (.param 1))
    (.check "NotFound" [] [(.not (.equal (.letVal 1) (.int (-1))), [])]
      (moveLine 1 s (.ret now))))

def starts : List Abs := [[], [[0]], [[0], [0]]].map fun b => { states := [0], lists := [{ rest := b }] }

/-- A placed order has only picked lines. -/
def rule : Expr := .implies (.equal (.entityState (.param 0) 0) (.int 1)) (picked (.param 0))

def verdict (acts : List BodyAction) : Option Bool :=
  (explore 1000 [1] acts starts).map (·.all (invariantHolds [1] rule))

#guard verdict [place, one 1] == some true
#guard verdict [placeWhere, one 1] == some true
-- One line put back in an order that is placed.
#guard verdict [place, one 0] == some false
-- Placed with whatever lines there are.
#guard verdict [action (.letS 0 (.entityMove now 0 1 []) (.ret now))] == some false
-- Only one line was picked.
#guard verdict [action (.letS 1 (.listFind lines (some 0) (.param 1))
  (.check "NotFound" [] [(.not (.equal (.letVal 1) (.int (-1))), [])]
    (moveLine 1 1 (.letS 0 (.entityMove now 0 1 []) (.ret now)))))] == some false

end CheckExamples

/-! ## Proof -/

theorem tidyTo_slots (σ : Abs) : ∀ n, (σ.tidyTo n).slots = σ.slots
  | 0 => rfl
  | n + 1 => by
    unfold Abs.tidyTo
    split
    · split
      · exact tidyTo_slots σ n
      · exact tidyTo_slots σ n
    · exact tidyTo_slots σ n

theorem tidyTo_length (σ : Abs) : ∀ n, (σ.tidyTo n).foci.length = σ.foci.length
  | 0 => rfl
  | n + 1 => by
    unfold Abs.tidyTo
    split
    · rename_i x hx
      split
      · exact tidyTo_length σ n
      · have := (List.getElem?_eq_some_iff.mp hx).1
        simp only [Abs.leave, setFocus, this, _root_.if_true, List.length_set]
        exact tidyTo_length σ n
    · exact tidyTo_length σ n

/-- Where no slot names a focus, none is left. -/
theorem tidyTo_none (σ : Abs) (hs : σ.slots = []) : ∀ (n i : Nat) (x : Focus), i < n →
    (σ.tidyTo n).foci[i]? ≠ some (some x)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, x, h => by
    unfold Abs.tidyTo
    split
    · rename_i y hy
      have hn := (List.getElem?_eq_some_iff.mp hy).1
      split
      · rename_i hc
        rw [tidyTo_slots, hs] at hc
        simp at hc
      · simp only [Abs.leave]
        rw [setFocus_get (Nat.le_of_lt hn)]
        split
        · simp
        · exact tidyTo_none σ hs n i x (by omega)
    · rename_i hno
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
      · exact tidyTo_none σ hs n i x h
      · exact hno x

theorem Rel.rest {S : List Nat} {σ : Abs} {R : Real} {Z : Nat → Marked} {lets : List Value}
    (h : Rel S σ R Z lets) : ∃ Z', Rel S σ.rest R Z' [] := by
  have h' : Rel S { σ with slots := [] } R Z [] :=
    { h with slots := fun _ _ hv => (by simp at hv), short := Nat.le_refl _ }
  obtain ⟨Z', h1, _⟩ := h'.tidyTo σ.foci.length
  have hnone : ∀ (j : Nat) (x : Focus),
      (({ σ with slots := [] } : Abs).tidyTo σ.foci.length).foci[j]? ≠ some (some x) := by
    intro j x hx
    have hlt := (List.getElem?_eq_some_iff.mp hx).1
    rw [tidyTo_length] at hlt
    exact tidyTo_none _ rfl _ j x hlt hx
  exact ⟨Z', { h1 with
    focus := fun j x hx => by simp [Abs.rest] at hx
    only := fun l i t j hl hz => by
      obtain ⟨⟨d, hj⟩, _⟩ := h1.only l i t j hl hz
      exact absurd hj (hnone j _) }⟩

theorem rest_resting (σ : Abs) : σ.rest.Resting := ⟨rfl, tidyTo_slots _ _, rfl⟩

/-- The abstract state stands for the aggregate `a` between actions. -/
def Is (S : List Nat) (name : Name) (σ : Abs) (a : AggVal) : Prop :=
  σ.Resting ∧ ∃ R Z, R.root = a.toValue name ∧ Rel S σ R Z [] ∧ Has S R

section
variable {call : Nat → List Value → Except Failure Value} {S : List Nat} {r : RAggregate}

/-- **An action is followed**: whatever aggregate it gives, one of the
states `aAction` gives stands for it. -/
theorem aAction_sound {fuel : Nat} {act : BodyAction} {σ : Abs} {a a' : AggVal}
    {args : List Value} {outs : Ends} (h : Is S r.name σ a)
    (hrun : runAction call r act a args = .ok (some a')) (ha : aAction fuel S act σ = some outs) :
    ∃ σ', (σ', none) ∈ outs ∧ Is S r.name σ' a' := by
  obtain ⟨⟨hfoci, hslots, hlooped⟩, R, Z, hroot, hrel, hhas⟩ := h
  obtain ⟨hdel, v, hbody, hv, _⟩ := runAction_ok hrun
  unfold aAction at ha
  rw [hdel] at ha
  simp only [Bool.false_eq_true, _root_.if_false] at ha
  split at ha
  case h_2 => cases ha
  rename_i body hact
  split at ha
  case h_2 => cases ha
  rename_i ends hends
  split at ha
  case isFalse => cases ha
  rename_i hall
  cases ha
  -- The first line puts the aggregate in slot 0.
  simp only [Run.runBody, hact] at hbody
  obtain ⟨flow, hflow, hbody⟩ := bind_ok hbody
  simp only [evalBlock] at hflow
  obtain ⟨w, hw, hflow⟩ := bind_ok hflow
  simp [eval] at hw
  subst hw
  have hstart : Rel S { σ with slots := [.root] } R Z (Run.setSlot [] 0 (a.toValue r.name)) := by
    have := hrel.set (k := 0) (a := .root) (v := a.toValue r.name) hroot.symm
    rw [hslots] at this
    exact this
  have hp : HoldAll R [.ent σ.states] (a.toValue r.name :: args) := by
    intro k u hu
    cases k with
    | zero => simp at hu; subst hu; exact hroot ▸ hrel.root
    | succ k => trivial
  have hend := aBlock_sound fuel (by simp [AVal.Fixed]) body hstart hhas hp hflow hends
  cases flow with
  | next => cases hbody
  | returned u =>
    cases hbody
    obtain ⟨σ', b, hm, R', Z', lets', h', hhas', hb⟩ := hend
    have := List.all_eq_true.mp hall _ hm
    have hb' : b = .root := by simpa using this
    subst hb'
    have hu : v = R'.root := hb
    obtain ⟨Z'', h''⟩ := h'.rest
    refine ⟨σ'.rest, List.mem_filterMap.mpr ⟨_, hm, rfl⟩, rest_resting σ', ?_⟩
    -- The result is the value returned, under the aggregate's name.
    obtain ⟨n, fs, ds, hroot', hd⟩ := h''.root
    have ha' : a' = ⟨fs, ds⟩ := by
      rw [hu, hroot'] at hv
      simpa [Value.toAgg] using hv.symm
    subst ha'
    have hfield : ∀ f, ({ R' with root := .entity r.name fs ds } : Real).field f = R'.field f :=
      fun f => by simp [Real.field, hroot', Value.toEnt]
    refine ⟨{ R' with root := .entity r.name fs ds }, Z'', rfl, ?_, hhas'.nodup, fun f hf => ?_⟩
    · have := h''.touch (v := .entity r.name fs ds) ⟨_, fs, ds, rfl, hd⟩ fun _ f _ => hfield f
      refine { this with slots := fun _ _ hv => by simp at hv, short := ?_ }
      simp [(rest_resting σ').2.1]
    · have := hhas'.field f hf
      simpa [hroot', Value.toEnt] using this

/-- The aggregates real runs make: `Start` ones and what actions make of
them, on any arguments. -/
inductive Made (call : Nat → List Value → Except Failure Value) (r : RAggregate)
    (acts : List BodyAction) (Start : AggVal → Prop) : AggVal → Prop
  | start {a : AggVal} : Start a → Made call r acts Start a
  | act {a a' : AggVal} {act : BodyAction} {args : List Value} : Made call r acts Start a →
      act ∈ acts → runAction call r act a args = .ok (some a') → Made call r acts Start a'

/-- **Every aggregate a run makes is found**: one of the states of
`explore` stands for it. -/
theorem explore_sound {fuel : Nat} {acts : List BodyAction} {starts found : List Abs}
    {Start : AggVal → Prop} (hstart : ∀ a, Start a → ∃ σ ∈ starts, Is S r.name σ a)
    (h : explore fuel S acts starts = some found) {a : AggVal} (ha : Made call r acts Start a) :
    ∃ σ ∈ found, Is S r.name σ a := by
  obtain ⟨W, hW, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_, h2, h3⟩ := close_closed hW (by simp)
  have : ∃ p ∈ W, Is S r.name p.1 a := by
    induction ha with
    | start ha =>
      obtain ⟨σ, hσ, his⟩ := hstart _ ha
      obtain ⟨p, hp, rfl⟩ := h2 σ hσ
      exact ⟨p, hp, his⟩
    | act _ hact hrun ih =>
      obtain ⟨p, hp, his⟩ := ih
      obtain ⟨hround, hclosed⟩ := h3 p hp
      obtain ⟨ys, hys, hin⟩ := collect_mem hround _ hact
      obtain ⟨σ', hm, his'⟩ := aAction_sound his hrun hys
      obtain ⟨q, hq, rfl⟩ := hclosed σ' (hin _ hm)
      exact ⟨q, hq, his'⟩
  obtain ⟨p, hp, his⟩ := this
  exact ⟨p.1, List.mem_map_of_mem hp, his⟩

/-- **An invariant true in every state found is true of every aggregate a
run makes.** -/
theorem invariant_sound {fuel : Nat} {acts : List BodyAction} {starts found : List Abs}
    {Start : AggVal → Prop} (hstart : ∀ a, Start a → ∃ σ ∈ starts, Is S r.name σ a)
    (h : explore fuel S acts starts = some found) {inv : Expr}
    (hinv : found.all (invariantHolds S inv) = true) {a : AggVal}
    (ha : Made call r acts Start a) {v : Value}
    (hv : eval call [a.toValue r.name] [] inv = .ok v) : v = .bool true := by
  obtain ⟨σ, hσ, _, R, Z, hroot, hrel, _⟩ := explore_sound hstart h ha
  have := aEval_sound hrel.known inv [.root] [] (v := v)
    (HoldAll.cons (show AVal.root.Holds R (a.toValue r.name) from hroot.symm)
      fun _ _ h => by simp at h)
    (fun _ _ h => by simp at h) hv
  rw [show aEval (σ.known S) [.root] [] inv = .bool true by
    simpa [invariantHolds] using List.all_eq_true.mp hinv σ hσ] at this
  exact this

end
end Entia.States
