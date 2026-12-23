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

/-- An action as the checker reads it. -/
structure Act extends BodyAction where
  /-- Every choice of what may be known of its arguments. -/
  givens : List (List AVal) := [[]]
  /-- What `Shape` says of its body. -/
  infer : (Nat → Option Ty) → Expr → Option Ty := fun _ _ => none
  params : List Value → Prop := fun _ => True

/-- What the checker follows the root by in the action's body. -/
def Act.shape (act : Act) (S : Shape) : Shape :=
  { S with infer := act.infer, params := act.params }

/-- What an action does from a state between actions when `given` is known
of its arguments: every state it may leave, or `none` where the checker
cannot follow it. -/
def aAction (fuel : Nat) (S : Shape) (act : Act) (given : List AVal) (σ : Abs) :
    Option Ends :=
  -- A deletion leaves no aggregate.
  if act.delete then some []
  else match act.body with
  | .letS 0 (.param 0) body =>
    match aBlock fuel (act.shape S) (.ent σ.states :: given) body { σ with slots := [.root] } with
    | some ends =>
      -- An action gives its aggregate, nothing else.
      if given.all AVal.Fixed && ends.all fun o => o.2.isNone || o.2 = some .root then
        some (ends.filterMap fun o => o.2.map fun _ => (o.1.rest, none))
      else none
    | none => none
  | _ => none

/-- Every state the actions reach from `starts`, each with every choice of
what may be known of its arguments. -/
def explore (fuel : Nat) (S : Shape) (acts : List Act) (starts : List Abs) :
    Option (List Abs) :=
  (close (fun σ => collect (fun act =>
    collect (fun given => aAction fuel S act given σ) act.givens) acts) fuel starts []).map
    (·.map (·.1))

/-- An invariant, read on the aggregate as parameter 0, is true in state `σ`. -/
def invariantHolds (S : Shape) (inv : Expr) (σ : Abs) : Bool :=
  aEval (σ.known S) [.root] [] inv = .bool true

/-- Every expression a body returns. -/
def returnsOf : Block → List Expr
  | .ret e => [e]
  | .letS _ _ rest => returnsOf rest
  | .check _ _ _ rest => returnsOf rest
  | .ifS _ thn els rest => returnsOf thn ++ returnsOf els ++ returnsOf rest
  | .loop _ _ _ body rest => returnsOf body ++ returnsOf rest
  | _ => []

/-- Every bag of entities in the states `tags`: of each none, one or more. -/
def allBags : List (List Nat) → List Bag
  | [] => [[]]
  | t :: ts => (allBags ts).flatMap fun b => [b, b.add t, (b.add t).add t]

/-- The bags an owned list may start with, from its expression: a list
written item by item has as many as it has items, any other list any. -/
def startBags (tags : List (List Nat)) : Expr → List Bag
  | .list items => (allBags tags).filter fun b =>
      b.length ≤ items.length && (b.length == items.length || b.any fun t => b.count t == 2)
  | _ => allBags tags

/-- One choice for each. -/
def choices {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: rest => xs.flatMap fun x => (choices rest).map (x :: ·)

/-- The states a constructor may start an aggregate in: those of every
literal it returns, with entities in the states `tags` in each owned list
(an entity outside an aggregate is as its own constructor made it). `none`
where it returns something else. -/
def aStarts (S : Shape) (tags : List (List (List Nat))) (body : Block) : Option (List Abs) :=
  collect (fun
    | .entity _ fields dims =>
      if S.lists.all (· < fields.length) && tags.length == S.lists.length then
        some ((choices ((S.lists.zip tags).map fun x => startBags x.2 (fields.getD x.1 .none))).map
          fun bags => { states := dims.map (·.1), lists := bags.map fun b => { rest := b } })
      else none
    | _ => none) (returnsOf body)

/-! ## Examples

Checked when this file is built. `Order` has the field 1 `lines`, each line
open (0) or picked (1), and is itself open (0) or placed (1). -/

namespace CheckExamples

def now : Expr := .letVal 0
def lines : Expr := .field now 1

/-- `line.status: _ to s` for the line at the position in slot `k`. -/
def moveLine (k s : Nat) (rest : Block) : Block :=
  .letS 0 (.entityWith now [(1, .listUpdate lines (.letVal k) (.entityMove (.param 0) 0 s []))]) rest

def action (body : Block) : Act := { body := .letS 0 (.param 0) body }

/-- `for each line in lines { line.status: _ to Picked }`, then `Placed`. -/
def place : Act := action
  (.loop 1 (.int 0) (.arith .sub false (.count lines) (.int 1)) (moveLine 1 1 .done)
    (.letS 0 (.entityMove now 0 1 []) (.ret now)))

/-- Every line is picked. -/
def picked (order : Expr) : Expr :=
  .listAll (.field order 1) (.equal (.entityState (.param 0) 0) (.int 1))

/-- `requires lines |> all(picked)`, then `Placed`. -/
def placeWhere : Act := action
  (.check "NotEnabled" [] [(picked now, [])] (.letS 0 (.entityMove now 0 1 []) (.ret now)))

/-- `lines[line].status: _ to s`. -/
def one (s : Nat) : Act := action
  (.letS 1 (.listFind lines (some 0) (.param 1))
    (.check "NotFound" [] [(.not (.equal (.letVal 1) (.int (-1))), [])]
      (moveLine 1 s (.ret now))))

/-- `return Order { key := key, lines := lines }`. -/
def create : Block := .ret (.entity "Order" [.param 0, .param 1] [(0, [])])

def starts : List Abs := (aStarts { lists := [1] } [[[0]]] create).getD []

#guard starts.map (fun σ => σ.lists.map (·.rest)) == [[[]], [[[0]]], [[[0], [0]]]]
#guard aStarts { lists := [1] } [[[0], [1]]] (.ret (.entity "Order" [.param 0, .list [.param 1]] [(0, [])])) ==
  some [{ states := [0], lists := [{ rest := [[0]] }] }, { states := [0], lists := [{ rest := [[1]] }] }]

/-- A placed order has only picked lines. -/
def rule : Expr := .implies (.equal (.entityState (.param 0) 0) (.int 1)) (picked (.param 0))

def verdict (acts : List Act) : Option Bool :=
  (explore 1000 { lists := [1] } acts starts).map (·.all (invariantHolds { lists := [1] } rule))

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

theorem Rel.rest {S : Shape} {σ : Abs} {R : Real} {Z : Nat → Marked} {lets : List Value}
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
def Is (S : Shape) (name : Name) (σ : Abs) (a : AggVal) : Prop :=
  σ.Resting ∧ ∃ R Z, R.root = a.toValue name ∧ Rel S σ R Z [] ∧ Has S R

/-- Reading an action's body, the root is followed by the same lists. -/
theorem Rel.act {S : Shape} {σ : Abs} {R : Real} {Z : Nat → Marked} {lets : List Value}
    (act : Act) : Rel (act.shape S) σ R Z lets ↔ Rel S σ R Z lets :=
  ⟨fun h => ⟨h.root, h.made, h.size, h.list, h.bags, h.focus, h.only, h.slots, h.short⟩,
    fun h => ⟨h.root, h.made, h.size, h.list, h.bags, h.focus, h.only, h.slots, h.short⟩⟩

theorem Has.act {S : Shape} {R : Real} (act : Act) : Has (act.shape S) R ↔ Has S R :=
  ⟨fun h => ⟨h.nodup, h.field⟩, fun h => ⟨h.nodup, h.field⟩⟩

/-- The arguments are ones the action is checked for: `given` is true of
them, and so is what is said of its body. -/
def Act.Takes (act : Act) (S : Shape) (given : List AVal) (args : List Value) : Prop :=
  (∀ R : Real, R.made = S.made → HoldAll R given args) ∧ ∀ a, act.params (a :: args)

section
variable {call : Nat → List Value → Except Failure Value} {S : Shape} {r : RAggregate}

/-- **An action is followed**: whatever aggregate it gives, one of the
states `aAction` gives stands for it. -/
theorem aAction_sound {fuel : Nat} {act : Act} [Reads (act.shape S) call] {σ : Abs} {a a' : AggVal}
    {args : List Value} {given : List AVal} {outs : Ends} (h : Is S r.name σ a)
    (hrun : runAction call r act.toBodyAction a args = .ok (some a')) (hg : act.Takes S given args)
    (ha : aAction fuel S act given σ = some outs) :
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
  rw [Bool.and_eq_true] at hall
  obtain ⟨hfix, hall⟩ := hall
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
  have hp : HoldAll R (.ent σ.states :: given) (a.toValue r.name :: args) :=
    HoldAll.cons (hroot ▸ hrel.root) (hg.1 R hrel.made)
  have hend := aBlock_sound fuel (by simpa [AVal.Fixed] using hfix) (hg.2 _) body
    ((Rel.act act).mpr hstart) ((Has.act act).mpr hhas) hp hflow hends
  cases flow with
  | next => cases hbody
  | returned u =>
    cases hbody
    obtain ⟨σ', b, hm, R', Z', lets', h', hhas', hb⟩ := hend
    replace h' := (Rel.act act).mp h'
    replace hhas' := (Has.act act).mp hhas'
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
them, on arguments of which one of the choices is true. -/
inductive Made (call : Nat → List Value → Except Failure Value) (S : Shape) (r : RAggregate)
    (acts : List Act) (Start : AggVal → Prop) : AggVal → Prop
  | start {a : AggVal} : Start a → Made call S r acts Start a
  | act {a a' : AggVal} {act : Act} {given : List AVal} {args : List Value} :
      Made call S r acts Start a → act ∈ acts → given ∈ act.givens → act.Takes S given args →
      runAction call r act.toBodyAction a args = .ok (some a') →
      Made call S r acts Start a'

/-- **Every aggregate a run makes is found**: one of the states of
`explore` stands for it. -/
theorem explore_sound {fuel : Nat} {acts : List Act} {starts found : List Abs}
    (hreads : ∀ act ∈ acts, Reads (act.shape S) call)
    {Start : AggVal → Prop} (hstart : ∀ a, Start a → ∃ σ ∈ starts, Is S r.name σ a)
    (h : explore fuel S acts starts = some found) {a : AggVal} (ha : Made call S r acts Start a) :
    ∃ σ ∈ found, Is S r.name σ a := by
  obtain ⟨W, hW, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_, h2, h3⟩ := close_closed hW (by simp)
  have : ∃ p ∈ W, Is S r.name p.1 a := by
    induction ha with
    | start ha =>
      obtain ⟨σ, hσ, his⟩ := hstart _ ha
      obtain ⟨p, hp, rfl⟩ := h2 σ hσ
      exact ⟨p, hp, his⟩
    | act _ hact hgiven hargs hrun ih =>
      obtain ⟨p, hp, his⟩ := ih
      obtain ⟨hround, hclosed⟩ := h3 p hp
      obtain ⟨ys, hys, hin⟩ := collect_mem hround _ hact
      obtain ⟨zs, hzs, hin'⟩ := collect_mem hys _ hgiven
      have := hreads _ hact
      obtain ⟨σ', hm, his'⟩ := aAction_sound his hrun hargs hzs
      obtain ⟨q, hq, rfl⟩ := hclosed σ' (hin _ (hin' _ hm))
      exact ⟨q, hq, his'⟩
  obtain ⟨p, hp, his⟩ := this
  exact ⟨p.1, List.mem_map_of_mem hp, his⟩

/-- **An invariant true in every state found is true of every aggregate a
run makes.** -/
theorem invariant_sound [Reads S call] {fuel : Nat} {acts : List Act} {starts found : List Abs}
    (hreads : ∀ act ∈ acts, Reads (act.shape S) call)
    {Start : AggVal → Prop} (hstart : ∀ a, Start a → ∃ σ ∈ starts, Is S r.name σ a)
    (h : explore fuel S acts starts = some found) {inv : Expr}
    (hinv : found.all (invariantHolds S inv) = true) {a : AggVal}
    (ha : Made call S r acts Start a) {v : Value}
    (hv : eval call [a.toValue r.name] [] inv = .ok v) : v = .bool true := by
  obtain ⟨σ, hσ, _, R, Z, hroot, hrel, _⟩ := explore_sound hreads hstart h ha
  have := aEval_sound hrel.known Reads.ok inv [.root] [] (v := v)
    (HoldAll.cons (show AVal.root.Holds R (a.toValue r.name) from hroot.symm)
      fun _ _ h => by simp at h)
    (fun _ _ h => by simp at h) hv
  rw [show aEval (σ.known S) [.root] [] inv = .bool true by
    simpa [invariantHolds] using List.all_eq_true.mp hinv σ hσ] at this
  exact this

/-! ### Constructors -/

theorem iterate_returned {round : List Value → Int → Except Failure Flow} {P : Value → Prop}
    (h : ∀ lets i v, round lets i = .ok (.returned v) → P v) : ∀ (n : Nat) (i : Int)
    (lets : List Value) (v : Value), iterate round n i lets = .ok (.returned v) → P v
  | 0, _, _, _, hr => by simp [iterate] at hr
  | n + 1, i, lets, v, hr => by
    simp only [iterate] at hr
    obtain ⟨fl, hfl, hr⟩ := bind_ok hr
    cases fl with
    | returned w => cases hr; exact h _ _ _ hfl
    | next => exact iterate_returned h n _ _ _ hr

/-- What a body returns is one of its returned expressions, worked out. -/
theorem returnsOf_sound {params : List Value} : ∀ (b : Block) {lets : List Value} {v : Value},
    evalBlock call params lets b = .ok (.returned v) →
    ∃ e ∈ returnsOf b, ∃ lets', eval call params lets' e = .ok v := by
  intro b
  induction b with
  | ret e =>
    intro lets v h
    simp only [evalBlock] at h
    obtain ⟨w, hw, h⟩ := bind_ok h
    cases h
    exact ⟨e, List.mem_singleton_self _, lets, hw⟩
  | letS k e rest ih =>
    intro lets v h
    simp only [evalBlock] at h
    obtain ⟨w, _, h⟩ := bind_ok h
    exact ih h
  | check f fields rules rest ih =>
    intro lets v h
    exact ih (check_ok h).2
  | ifS c thn els rest iht ihe ihr =>
    intro lets v h
    simp only [evalBlock] at h
    obtain ⟨w, _, h⟩ := bind_ok h
    split at h
    · obtain ⟨fl, hfl, h⟩ := bind_ok h
      cases fl with
      | returned u =>
        cases h
        obtain ⟨e, he, h⟩ := iht hfl
        exact ⟨e, by simp [returnsOf, he], h⟩
      | next =>
        obtain ⟨e, he, h⟩ := ihr h
        exact ⟨e, by simp [returnsOf, he], h⟩
    · obtain ⟨fl, hfl, h⟩ := bind_ok h
      cases fl with
      | returned u =>
        cases h
        obtain ⟨e, he, h⟩ := ihe hfl
        exact ⟨e, by simp [returnsOf, he], h⟩
      | next =>
        obtain ⟨e, he, h⟩ := ihr h
        exact ⟨e, by simp [returnsOf, he], h⟩
    · cases h
  | loop k a b body rest ihb ihr =>
    intro lets v h
    simp only [evalBlock] at h
    obtain ⟨x, _, h⟩ := bind_ok h
    obtain ⟨y, _, h⟩ := bind_ok h
    split at h
    · obtain ⟨fl, hfl, h⟩ := bind_ok h
      cases fl with
      | returned u =>
        cases h
        obtain ⟨e, he, h⟩ := iterate_returned
          (P := fun v => ∃ e ∈ returnsOf body, ∃ lets', eval call params lets' e = .ok v)
          (fun _ _ _ h => ihb h) _ _ _ _ hfl
        exact ⟨e, by simp [returnsOf, he], h⟩
      | next =>
        obtain ⟨e, he, h⟩ := ihr h
        exact ⟨e, by simp [returnsOf, he], h⟩
    · cases h
  | done => intro lets v h; simp [evalBlock] at h
  | write | ask | deferWrite | stop | repeatS | command | agg =>
    intro lets v h; simp [evalBlock] at h

theorem Bag.count_add {b : Bag} {t : List Nat} (h : b.count t < 2) (s : List Nat) :
    (b.add t).count s = b.count s + if s = t then 1 else 0 := by
  unfold Bag.add
  rw [_root_.if_pos h, Bag.count_insert, List.count_cons]
  by_cases hs : s = t
  · subst hs; simp
  · simp [hs, Ne.symm hs]

/-- Every way to have none, one or more of each is there. -/
theorem allBags_mem : ∀ {tags : List (List Nat)}, tags.Nodup → ∀ (c : List Nat → Nat),
    (∀ t, c t ≤ 2) → ∃ b ∈ allBags tags, ∀ s, b.count s = if s ∈ tags then c s else 0
  | [], _, _, _ => ⟨[], by simp [allBags], by simp⟩
  | t :: ts, hn, c, hc => by
    obtain ⟨hnot, hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨b, hb, hcount⟩ := allBags_mem hn' c hc
    have h0 : b.count t = 0 := by rw [hcount, _root_.if_neg hnot]
    have h1 : ∀ s, (b.add t).count s = b.count s + if s = t then 1 else 0 :=
      Bag.count_add (by omega)
    have h2 : ∀ s, ((b.add t).add t).count s = (b.add t).count s + if s = t then 1 else 0 :=
      Bag.count_add (by rw [h1, h0]; simp)
    have hmem : ∀ b' ∈ [b, b.add t, (b.add t).add t], b' ∈ allBags (t :: ts) := fun b' h =>
      List.mem_flatMap.mpr ⟨b, hb, h⟩
    have other : ∀ s, s ≠ t → (if s ∈ t :: ts then c s else 0) = b.count s := fun s hs => by
      rw [hcount]; simp [hs]
    have := hc t
    rcases (by omega : c t = 0 ∨ c t = 1 ∨ c t = 2) with h | h | h
    · refine ⟨b, hmem _ (by simp), fun s => ?_⟩
      by_cases hs : s = t
      · subst hs; simp [h0, h]
      · rw [other s hs]
    · refine ⟨_, hmem (b.add t) (by simp), fun s => ?_⟩
      by_cases hs : s = t
      · subst hs; simp [h1, h0, h]
      · rw [other s hs, h1]; simp [hs]
    · refine ⟨_, hmem ((b.add t).add t) (by simp), fun s => ?_⟩
      by_cases hs : s = t
      · subst hs; simp [h1, h2, h0, h]
      · rw [other s hs, h2, h1]; simp [hs]

theorem length_le_of_count : ∀ {b c : List (List Nat)}, (∀ t, b.count t ≤ c.count t) →
    b.length ≤ c.length
  | [], _, _ => Nat.zero_le _
  | t :: b, c, h => by
    have ht : t ∈ c := by
      have := h t
      rw [List.count_cons_self] at this
      exact List.count_pos_iff.mp (by omega)
    have := length_le_of_count (b := b) (c := c.erase t) fun s => by
      have := h s
      rw [List.count_erase]
      rw [List.count_cons] at this
      omega
    rw [List.length_erase_of_mem ht] at this
    have := List.length_pos_of_mem ht
    simp only [List.length_cons]; omega

/-- What `startBags` has to have: the entities the list has. -/
theorem startBags_mem {tags : List (List Nat)} (hn : tags.Nodup) {e : Expr} {items : List Value}
    (hin : ∀ w ∈ items, ∃ t ∈ tags, InStates t w)
    (hlen : ∀ es, e = .list es → items.length = es.length) :
    ∃ b ∈ startBags tags e, b.Holds .rest (restMarked items) := by
  let ts := items.map fun w => tagsOf w.toEnt.dims
  have hts : ∀ t ∈ ts, t ∈ tags := by
    intro t ht
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
    obtain ⟨t, ht, n, fs, ds, rfl, rfl⟩ := hin w hw
    exact ht
  obtain ⟨b, hb, hcount⟩ := allBags_mem hn (fun t => min 2 (ts.count t)) fun t => by
    simp only; omega
  have hcount : ∀ t, b.count t = min 2 (ts.count t) := fun t => by
    rw [hcount]
    split
    · rfl
    · rename_i h
      rw [List.count_eq_zero.mpr fun h' => h (hts t h')]; rfl
  have holds : b.Holds .rest (restMarked items) := fun t => by
    rw [hcount, count_restMarked]; simp [ts]
  refine ⟨b, ?_, holds⟩
  unfold startBags
  split
  · rename_i es
    have hle := length_le_of_count (b := b) (c := ts) fun t => by rw [hcount]; omega
    have hl : ts.length = es.length := by simp only [ts, List.length_map]; exact hlen es rfl
    refine List.mem_filter.mpr ⟨hb, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    refine ⟨by omega, ?_⟩
    by_cases h2 : ∃ t ∈ b, b.count t = 2
    · exact Or.inr h2
    · left
      have := length_le_of_count (b := ts) (c := b) fun t => by
        have h := hcount t
        by_cases ht : t ∈ b
        · have : b.count t ≠ 2 := fun h => h2 ⟨t, ht, h⟩
          omega
        · rw [List.count_eq_zero.mpr ht] at h; omega
      omega
  · exact hb

theorem choices_mem {α : Type} {P : Nat → α → Prop} : ∀ {xs : List (List α)},
    (∀ i ys, xs[i]? = some ys → ∃ y ∈ ys, P i y) →
    ∃ zs ∈ choices xs, zs.length = xs.length ∧ ∀ i z, zs[i]? = some z → P i z
  | [], _ => ⟨[], by simp [choices], rfl, by simp⟩
  | ys :: xs, h => by
    obtain ⟨y, hy, hp⟩ := h 0 ys rfl
    obtain ⟨zs, hzs, hlen, hall⟩ := choices_mem (P := fun i => P (i + 1)) (xs := xs)
      fun i ys hi => h (i + 1) ys (by simpa using hi)
    refine ⟨y :: zs, List.mem_flatMap.mpr ⟨y, hy, List.mem_map_of_mem hzs⟩, by simp [hlen], ?_⟩
    intro i z hz
    cases i with
    | zero => simp at hz; subst hz; exact hp
    | succ i => exact hall i z (by simpa using hz)

theorem evalAll_get {params lets : List Value} : ∀ {es : List Expr} {vs : List Value},
    evalAll call params lets es = .ok vs → vs.length = es.length ∧
      ∀ (i : Nat) (e : Expr), es[i]? = some e → ∃ v, vs[i]? = some v ∧ eval call params lets e = .ok v
  | [], vs, h => by simp [evalAll] at h; subst h; simp
  | e :: es, vs, h => by
    simp only [evalAll] at h
    obtain ⟨v, hv, h⟩ := bind_ok h
    obtain ⟨ws, hws, h⟩ := bind_ok h
    cases h
    obtain ⟨hlen, hall⟩ := evalAll_get hws
    refine ⟨by simp [hlen], fun i e' he => ?_⟩
    cases i with
    | zero => simp at he; subst he; exact ⟨v, rfl, hv⟩
    | succ i => exact hall i e' (by simpa using he)

theorem evalDims_states {params lets : List Value} : ∀ {ds : List (Nat × List Expr)}
    {vs : List (Nat × List Value)}, evalDims call params lets ds = .ok vs →
    tagsOf vs = ds.map (·.1)
  | [], vs, h => by simp [evalDims] at h; subst h; rfl
  | (s, es) :: ds, vs, h => by
    simp only [evalDims] at h
    obtain ⟨v, _, h⟩ := bind_ok h
    obtain ⟨ws, hws, h⟩ := bind_ok h
    cases h
    have := evalDims_states hws
    simp only [tagsOf] at this
    simp [tagsOf, this]

/-- **Every aggregate a constructor makes is stood for**, where the entities
it is given are in states of `tags`, as their own constructors make them. -/
theorem aStarts_sound {tags : List (List (List Nat))} {body : Block} {starts : List Abs}
    {params : List Value} {v : Value} {a : AggVal} (hS : S.lists.Nodup) (hT : ∀ T ∈ tags, T.Nodup)
    (h : aStarts S tags body = some starts)
    (hrun : evalBlock call params [] body = .ok (.returned v)) (hv : v.toAgg = some a)
    (hin : ∀ (l f : Nat) (T : List (List Nat)), S.lists[l]? = some f → tags[l]? = some T →
      ∀ w ∈ (a.fields.getD f .none).items, ∃ t ∈ T, InStates t w) :
    ∃ σ ∈ starts, Is S r.name σ a := by
  obtain ⟨e, he, lets, hev⟩ := returnsOf_sound body hrun
  obtain ⟨ys, hys, hsub⟩ := collect_mem h e he
  split at hys
  case h_2 => cases hys
  rename_i n fields dims
  split at hys
  case isFalse => cases hys
  rename_i hc
  cases hys
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hfields, hlen⟩ := hc
  simp only [eval] at hev
  obtain ⟨vs, hvs, hev⟩ := bind_ok hev
  obtain ⟨ds, hds, hev⟩ := bind_ok hev
  cases hev
  simp only [Value.toAgg, Option.some.injEq] at hv
  subst hv
  obtain ⟨hvlen, hget⟩ := evalAll_get hvs
  have hlt : ∀ f ∈ S.lists, f < fields.length := fun f hf => by
    simpa using List.all_eq_true.mp hfields f hf
  let items := fun l => (vs.getD (S.lists.getD l 0) .none).items
  obtain ⟨bags, hbags, hblen, hbag⟩ := choices_mem
    (P := fun l b => Bag.Holds b .rest (restMarked (items l)))
    (xs := (S.lists.zip tags).map fun x => startBags x.2 (fields.getD x.1 .none)) fun l ys hl => by
      rw [List.getElem?_map] at hl
      obtain ⟨⟨f, T⟩, hz, rfl⟩ := Option.map_eq_some_iff.mp hl
      rw [List.getElem?_zip_eq_some] at hz
      have hf := hlt f (List.mem_of_getElem? hz.1)
      have hitems : items l = (vs.getD f .none).items := by
        simp [items, List.getD_eq_getElem?_getD, hz.1]
      dsimp only
      rw [hitems]
      refine startBags_mem (hT T (List.mem_of_getElem? hz.2)) (hin l f T hz.1 hz.2) fun es hes => ?_
      obtain ⟨w, hw, hwe⟩ := hget f _ (List.getElem?_eq_getElem hf)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf, Option.getD_some] at hes
      rw [hes] at hwe
      simp only [eval] at hwe
      obtain ⟨ws, hws, hwe⟩ := bind_ok hwe
      cases hwe
      rw [List.getD_eq_getElem?_getD, hw]
      exact (evalAll_get hws).1
  have hblen : bags.length = S.lists.length := by rw [hblen]; simp [hlen]
  refine ⟨_, hsub _ (List.mem_map_of_mem hbags), ⟨rfl, rfl, rfl⟩,
    ⟨.entity r.name vs ds, fun _ => 0, S.made⟩, fun l => restMarked (items l), rfl, ?_, hS,
    fun f hf => by simpa [Value.toEnt, hvlen] using hlt f hf⟩
  constructor
  · exact ⟨_, vs, ds, rfl, evalDims_states hds⟩
  · rfl
  · simpa using hblen
  · intro l f hf
    have hitems : items l = (vs.getD f .none).items := by
      simp [items, List.getD_eq_getElem?_getD, hf]
    have hl : l < tags.length := by
      rw [hlen]; exact (List.getElem?_eq_some_iff.mp hf).1
    refine ⟨by simp [restMarked, hitems, Real.field, Value.toEnt], fun i w t m hw hz => ?_⟩
    simp only [Real.field, Value.toEnt] at hw
    simp only [restMarked, hitems, List.getElem?_map, hw, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hz
    obtain ⟨t', _, h'⟩ := hin l f _ hf (List.getElem?_eq_getElem hl) w (List.mem_of_getElem? hw)
    obtain ⟨n', fs', ds', rfl, _⟩ := h'
    exact ⟨n', fs', ds', rfl, hz.1⟩
  · intro l x hx d
    simp only [List.getElem?_map] at hx
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hx
    cases d with
    | false => exact hbag l b hb
    | true => intro t; simp [AList.bag, bagMark, count_restMarked]
  · intro j x hx; simp at hx
  · intro l i t j _ hz
    simp only [restMarked, List.getElem?_map] at hz
    obtain ⟨w, _, hw⟩ := Option.map_eq_some_iff.mp hz
    simp at hw
  · intro _ _ hv; simp at hv
  · exact Nat.le_refl _

end
end Entia.States
