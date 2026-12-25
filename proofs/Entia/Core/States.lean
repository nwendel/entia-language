import Entia.Core.Body
import Entia.Core.ExprMono
import Entia.Core.Types

/-!
# Following states through a body (SPEC.md §7.14.7)

The model checker runs a body on **abstract** values: of the aggregate it
knows the state of every dimension and which states the entities of each
owned list are in, of everything else nothing. This file says what an
abstract value stands for (`AVal.Holds`), reads expressions on them
(`aEval`), and proves that reading right (`aEval_sound`): whatever an
expression gives in a real run, its abstract value stands for it.

One thing is followed at a time, the **root**: an aggregate, or an entity
with owned lists of its own, at any depth. Both are the same to this file,
so what is checked of an aggregate and of an entity is one check.

Nothing here is trusted: a wrong definition would make a theorem below
fail, or leave it unable to say anything about a real run.
-/

namespace Entia.States
open Entia.Core Entia.Run

/-- What is known of a value. -/
inductive AVal where
  /-- Nothing. -/
  | any
  | bool (b : Bool)
  | int (n : Int)
  /-- The root, as it is now. -/
  | root
  /-- An entity in these states, one per dimension. -/
  | ent (states : List Nat)
  /-- The position of the entity in focus `j`. -/
  | pos (j : Nat)
  /-- Of this type and made outside the root, so every entity in it is as a
  constructor made it. -/
  | made (type : Ty)
  /-- An entity `name` made outside the root, in these states. -/
  | born (name : Name) (states : List Nat)
  deriving Repr, DecidableEq, Inhabited

/-- `all` (`every`) or `any` of `standard` with a lambda: what the lambda
gives of an item, from what is known of the item and then of the values the
function is given after its list. -/
structure Quant where
  every : Bool
  test : List AVal → AVal

/-- What a function does with the entities it is given. -/
structure Gives where
  /-- It changes none. -/
  plain : Bool := false
  /-- The parameters what it returns may have an entity of. Of the others
  it returns nothing, however it looks at them. -/
  keeps : List Nat := []
  /-- The slots that may have an entity of another parameter. -/
  strange : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- How entities are made outside the root: only by the literals of their
constructors. -/
structure Making where
  /-- What each function does with entities, by its place among the
  program's. -/
  gives : Nat → Gives := fun _ => {}
  /-- The owned lists of an entity: the field, and the entity it holds. -/
  owned : Name → List (Nat × Name) := fun _ => []
  /-- What the literals of an entity say: the states, and per owned list how
  many entities it has, where the literal shows it. -/
  starts : Name → List (List Nat × List (Option Nat)) := fun _ => []
  /-- The values and choices that never have an entity in them. -/
  dataNames : List Name := []

/-- Whether no value of a type has an entity in it, when none of a type of
`names` has. -/
def dataTy (names : List Name) : Ty → Bool
  | .bool | .int | .decimal | .string | .date | .instant => true
  | .list t | .option t => dataTy names t
  | .valueRef n | .choice n => names.contains n
  | .entityRef _ => false

def Making.data (M : Making) (t : Ty) : Bool := dataTy M.dataNames t

/-- How many items a list has, where its expression shows it. -/
def shownSize : Expr → Option Nat
  | .list items => some items.length
  | _ => none

/-- What a literal of an entity says of it. -/
def Making.literal (M : Making) (name : Name) (fields : List Expr) (dims : List (Nat × List Expr)) :
    List Nat × List (Option Nat) :=
  (dims.map (·.1), (M.owned name).map fun o => shownSize (fields.getD o.1 .none))

/-- What is known of the root: its states and, for a field that is an
owned list, the states its entities are in, each of them for some entity. -/
structure Known where
  states : List Nat
  lists : Nat → Option (List (List Nat)) := fun _ => none
  /-- The functions that ask something of every item of a list
  (`Quant`), by their place among the program's. -/
  quant : Nat → Option Quant := fun _ => none
  /-- The entity in focus `j`: the field its list is, and its states. -/
  focus : Nat → Option (Nat × List Nat) := fun _ => none
  /-- How entities are made outside the root. -/
  making : Making := {}
  /-- The type of an expression. -/
  infer : Expr → Option Ty := fun _ => none

/-- An entity (or an aggregate, as a value) in these states. -/
def InStates (states : List Nat) (v : Value) : Prop :=
  ∃ name fields dims, v = .entity name fields dims ∧ tagsOf dims = states

/-- What a real run holds for the root and for the positions in focus. -/
structure Real where
  root : Value
  at_ : Nat → Int
  /-- The values of a type that are made outside the root. -/
  made : Ty → Value → Prop := fun _ _ => True

/-- The value is one the abstract value stands for. -/
def AVal.Holds (R : Real) : AVal → Value → Prop
  | .any, _ => True
  | .bool b, v => v = .bool b
  | .int n, v => v = .int n
  | .root, v => v = R.root
  | .ent states, v => InStates states v
  | .pos j, v => v = .int (R.at_ j)
  | .made t, v => R.made t v
  | .born name states, v => InStates states v ∧ R.made (.entityRef name) v

/-- Values one by one: parameters or let slots, unknown ones left out. -/
def HoldAll (R : Real) (as : List AVal) (vs : List Value) : Prop :=
  ∀ k v, vs[k]? = some v → (as.getD k .any).Holds R v

/-- What is known of the root is true of it. -/
structure Known.Holds (K : Known) (R : Real) : Prop where
  states : InStates K.states R.root
  lists : ∀ f tags, K.lists f = some tags →
    (∀ v ∈ (R.root.toEnt.fields.getD f .none).items, ∃ t ∈ tags, InStates t v) ∧
      ∀ t ∈ tags, ∃ v ∈ (R.root.toEnt.fields.getD f .none).items, InStates t v
  focus : ∀ j f t, K.focus j = some (f, t) → ∃ (i : Nat) (v : Value), R.at_ j = i ∧
    (R.root.toEnt.fields.getD f .none).items[i]? = some v ∧ InStates t v

/-- The states an abstract value is known to be in. -/
def Known.of (K : Known) : AVal → Option (List Nat)
  | .root => some K.states
  | .ent states => some states
  | .born _ states => some states
  | _ => none

/-- The abstract value where the root is another one: the root here is an
entity in its states there. -/
def Known.seen (K : Known) : AVal → AVal
  | .root => .ent K.states
  | a => a

/-- `all`: true when it is of every one, false when it is false of one. -/
def aAll (rs : List AVal) : AVal :=
  if rs.any (· == .bool false) then .bool false
  else if rs.all (· == .bool true) then .bool true
  else .any

/-- `all` or `any` over items whose tests give `rs`, each of them for some
item. -/
def Quant.over (q : Quant) (rs : List AVal) : AVal :=
  if rs.any (· == .bool (!q.every)) then .bool (!q.every)
  else if rs.all (· == .bool q.every) then .bool q.every
  else .any

def aAnd : AVal → AVal → AVal
  | .bool false, _ => .bool false
  | _, .bool false => .bool false
  | .bool true, .bool true => .bool true
  | _, _ => .any

def aNot : AVal → AVal
  | .bool b => .bool (!b)
  | _ => .any

def aOr (a b : AVal) : AVal := aNot (aAnd (aNot a) (aNot b))

def aEqual : AVal → AVal → AVal
  | .int a, .int b => .bool (a == b)
  | .bool a, .bool b => .bool (a == b)
  | _, _ => .any

/-- The value of an expression, as far as it is known. -/
def aEval (K : Known) : List AVal → List AVal → Expr → AVal
  | _, _, .bool b => .bool b
  | _, _, .int n => .int n
  | ps, _, .param p => ps.getD p .any
  | _, ls, .letVal k => ls.getD k .any
  | ps, ls, .not e => aNot (aEval K ps ls e)
  | ps, ls, .and a b => aAnd (aEval K ps ls a) (aEval K ps ls b)
  | ps, ls, .or a b => aOr (aEval K ps ls a) (aEval K ps ls b)
  | ps, ls, .implies a b => aOr (aNot (aEval K ps ls a)) (aEval K ps ls b)
  | ps, ls, .equal a b => aEqual (aEval K ps ls a) (aEval K ps ls b)
  | ps, ls, .choose c thn els =>
    match aEval K ps ls c with
    | .bool true => aEval K ps ls thn
    | .bool false => aEval K ps ls els
    | _ =>
      let a := aEval K ps ls thn
      if a = aEval K ps ls els then a else .any
  | ps, ls, .entityState e d =>
    match K.of (aEval K ps ls e) with
    | some states => .int (states.getD d 0)
    | none => .any
  -- Setting fields moves nothing.
  | ps, ls, .entityWith e _ =>
    match K.of (aEval K ps ls e) with
    | some states => .ent states
    | none => .any
  | ps, ls, .entityMove e d t _ =>
    match K.of (aEval K ps ls e) with
    | some states => .ent (states.set d t)
    | none => .any
  | ps, ls, .listAll (.field e f) item =>
    if aEval K ps ls e = .root then
      match K.lists f with
      | some tags => aAll (tags.map fun t => aEval K (.ent t :: ps) ls item)
      | none => .any
    else .any
  | ps, ls, .call g (.field e f :: caps) =>
    if aEval K ps ls e = .root then
      match K.lists f, K.quant g with
      | some tags, some q =>
        let given := caps.map fun c => K.seen (aEval K ps ls c)
        q.over (tags.map fun t => q.test (.ent t :: given))
      | _, _ => .any
    else .any
  | ps, ls, .itemAt (.field e f) p =>
    if aEval K ps ls e = .root then
      match aEval K ps ls p with
      | .pos j =>
        match K.focus j with
        | some (f', t) => if f' = f then .ent t else .any
        | none => .any
      | _ => .any
    else .any
  | _, _, _ => .any

/-- The type of a value made outside the root, where it is known to be. -/
def AVal.type : AVal → Option Ty
  | .made t => some t
  | .born name _ => some (.entityRef name)
  | .bool _ => some .bool
  | .int _ | .pos _ => some .int
  | _ => none

def AVal.isMade (a : AVal) : Bool := a.type.isSome

mutual
/-- Whether an expression makes its value outside the root: of nothing but
values made there (the parameters `okP` and the slots `okL`), and no entity
changes its state. A part of another value counts too where its type `T`
has no entity in it, whatever it was read from, and a call has a type. -/
def outside (M : Making) (T : Expr → Option Ty) (okP okL : Nat → Bool) : Expr → Bool
  | .param p => okP p || (T (.param p)).any M.data
  | .letVal k => okL k || (T (.letVal k)).any M.data
  | .bool _ | .int _ | .text _ | .dec _ | .none | .neg .. | .not _ | .length _ | .trim _
  | .count _ | .isInt _ | .toInt _ | .isNone _ | .distinct .. | .isCase .. | .entityState .. | .join _
  | .arith .. | .order .. | .textBefore .. | .equal .. | .and .. | .or .. | .implies .. | .remainder ..
  | .listFind .. | .listAll .. => true
  | .some e | .shape e _ _ | .held e | .inCase _ _ _ e | .caseOf _ e
  | .listRemoveAt e _ => outside M T okP okL e
  | .field e f => outside M T okP okL e || (T (.field e f)).any M.data
  | .stateField e d s i => outside M T okP okL e || (T (.stateField e d s i)).any M.data
  | .itemAt e p => outside M T okP okL e || (T (.itemAt e p)).any M.data
  | .entity n fs ds =>
    (M.starts n).contains (M.literal n fs ds) && outsideAll M T okP okL fs && outsideDims M T okP okL ds
  | .list es | .record _ es => outsideAll M T okP okL es
  | .call f es =>
    ((M.gives f).plain && (T (.call f es)).isSome && outsideKept M T okP okL (fun k => (M.gives f).keeps.contains k) es) ||
      (T (.call f es)).any M.data
  | .withFields e fs => outside M T okP okL e && outsideFields M T okP okL fs
  | .entityWith .. | .entityMove .. | .listUpdate .. => false
  | .append a b | .orElse _ a b | .choose _ a b => outside M T okP okL a && outside M T okP okL b
  | .listMap a item =>
    outside M (fun _ => none) (fun p => if p = 0 then outside M T okP okL a else okP (p - 1)) okL item
def outsideAll (M : Making) (T : Expr → Option Ty) (okP okL : Nat → Bool) : List Expr → Bool
  | [] => true
  | e :: es => outside M T okP okL e && outsideAll M T okP okL es
def outsideKept (M : Making) (T : Expr → Option Ty) (okP okL keeps : Nat → Bool) : List Expr → Bool
  | [] => true
  | e :: es =>
    (!keeps 0 || outside M T okP okL e) && outsideKept M T okP okL (fun k => keeps (k + 1)) es
def outsideFields (M : Making) (T : Expr → Option Ty) (okP okL : Nat → Bool) : List (Nat × Expr) → Bool
  | [] => true
  | (_, e) :: es => outside M T okP okL e && outsideFields M T okP okL es
def outsideDims (M : Making) (T : Expr → Option Ty) (okP okL : Nat → Bool) : List (Nat × List Expr) → Bool
  | [] => true
  | (_, es) :: ds => outsideAll M T okP okL es && outsideDims M T okP okL ds
end

/-- Whether an expression makes its value outside the root, from what is
known of the parameters and the slots, and the types `infer` finds. -/
def makes (M : Making) (infer : Expr → Option Ty) (ps ls : List AVal) (e : Expr) : Bool :=
  outside M infer (fun p => (ps.getD p .any).isMade) (fun k => (ls.getD k .any).isMade) e

/-- The type of an expression that makes its value outside the root. -/
def madeType (K : Known) (ps ls : List AVal) (e : Expr) : Option Ty :=
  if makes K.making K.infer ps ls e then K.infer e else none

/-- The value of an expression as far as it is known, with whether it was
made outside the root. -/
def aVal (K : Known) (ps ls : List AVal) (e : Expr) : AVal :=
  match aEval K ps ls e with
  | .any =>
    match madeType K ps ls e with
    | some t => .made t
    | none => .any
  | .ent states =>
    match madeType K ps ls e with
    | some (.entityRef name) => .born name states
    | _ => .ent states
  | a => a

/-! ## Proof -/

theorem Known.of_holds {K : Known} {R : Real} (hK : K.Holds R) {a : AVal} {v : Value}
    {states : List Nat} (ha : a.Holds R v) (h : K.of a = some states) : InStates states v := by
  cases a <;> simp [Known.of] at h
  · subst h; rw [show v = R.root from ha]; exact hK.states
  · subst h; exact ha
  · subst h; exact ha.1

theorem aNot_sound {R : Real} {a : AVal} {b : Bool} (h : a.Holds R (.bool b)) :
    (aNot a).Holds R (.bool (!b)) := by
  cases a <;> simp [aNot, AVal.Holds] at h ⊢
  exact h

theorem aAnd_sound {R : Real} {x y : AVal} {a b : Bool} (hx : x.Holds R (.bool a))
    (hy : a = true → y.Holds R (.bool b)) : (aAnd x y).Holds R (.bool (a && b)) := by
  cases a
  · unfold aAnd; split <;> simp_all [AVal.Holds]
  · have hy := hy rfl
    unfold aAnd; split <;> simp_all [AVal.Holds]

theorem aOr_sound {R : Real} {x y : AVal} {a b : Bool} (hx : x.Holds R (.bool a))
    (hy : a = false → y.Holds R (.bool b)) : (aOr x y).Holds R (.bool (a || b)) := by
  have h := aNot_sound (aAnd_sound (aNot_sound hx) (b := !b) fun h =>
    aNot_sound (hy (by simpa using h)))
  simpa [aOr, Bool.not_and] using h

theorem aEqual_sound {R : Real} {x y : AVal} {v w : Value} (hx : x.Holds R v)
    (hy : y.Holds R w) : (aEqual x y).Holds R (.bool (Value.eq v w)) := by
  unfold aEqual; split <;> simp_all [AVal.Holds, Value.eq]

theorem HoldAll.cons {R : Real} {a : AVal} {as : List AVal} {v : Value} {vs : List Value}
    (h : a.Holds R v) (hs : HoldAll R as vs) : HoldAll R (a :: as) (v :: vs) := by
  intro k w hw
  cases k with
  | zero => simp at hw; subst hw; simpa using h
  | succ k => simpa using hs k w (by simpa using hw)

theorem mapM_ok {α β : Type} {f : α → Except Failure β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys →
      (∀ x ∈ xs, ∃ y ∈ ys, f x = .ok y) ∧ ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y
  | [], ys, h => by
    simp [pure, Except.pure] at h; subst h; simp
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨zs, hzs, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨h1, h2⟩ := mapM_ok hzs
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨y, by simp, hy⟩
      · obtain ⟨b, hb, h⟩ := h1 a ha; exact ⟨b, by simp [hb], h⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨x, by simp, hy⟩
      · obtain ⟨a, ha, h⟩ := h2 b hb; exact ⟨a, by simp [ha], h⟩

/-- `allTrue` gives whether all are true, and they are all `Bool`s. -/
theorem allTrue_ok : ∀ {vs : List Value} {v : Value}, allTrue vs = .ok v →
    ∃ b, v = .bool b ∧ (∀ w ∈ vs, ∃ c, w = .bool c) ∧ (b = true ↔ ∀ w ∈ vs, w = .bool true)
  | [], v, h => by simp [allTrue] at h; exact ⟨true, h.symm, by simp, by simp⟩
  | w :: ws, v, h => by
    cases w <;> simp only [allTrue] at h <;> try cases h
    rename_i c
    split at h
    case h_2 => cases h
    rename_i b hx
    obtain ⟨b', hb', hb, hiff⟩ := allTrue_ok hx
    cases hb'
    simp only [Except.ok.injEq] at h
    refine ⟨c && b, h.symm, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨c, rfl⟩
      · exact hb w hw
    · simp [hiff]

theorem InStates.stateOf {states : List Nat} {v : Value} (h : InStates states v) (d : Nat) :
    Entia.Run.stateOf v.toEnt.dims d = states.getD d 0 := by
  obtain ⟨n, fs, ds, rfl, rfl⟩ := h
  exact stateOf_eq ds d

theorem aAll_sound {R : Real} {rs : List AVal} {vs : List Value} {v : Value}
    (hv : allTrue vs = .ok v) (h1 : ∀ w ∈ vs, ∃ r ∈ rs, r.Holds R w)
    (h2 : ∀ r ∈ rs, ∃ w ∈ vs, r.Holds R w) : (aAll rs).Holds R v := by
  obtain ⟨b, rfl, hb, hiff⟩ := allTrue_ok hv
  unfold aAll
  split
  · rename_i h
    obtain ⟨r, hr, hrb⟩ := List.any_eq_true.mp h
    obtain ⟨w, hw, hrw⟩ := h2 r hr
    rw [beq_iff_eq] at hrb; subst hrb
    cases b with
    | false => rfl
    | true => have := hiff.mp rfl w hw; rw [this] at hrw; cases hrw
  · split
    · rename_i h
      have : b = true := hiff.mpr fun w hw => by
        obtain ⟨r, hr, hrw⟩ := h1 w hw
        have := List.all_eq_true.mp h r hr
        rw [beq_iff_eq] at this; subst this; exact hrw
      subst this; rfl
    · trivial

/-- What a `Quant` says of the function `call` runs: when it gives `every`,
the test gives `every` of every item; when it gives the opposite, the test
gives that of some item. -/
def Quant.Sound (q : Quant) (run : List Value → Except Failure Value) : Prop :=
  ∀ (R : Real) (l : Value) (as : List AVal) (vs : List Value) (v : Value),
    HoldAll R as vs → run (l :: vs) = .ok v → ∃ b, v = .bool b ∧
      (b = q.every → ∀ x ∈ l.items, ∀ a : AVal, a.Holds R x →
        (q.test (a :: as)).Holds R (.bool q.every)) ∧
      (b = !q.every → ∃ x ∈ l.items, ∀ a : AVal, a.Holds R x →
        (q.test (a :: as)).Holds R (.bool (!q.every)))

/-- Every `Quant` a checker reads calls by is right. -/
def Quants (quant : Nat → Option Quant) (call : Nat → List Value → Except Failure Value) : Prop :=
  ∀ g q, quant g = some q → q.Sound (call g)

theorem evalAll_holds {call : Nat → List Value → Except Failure Value} {R : Real}
    {params lets : List Value} {f : Expr → AVal} :
    ∀ {es : List Expr} {vs : List Value},
      (∀ e ∈ es, ∀ v, eval call params lets e = .ok v → (f e).Holds R v) →
      evalAll call params lets es = .ok vs → HoldAll R (es.map f) vs
  | [], vs, _, h => by
    simp [evalAll] at h; subst h; intro k v hv; simp at hv
  | e :: es, vs, hf, h => by
    simp only [evalAll] at h
    obtain ⟨v, hv, h⟩ := bind_ok h
    obtain ⟨ws, hws, h⟩ := bind_ok h
    cases h
    exact HoldAll.cons (hf e (by simp) v hv)
      (evalAll_holds (fun e he => hf e (List.mem_cons_of_mem _ he)) hws)

theorem Known.seen_holds {K : Known} {R : Real} (hK : K.Holds R) {a : AVal} {v : Value}
    (h : a.Holds R v) : (K.seen a).Holds R v := by
  cases a with
  | root => cases h; exact hK.states
  | _ => exact h

/-- **Reading on abstract values is right**: what an expression gives in a
real run, its abstract value stands for. -/
theorem aEval_sound {call : Nat → List Value → Except Failure Value} {K : Known} {R : Real}
    (hK : K.Holds R) (hq : Quants K.quant call) (e : Expr) (ps ls : List AVal) :
    ∀ {params lets : List Value} {v : Value}, HoldAll R ps params → HoldAll R ls lets →
      eval call params lets e = .ok v → (aEval K ps ls e).Holds R v := by
  fun_induction aEval K ps ls e with
  | case1 => intro _ _ v _ _ h; simp [eval] at h; exact h.symm
  | case2 => intro _ _ v _ _ h; simp [eval] at h; exact h.symm
  | case3 ps ls p =>
    intro params _ v hp _ h
    simp only [eval] at h
    split at h
    · rename_i w hw; cases h; exact hp p _ hw
    · cases h
  | case4 ps ls k =>
    intro _ lets v _ hl h
    simp only [eval] at h
    split at h
    · rename_i w hw; cases h; exact hl k _ hw
    · cases h
  | case5 ps ls e ih =>
    intro params lets v hp hl h
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h
    · cases h; exact aNot_sound (ih hp hl hx)
    · cases h
  | case6 ps ls a b iha ihb =>
    intro params lets v hp hl h
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    have ha := iha hp hl hx
    split at h
    · cases h
      simpa using aAnd_sound (b := false) ha (fun h => by cases h)
    · obtain ⟨y, hy, h⟩ := bind_ok h
      split at h
      · cases h
        simpa using aAnd_sound ha (fun _ => ihb hp hl hy)
      · cases h
    · cases h
  | case7 ps ls a b iha ihb =>
    intro params lets v hp hl h
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    have ha := iha hp hl hx
    split at h
    · cases h
      simpa using aOr_sound (b := true) ha (fun h => by cases h)
    · obtain ⟨y, hy, h⟩ := bind_ok h
      split at h
      · cases h
        simpa using aOr_sound ha (fun _ => ihb hp hl hy)
      · cases h
    · cases h
  | case8 ps ls a b iha ihb =>
    intro params lets v hp hl h
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    have ha := iha hp hl hx
    split at h
    · cases h
      simpa using aOr_sound (b := true) (aNot_sound ha) (fun h => by cases h)
    · obtain ⟨y, hy, h⟩ := bind_ok h
      split at h
      · cases h
        simpa using aOr_sound (aNot_sound ha) (fun _ => ihb hp hl hy)
      · cases h
    · cases h
  | case9 ps ls a b iha ihb =>
    intro params lets v hp hl h
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    cases h
    exact aEqual_sound (iha hp hl hx) (ihb hp hl hy)
  | case10 ps ls c thn els hc ihc iht =>
    intro params lets v hp hl h
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    have := ihc hp hl hx
    rw [hc] at this
    cases this
    exact iht hp hl h
  | case11 ps ls c thn els hc ihc ihe =>
    intro params lets v hp hl h
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    have := ihc hp hl hx
    rw [hc] at this
    cases this
    exact ihe hp hl h
  | case12 =>
    rename_i hsame _ _ _ iht ihe
    intro params lets v hp hl h
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h
    · exact iht hp hl h
    · rw [show _ = _ from hsame]; exact ihe hp hl h
    · cases h
  | case14 ps ls e d states hs ih =>
    intro params lets v hp hl h
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    cases h
    exact congrArg (fun n : Nat => Value.int n) ((Known.of_holds hK (ih hp hl hx) hs).stateOf d)
  | case16 ps ls e fields states hs ih =>
    intro params lets v hp hl h
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨cs, _, h⟩ := bind_ok h
    cases h
    obtain ⟨n, fs, ds, rfl, rfl⟩ := Known.of_holds hK (ih hp hl hx) hs
    exact ⟨_, _, ds, rfl, rfl⟩
  | case18 ps ls e d t fields states hs ih =>
    intro params lets v hp hl h
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨held, _, h⟩ := bind_ok h
    cases h
    obtain ⟨n, fs, ds, rfl, rfl⟩ := Known.of_holds hK (ih hp hl hx) hs
    exact ⟨_, _, _, rfl, by simp [Value.toEnt, tagsOf, List.map_set]⟩
  | case20 ps ls e f item he tags ht ihe ihi =>
    intro params lets v hp hl h
    rw [eval] at h
    obtain ⟨l, hlist, h'⟩ := bind_ok h
    obtain ⟨vs, hvs, hres⟩ := bind_ok h'
    clear h h'
    -- The list is the root's.
    have hroot : l = R.root.toEnt.fields.getD f .none := by
      simp only [eval] at hlist
      obtain ⟨x, hx, hlist⟩ := bind_ok hlist
      have := ihe hp hl hx
      rw [he] at this
      obtain ⟨n, fs, ds, hr, _⟩ := hK.states
      rw [show x = R.root from this, hr] at hlist
      rw [hr]
      simp only [Except.ok.injEq, pure, Except.pure] at hlist
      exact hlist.symm
    subst hroot
    obtain ⟨hin, hall⟩ := hK.lists f tags ht
    obtain ⟨h1, h2⟩ := mapM_ok hvs
    refine aAll_sound hres (fun w hw => ?_) (fun r hr => ?_)
    · obtain ⟨x, hx, hxw⟩ := h2 w hw
      obtain ⟨t, htm, hxt⟩ := hin x hx
      exact ⟨_, List.mem_map_of_mem htm, ihi t (HoldAll.cons hxt hp) hl hxw⟩
    · obtain ⟨t, htm, rfl⟩ := List.mem_map.mp hr
      obtain ⟨x, hx, hxt⟩ := hall t htm
      obtain ⟨w, hw, hxw⟩ := h1 x hx
      exact ⟨w, hw, ihi t (HoldAll.cons hxt hp) hl hxw⟩
  | case23 ps ls g e f caps he tags q hg ht ihe ihc =>
    intro params lets v hp hl h
    rw [eval, evalAll] at h
    obtain ⟨vs, hvs, hrun⟩ := bind_ok h
    obtain ⟨l, hlist, h'⟩ := bind_ok hvs
    obtain ⟨cs, hcs, hres⟩ := bind_ok h'
    cases hres
    clear h hvs h'
    have hroot : l = R.root.toEnt.fields.getD f .none := by
      simp only [eval] at hlist
      obtain ⟨x, hx, hlist⟩ := bind_ok hlist
      have := ihe hp hl hx
      rw [he] at this
      obtain ⟨n, fs, ds, hr, _⟩ := hK.states
      rw [show x = R.root from this, hr] at hlist
      rw [hr]
      simp only [Except.ok.injEq, pure, Except.pure] at hlist
      exact hlist.symm
    subst hroot
    obtain ⟨hin, hall⟩ := hK.lists f tags ht
    obtain ⟨b, rfl, h1, h2⟩ := hq g q hg R _ (caps.map fun c => K.seen (aEval K ps ls c)) cs v
      (evalAll_holds (fun c hc v hv => Known.seen_holds hK (ihc c hc hp hl hv)) hcs) hrun
    show (q.over (tags.map fun t =>
      q.test (.ent t :: caps.map fun c => K.seen (aEval K ps ls c)))).Holds R (.bool b)
    unfold Quant.over
    split
    · rename_i hs
      obtain ⟨r, hr, hrb⟩ := List.any_eq_true.mp hs
      obtain ⟨t, htm, rfl⟩ := List.mem_map.mp hr
      rw [beq_iff_eq] at hrb
      obtain ⟨x, hx, hxt⟩ := hall t htm
      by_cases hb : b = q.every
      · have := h1 hb x hx (.ent t) hxt
        rw [hrb] at this
        simp [AVal.Holds] at this
      · cases b <;> cases hqe : q.every <;> simp_all [AVal.Holds]
    · split
      · rename_i hs
        by_cases hb : b = q.every
        · subst hb; rfl
        · obtain ⟨x, hx, hxa⟩ := h2 (by cases b <;> cases hqe : q.every <;> simp_all)
          obtain ⟨t, htm, hxt⟩ := hin x hx
          have hr := List.all_eq_true.mp hs _ (List.mem_map_of_mem htm)
          rw [beq_iff_eq] at hr
          have := hxa (.ent t) hxt
          rw [hr] at this
          simp [AVal.Holds] at this
      · trivial
  | case26 ps ls e p he j hj f t hf ihe ihp =>
    intro params lets v hp hl h
    rw [eval] at h
    obtain ⟨l, hlist, h⟩ := bind_ok h
    obtain ⟨q, hq, h⟩ := bind_ok h
    have hroot : l = R.root.toEnt.fields.getD f .none := by
      simp only [eval] at hlist
      obtain ⟨x, hx, hlist⟩ := bind_ok hlist
      have := ihe hp hl hx
      rw [he] at this
      obtain ⟨n, fs, ds, hr, _⟩ := hK.states
      rw [show x = R.root from this, hr] at hlist
      rw [hr]
      simp only [Except.ok.injEq, pure, Except.pure] at hlist
      exact hlist.symm
    subst hroot
    have hq' := ihp hp hl hq
    rw [hj] at hq'
    obtain ⟨i, w, hat, hw, hstates⟩ := hK.focus j f t hf
    rw [show q = .int (R.at_ j) from hq', hat] at h
    split at h
    case h_2 => cases h
    rename_i vs n hvs hn
    cases hn
    split at h
    case isFalse => cases h
    split at h
    case h_2 => cases h
    rename_i w' hw'
    cases h
    rw [hvs] at hw
    simp only [Value.items] at hw
    rw [show v = w by simpa [hw] using hw'.symm]
    exact hstates
  | _ => intros; trivial

end Entia.States
