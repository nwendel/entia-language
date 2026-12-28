import Entia.Core.Commands
import Entia.Core.ExprMono
import Entia.Core.Types

/-!
# What is made outside an aggregate (SPEC.md §7.14.3)

An entity that a body puts in an aggregate was made outside it: by its own
constructor, in the caller or in the body, and handed on by functions. No
function changes an entity, so it is still in a state it may start in, and
so is every entity in it. The proofs of the compiler take that of every
entity an action is given. `outside_eval` proves it of every value an
expression makes of such values (`Outside`), `call_outside` of the functions
of a program, and `Program.made_outside` of what a command keeps in a `let`;
the audit (§12.7) checks that a program is one they say it of.
-/

namespace Entia.Made
open Entia.Core Entia.Run Entia.Types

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

/-- How entities are made outside every aggregate: only by the literals of their
constructors. -/
structure Making where
  /-- What each function does with entities, by its place among the
  program's. -/
  gives : Nat → Gives := fun _ => {}
  /-- The owned lists of an entity: the field, and the entity it holds. -/
  owned : Name → List (Nat × Name) := fun _ => []
  /-- What the literals of an entity say: per dimension the states it may start
  in, and per owned list how many entities it has, where the literal shows
  it. -/
  starts : Name → List (List (List Nat) × List (Option Nat)) := fun _ => []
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

/-- Whether an expression is a start state, or a choice between some. -/
def isState : Expr → Bool
  | .inCase _ _ _ (.record _ _) => true
  | .choose _ a b => isState a && isState b
  | _ => false

/-- The states a start state may be, each once. -/
def statesOf : Expr → List Nat
  | .inCase _ i _ (.record _ _) => [i]
  | .choose _ a b => statesOf a ++ (statesOf b).filter fun i => !(statesOf a).contains i
  | _ => []

/-- How many entities the literal of an entity shows in each owned list. -/
def Making.sizes (M : Making) (name : Name) (fields : List Expr) : List (Option Nat) :=
  (M.owned name).map fun o => shownSize (fields.getD o.1 .none)

/-- What a literal of an entity says of it. -/
def Making.literal (M : Making) (name : Name) (fields dims : List Expr) :
    List (List Nat) × List (Option Nat) :=
  (dims.map statesOf, M.sizes name fields)

/-- Each is one of those at its place. -/
def OneOfEach : List Nat → List (List Nat) → Prop
  | [], [] => True
  | i :: is, may :: rest => i ∈ may ∧ OneOfEach is rest
  | _, _ => False

/-- What the type checker knows where an expression stands: the types of its
parameters and slots, and the slots that hold something. -/
structure Known where
  env : Env
  d : Nat → Bool
  Γ : Ctx

/-- The type the checker finds. -/
def typeIn (T : Option Known) (e : Expr) : Option Ty := T.bind fun k => infer k.env k.d k.Γ e none

/-- What is known in the item of a `once` that works out `e`, of type `s`. -/
def under (T : Option Known) (s : Ty) (e : Expr) : Option Known := T.bind fun k =>
  if infer k.env k.d k.Γ e (some s) = some s then some { k with Γ := { k.Γ with params := s :: k.Γ.params } } else none

/-- What is known in the item of a `listMap` over `e`, a list of `s`. -/
def underItem (T : Option Known) (s : Ty) (e : Expr) : Option Known := T.bind fun k =>
  if infer k.env k.d k.Γ e (some (.list s)) = some (.list s) then
    some { k with Γ := { k.Γ with params := s :: k.Γ.params } }
  else none

mutual
/-- Whether an expression makes its value outside every aggregate: of nothing but
values made there (the parameters `okP` and the slots `okL`), and no entity
changes its state. A part of another value counts too where its type in `T`
has no entity in it, whatever it was read from, and a call has a type. -/
def outside (M : Making) (T : Option Known) (okP okL : Nat → Bool) : Expr → Bool
  | .param p => okP p || (typeIn T (.param p)).any M.data
  | .letVal k => okL k || (typeIn T (.letVal k)).any M.data
  | .bool _ | .int _ | .text _ | .dec _ | .none | .neg .. | .not _ | .length _ | .trim _
  | .count _ | .isInt _ | .toInt _ | .isNone _ | .distinct .. | .isCase .. | .entityState .. | .join _
  | .arith .. | .order .. | .textBefore .. | .equal .. | .and .. | .or .. | .implies .. | .remainder ..
  | .listFind .. | .listAll .. => true
  | .some e | .shape e _ _ | .held e | .inCase _ _ _ e | .caseOf _ e
  | .listRemoveAt e _ => outside M T okP okL e
  | .field e f => outside M T okP okL e || (typeIn T (.field e f)).any M.data
  | .stateField e d s i => outside M T okP okL e || (typeIn T (.stateField e d s i)).any M.data
  | .itemAt e p => outside M T okP okL e || (typeIn T (.itemAt e p)).any M.data
  | .entity n fs ds =>
    ds.all isState && (M.starts n).contains (M.literal n fs ds) && outsideAll M T okP okL fs &&
      outsideAll M T okP okL ds
  | .list es | .record _ es => outsideAll M T okP okL es
  | .call f es =>
    ((M.gives f).plain && (typeIn T (.call f es)).isSome && outsideKept M T okP okL (fun k => (M.gives f).keeps.contains k) es) ||
      (typeIn T (.call f es)).any M.data
  | .withFields e fs => outside M T okP okL e && outsideFields M T okP okL fs
  | .entityWith .. | .entityMove .. | .listUpdate .. => false
  | .append a b | .orElse _ a b | .choose _ a b => outside M T okP okL a && outside M T okP okL b
  | .listMap s _ a item =>
    outside M (underItem T s a) (fun p => if p = 0 then outside M T okP okL a else okP (p - 1)) okL item
  | .once s a item =>
    outside M (under T s a) (fun p => if p = 0 then outside M T okP okL a else okP (p - 1)) okL item
def outsideAll (M : Making) (T : Option Known) (okP okL : Nat → Bool) : List Expr → Bool
  | [] => true
  | e :: es => outside M T okP okL e && outsideAll M T okP okL es
def outsideKept (M : Making) (T : Option Known) (okP okL keeps : Nat → Bool) : List Expr → Bool
  | [] => true
  | e :: es =>
    (!keeps 0 || outside M T okP okL e) && outsideKept M T okP okL (fun k => keeps (k + 1)) es
def outsideFields (M : Making) (T : Option Known) (okP okL : Nat → Bool) : List (Nat × Expr) → Bool
  | [] => true
  | (_, e) :: es => outside M T okP okL e && outsideFields M T okP okL es
end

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

theorem evalAll_get {params lets : List Value} : ∀ {es : List Expr} {vs : List Value},
    (evalAll call params lets es : Except Failure _) = .ok vs → vs.length = es.length ∧
      ∀ (i : Nat) (e : Expr), es[i]? = some e → ∃ v, vs[i]? = some v ∧ (eval call params lets e : Except Failure _) = .ok v
  | [], vs, h => by simp [evalAll, pure, Except.pure] at h; subst h; simp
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

/-- A start state is one of those it may be. -/
theorem state_is {params lets : List Value} : ∀ {e : Expr} {v : Value}, isState e = true →
    (eval call params lets e : Except Failure _) = .ok v → v.state.1 ∈ statesOf e
  | .inCase _ i _ (.record _ es), v, _, h => by
    simp only [eval] at h
    obtain ⟨w, hw, h⟩ := bind_ok h
    obtain ⟨vs, hvs, hw⟩ := bind_ok hw
    cases hw; cases h
    simp [statesOf, Value.state]
  | .choose c a b, v, hs, h => by
    simp only [isState, Bool.and_eq_true] at hs
    simp only [eval] at h
    obtain ⟨w, hw, h⟩ := bind_ok h
    have : v.state.1 ∈ statesOf a ∨ v.state.1 ∈ statesOf b := by
      split at h
      · exact .inl (state_is hs.1 h)
      · exact .inr (state_is hs.2 h)
      · cases h
    by_cases ha : v.state.1 ∈ statesOf a
    · simp [statesOf, ha]
    · simp [statesOf, ha, this.resolve_left ha]

/-- A new entity starts in one of the ways its literal says. -/
theorem starts_way {params lets : List Value} : ∀ {ds : List Expr} {ws : List Value}, ds.all isState = true →
    (evalAll call params lets ds : Except Failure _) = .ok ws → OneOfEach (tagsOf (ws.map Value.state)) (ds.map statesOf)
  | [], ws, _, h => by simp [evalAll, pure, Except.pure] at h; subst h; simp [OneOfEach, tagsOf]
  | e :: es, ws, hs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hs
    simp only [evalAll] at h
    obtain ⟨v, hv, h⟩ := bind_ok h
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    cases h
    exact ⟨state_is hs.1 hv, starts_way hs.2 hvs⟩

/-- The entity is as one of the literals of its name says. -/
def Making.Fresh (M : Making) (n : Name) (fs : List Value) (ds : List DimVal) : Prop :=
  ∃ x ∈ M.starts n, OneOfEach (tagsOf ds) x.1 ∧ x.2.length = (M.owned n).length ∧
    ∀ (l k : Nat) (o : Nat × Name), (M.owned n)[l]? = some o → x.2[l]? = some (some k) →
      (fs.getD o.1 .none).items.length = k

/-- Every entity in the value is in states it may start in. -/
inductive Outside (M : Making) : Value → Prop
  | bool (b : Bool) : Outside M (.bool b)
  | int (n : Int) : Outside M (.int n)
  | text (s : String) : Outside M (.text s)
  | dec (s : String) : Outside M (.dec s)
  | none : Outside M .none
  | some {v : Value} : Outside M v → Outside M (.some v)
  | list {vs : List Value} : (∀ w ∈ vs, Outside M w) → Outside M (.list vs)
  | record (n : Name) {vs : List Value} : (∀ w ∈ vs, Outside M w) → Outside M (.record n vs)
  | case (n : Name) (i : Nat) {v : Value} : Outside M v → Outside M (.case n i v)
  | entity {n : Name} {fs : List Value} {ds : List DimVal} {holder : Holder} : M.Fresh n fs ds →
      (∀ w ∈ fs, Outside M w) → (∀ d ∈ ds, ∀ w ∈ d.2, Outside M w) → Outside M (.entity n fs ds holder)

theorem Outside.items {M : Making} {v : Value} (h : Outside M v) :
    ∀ w ∈ v.items, Outside M w := by
  cases h <;> simp_all [Value.items]

theorem Outside.fields {M : Making} {v : Value} (h : Outside M v) :
    ∀ w ∈ v.toEnt.fields, Outside M w := by
  cases h <;> simp_all [Value.toEnt]

theorem Outside.dims {M : Making} {v : Value} (h : Outside M v) :
    ∀ d ∈ v.toEnt.dims, ∀ w ∈ d.2, Outside M w := by
  cases h
  case entity h => exact h
  all_goals intro d hd; simp [Value.toEnt] at hd

theorem Outside.state {M : Making} {v : Value} (h : Outside M v) : ∀ w ∈ v.state.2, Outside M w := by
  cases h
  case case h => cases h <;> simp_all [Value.state]
  all_goals simp [Value.state]

theorem pickFields_mem {fields : List Value} : ∀ {is : List Nat} {vs : List Value},
    pickFields fields is = some vs → ∀ w ∈ vs, w ∈ fields
  | [], vs, h, w, hw => by simp [pickFields] at h; subst h; cases hw
  | i :: is, vs, h, w, hw => by
    simp only [pickFields] at h
    split at h
    · rename_i v vs' hv hvs
      cases h
      rcases List.mem_cons.mp hw with rfl | hw
      · exact List.mem_of_getElem? hv
      · exact pickFields_mem hvs w hw
    · cases h

theorem replaceFields_mem : ∀ {cs : List (Nat × Value)} {fields : List Value},
    ∀ w ∈ replaceFields fields cs, w ∈ fields ∨ ∃ c ∈ cs, c.2 = w
  | [], _, w, hw => Or.inl hw
  | (i, v) :: cs, fields, w, hw => by
    rcases replaceFields_mem (cs := cs) w hw with h | ⟨c, hc, h⟩
    · rcases List.mem_or_eq_of_mem_set h with h | rfl
      · exact Or.inl h
      · exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc, h⟩

/-- What `Making.dataNames` says is so: a value of them has only fields, and
a choice only cases, without an entity. -/
def Making.dataOk (M : Making) (env : Env) : Bool :=
  M.dataNames.all fun n => ((env.fields n).getD []).all M.data && ((env.cases n).getD []).all M.data

mutual
/-- **A value of a type without entities has none**, so it is made
outside. -/
theorem data_outside {M : Making} {env : Env} (hd : M.dataOk env = true) :
    ∀ {v : Value} {t : Ty}, HasTy env v t → M.data t = true → Outside M v
  | _, _, .bool _, _ => .bool _
  | _, _, .int _, _ => .int _
  | _, _, .text _, _ => .text _
  | _, _, .date _, _ => .text _
  | _, _, .instant _, _ => .text _
  | _, _, .dec _, _ => .dec _
  | _, _, .none _, _ => .none
  | _, _, .some h, ht => .some (data_outside hd h (by simpa [Making.data, dataTy] using ht))
  | _, _, .list h, ht => .list (data_all hd h (by simpa [Making.data, dataTy] using ht))
  | _, _, .record hf h, ht => .record _ (data_each hd h (by
      have := List.all_eq_true.mp hd _ (by simpa [Making.data, dataTy] using ht)
      simp only [hf, Option.getD_some, Bool.and_eq_true] at this
      exact this.1))
  | _, _, .case hc hi h, ht => .case _ _ (data_outside hd h (by
      have := List.all_eq_true.mp hd _ (by simpa [Making.data, dataTy] using ht)
      simp only [hc, Option.getD_some, Bool.and_eq_true] at this
      exact List.all_eq_true.mp this.2 _ (List.mem_of_getElem? hi)))
  | _, _, .entity _ _ _, ht => by simp [Making.data, dataTy] at ht

theorem data_all {M : Making} {env : Env} (hd : M.dataOk env = true) :
    ∀ {vs : List Value} {t : Ty}, HasTyAll env vs t → M.data t = true → ∀ w ∈ vs, Outside M w
  | _, _, .nil _, _, _, hw => by cases hw
  | _, _, .cons h hs, ht, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact data_outside hd h ht
    · exact data_all hd hs ht w hw

theorem data_each {M : Making} {env : Env} (hd : M.dataOk env = true) :
    ∀ {vs : List Value} {ts : List Ty}, HasTys env vs ts → ts.all M.data = true →
      ∀ w ∈ vs, Outside M w
  | _, _, .nil, _, _, hw => by cases hw
  | _, _, .cons h hs, ht, w, hw => by
    simp only [List.all_cons, Bool.and_eq_true] at ht
    rcases List.mem_cons.mp hw with rfl | hw
    · exact data_outside hd h ht.1
    · exact data_each hd hs ht.2 w hw
end

section
variable {call : Nat → List Value → Except Failure Value} {M : Making} {env : Env}

/-- The values with these places are made outside. -/
def Given (M : Making) (ok : Nat → Bool) (vs : List Value) : Prop :=
  ∀ k v, vs[k]? = some v → ok k = true → Outside M v

theorem Given.cons {M : Making} {ok : Nat → Bool} {b : Bool} {vs : List Value} {v : Value}
    (hv : b = true → Outside M v) (h : Given M ok vs) :
    Given M (fun p => if p = 0 then b else ok (p - 1)) (v :: vs) := by
  intro k w hw hk
  cases k with
  | zero => simp at hw; subst hw; exact hv (by simpa using hk)
  | succ k => exact h k w (by simpa using hw) (by simpa using hk)

/-- What the functions `call` runs give is made outside when the arguments
they give something of are. -/
def Hands (env : Env) (M : Making) (call : Nat → List Value → Except Failure Value) : Prop :=
  ∀ f args ps r v, (M.gives f).plain = true → env.sigs[f]? = some (ps, r) → HasTys env args ps →
    Given M (fun k => (M.gives f).keeps.contains k) args → call f args = .ok v → Outside M v

/-- The types `T` finds are those of the values here. -/
def Typed (env : Env) (call : Nat → List Value → Except Failure Value) (T : Option Known)
    (params lets : List Value) : Prop :=
  ∀ k, T = some k → k.env = env ∧ CallOk env call ∧ HasTys env params k.Γ.params ∧
    LetsOk env k.Γ (fun x => k.d x = true) lets

theorem Typed.none {params lets : List Value} : Typed env call none params lets :=
  fun _ h => by simp at h

theorem Typed.infer (hc : CallOk env call) {Γ : Ctx} {d : Nat → Bool}
    {params lets : List Value} (hp : HasTys env params Γ.params)
    (hl : LetsOk env Γ (fun k => d k = true) lets) : Typed env call (some ⟨env, d, Γ⟩) params lets :=
  fun _ h => by cases h; exact ⟨rfl, hc, hp, hl⟩

/-- What the type checker finds is so (`infer_sound`). -/
theorem Typed.value {T : Option Known} {params lets : List Value} (hT : Typed env call T params lets)
    (e : Expr) (t : Ty) (v : Value) (h : typeIn T e = some t) (he : eval call params lets e = .ok v) :
    HasTy env v t := by
  cases T with
  | none => simp [typeIn] at h
  | some k =>
    obtain ⟨rfl, hc, hp, hl⟩ := hT k rfl
    have := eval_sound hc hp hl (infer_sound e Option.none t h)
    rw [he] at this; exact this

/-- A call that has a type gets arguments of its parameters' types. -/
theorem Typed.args {T : Option Known} {params lets : List Value} (hT : Typed env call T params lets)
    (f : Nat) (es : List Expr) (t : Ty) (vs : List Value) (h : typeIn T (.call f es) = some t)
    (he : evalAll call params lets es = .ok vs) :
    ∃ ps r, env.sigs[f]? = some (ps, r) ∧ HasTys env vs ps := by
  cases T with
  | none => simp [typeIn] at h
  | some k =>
    obtain ⟨rfl, hc, hp, hl⟩ := hT k rfl
    cases infer_sound _ Option.none t h with
    | call hs hes =>
      have := evalTys_sound hc hp hl hes
      rw [he] at this
      exact ⟨_, _, hs, this⟩

/-- The item of a `once` is typed with the value it reads. -/
theorem Typed.under {T : Option Known} {params lets : List Value} (hT : Typed env call T params lets)
    {s : Ty} {e : Expr} {v : Value} (he : eval call params lets e = .ok v) :
    Typed env call (under T s e) (v :: params) lets := by
  cases T with
  | none => exact fun _ h => by simp [Made.under] at h
  | some k =>
    intro k' h
    obtain ⟨rfl, hc, hp, hl⟩ := hT k rfl
    simp only [Made.under, Option.bind_some] at h
    split at h
    · rename_i hs
      cases h
      have := eval_sound hc hp hl (infer_sound e _ s hs)
      rw [he] at this
      exact ⟨rfl, hc, .cons this hp, hl⟩
    · cases h

/-- The item of a `listMap` is typed with the item it reads. -/
theorem Typed.underItem {T : Option Known} {params lets : List Value} (hT : Typed env call T params lets)
    {s : Ty} {e : Expr} {v u : Value} (he : eval call params lets e = .ok v) (hu : u ∈ v.items) :
    Typed env call (underItem T s e) (u :: params) lets := by
  cases T with
  | none => exact fun _ h => by simp [Made.underItem] at h
  | some k =>
    intro k' h
    obtain ⟨rfl, hc, hp, hl⟩ := hT k rfl
    simp only [Made.underItem, Option.bind_some] at h
    split at h
    · rename_i hs
      cases h
      have hv := eval_sound hc hp hl (infer_sound e _ _ hs)
      rw [he] at hv
      cases hv with
      | list hvs =>
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hu
        exact ⟨rfl, hc, .cons (hvs.get hi) hp, hl⟩
    · cases h

theorem Typed.data (hd : M.dataOk env = true) {T : Option Known} {params lets : List Value}
    (hT : Typed env call T params lets) {e : Expr} {v : Value} (h : (typeIn T e).any M.data = true)
    (he : eval call params lets e = .ok v) : Outside M v := by
  cases ht : typeIn T e with
  | none => rw [ht] at h; simp at h
  | some t => rw [ht] at h; exact data_outside hd (hT.value e t v ht he) h

mutual
/-- **What an expression makes of values made outside is made outside.** -/
theorem outside_eval (hd : M.dataOk env = true) (hcall : Hands env M call) :
    ∀ (e : Expr) {okP okL : Nat → Bool} {T : Option Known} {params lets : List Value} {v : Value},
      Given M okP params → Given M okL lets →
      Typed env call T params lets → outside M T okP okL e = true →
      eval call params lets e = .ok v → Outside M v
  | .param p, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [outside, Bool.or_eq_true] at ho
    rcases ho with ho | ho
    case inr => exact hT.data hd ho h
    simp only [eval] at h
    split at h
    · rename_i w hw; cases h; exact hP p _ hw ho
    · cases h
  | .letVal k, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [outside, Bool.or_eq_true] at ho
    rcases ho with ho | ho
    case inr => exact hT.data hd ho h
    simp only [eval] at h
    split at h
    · rename_i w hw; cases h; exact hL k _ hw ho
    · cases h
  | .bool b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by simp [eval, pure, Except.pure] at h; subst h; exact .bool _
  | .int b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by simp [eval, pure, Except.pure] at h; subst h; exact .int _
  | .text b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by simp [eval, pure, Except.pure] at h; subst h; exact .text _
  | .dec b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by simp [eval, pure, Except.pure] at h; subst h; exact .dec _
  | .none, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by simp [eval, pure, Except.pure] at h; subst h; exact .none
  | .some e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    cases h; exact .some (outside_eval hd hcall e hP hL hT ho hx)
  | .shape e n is, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    have hox := outside_eval hd hcall e hP hL hT ho hx
    split at h
    · rename_i own
      split at h
      · rename_i picked hp
        cases h
        cases hox with | record _ hw => exact .record _ fun w hm => hw w (pickFields_mem hp w hm)
      · cases h
    · cases h
  | .field e f, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [outside, Bool.or_eq_true] at ho
    rcases ho with ho | ho
    case inr => exact hT.data hd ho h
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    have hox := outside_eval hd hcall e hP hL hT ho hx
    split at h
    · split at h
      · rename_i w hw
        cases h
        cases hox with | record _ hm => exact hm _ (List.mem_of_getElem? hw)
      · cases h
    · rename_i fs _ _
      cases h
      cases hox with | entity _ hm _ =>
      rw [List.getD_eq_getElem?_getD]
      cases hf : fs[f]? with
      | none => exact .none
      | some w => exact hm _ (List.mem_of_getElem? hf)
    · cases h
  | .neg d e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h
    · obtain ⟨y, hy, h⟩ := bind_ok h; cases h; exact .int _
    · obtain ⟨y, hy, h⟩ := bind_ok h; cases h; exact .dec _
    · cases h
  | .not e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h <;> cases h; exact .bool _
  | .length e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h <;> cases h; exact .int _
  | .trim e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h <;> cases h; exact .text _
  | .count e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h <;> cases h; exact .int _
  | .isInt e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h <;> cases h; exact .bool _
  | .toInt e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h
    · split at h <;> cases h; exact .int _
    · cases h
  | .isNone e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h <;> cases h <;> exact .bool _
  | .distinct r e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    cases h; exact .bool _
  | .isCase i e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h <;> cases h; exact .bool _
  | .entityState e d, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    cases h; exact .int _
  | .held e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    have hox := outside_eval hd hcall e hP hL hT ho hx
    split at h <;> cases h
    cases hox; assumption
  | .inCase _ i n e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    cases h; exact .case _ _ (outside_eval hd hcall e hP hL hT ho hx)
  | .caseOf i e, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    have hox := outside_eval hd hcall e hP hL hT ho hx
    split at h
    · split at h <;> cases h
      cases hox; assumption
    · cases h
  | .stateField e d t i, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [outside, Bool.or_eq_true] at ho
    rcases ho with ho | ho
    case inr => exact hT.data hd ho h
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    have hox := outside_eval hd hcall e hP hL hT ho hx
    split at h
    case isFalse => cases h
    split at h
    case h_2 => cases h
    rename_i w hw
    cases h
    rw [List.getD_eq_getElem?_getD] at hw
    cases hdd : x.toEnt.dims[d]? with
    | none => rw [hdd] at hw; simp at hw
    | some y =>
      rw [hdd] at hw
      exact hox.dims y (List.mem_of_getElem? hdd) _ (List.mem_of_getElem? hw)
  | .entity n fs ds, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside, Bool.and_eq_true] at ho
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    obtain ⟨ws, hws, h⟩ := bind_ok h
    cases h
    have hds := outside_all hd hcall ds hP hL hT ho.2 hws
    refine .entity ⟨M.literal n fs ds, by simpa using ho.1.1.2, starts_way ho.1.1.1 hws, by simp [Making.literal, Making.sizes], fun l k o hl hk => ?_⟩
      (outside_all hd hcall fs hP hL hT ho.1.2 hvs) ?_
    case refine_2 =>
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact (hds w hw).state
    simp only [Making.literal, Making.sizes, List.getElem?_map, hl, Option.map_some, Option.some.injEq] at hk
    unfold shownSize at hk
    split at hk
    case h_2 => cases hk
    rename_i es hes
    cases hk
    cases hf : fs[o.1]? with
    | none => rw [List.getD_eq_getElem?_getD, hf] at hes; cases hes
    | some e =>
      rw [List.getD_eq_getElem?_getD, hf, Option.getD_some] at hes
      subst hes
      obtain ⟨w, hw, hwe⟩ := (evalAll_get hvs).2 o.1 _ hf
      simp only [eval] at hwe
      obtain ⟨ws, hws, hwe⟩ := bind_ok hwe
      cases hwe
      rw [List.getD_eq_getElem?_getD, hw]
      exact (evalAll_get hws).1
  | .list es, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    cases h; exact .list (outside_all hd hcall es hP hL hT ho hvs)
  | .record n es, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    cases h; exact .record _ (outside_all hd hcall es hP hL hT ho hvs)
  | .join es, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    split at h <;> cases h; exact .text _
  | .call f es, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [outside, Bool.or_eq_true] at ho
    rcases ho with ho | ho
    case inr => exact hT.data hd ho h
    simp only [eval] at h
    simp only [Bool.and_eq_true] at ho
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ho.1.2
    obtain ⟨ps, r, hs, hargs⟩ := hT.args f es t vs ht hvs
    exact hcall f vs ps r v ho.1.1 hs hargs (outside_kept hd hcall es hP hL hT ho.2 hvs) h
  | .withFields e fs, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside, Bool.and_eq_true] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    have hox := outside_eval hd hcall e hP hL hT ho.1 hx
    split at h
    · obtain ⟨cs, hcs, h⟩ := bind_ok h
      cases h
      cases hox with | record _ hw =>
      refine .record _ fun w hm => ?_
      rcases replaceFields_mem w hm with hm | ⟨c, hc, rfl⟩
      · exact hw w hm
      · exact outside_fields hd hcall fs hP hL hT ho.2 hcs c hc
    · cases h
  | .entityWith .., okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by simp [outside] at ho
  | .entityMove .., okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by simp [outside] at ho
  | .listUpdate .., okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by simp [outside] at ho
  | .arith op d a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    split at h
    · obtain ⟨z, hz, h⟩ := bind_ok h; cases h; exact .int _
    · obtain ⟨z, hz, h⟩ := bind_ok h; cases h; exact .dec _
    · cases h
  | .order op d a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    split at h
    · cases h; exact .bool _
    · obtain ⟨z, hz, h⟩ := bind_ok h; cases h; exact .bool _
    · cases h
  | .textBefore i a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    split at h
    · cases h; exact .bool _
    · cases h
  | .equal a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    cases h; exact .bool _
  | .itemAt a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [outside, Bool.or_eq_true] at ho
    rcases ho with ho | ho
    case inr => exact hT.data hd ho h
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    have hox := outside_eval hd hcall a hP hL hT ho hx
    split at h
    · split at h
      · split at h
        · rename_i w hw; cases h; exact hox.items _ (List.mem_of_getElem? hw)
        · cases h
      · cases h
    · cases h
  | .append a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside, Bool.and_eq_true] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    cases h
    refine .list fun w hw => ?_
    rcases List.mem_append.mp hw with hw | hw
    · exact (outside_eval hd hcall a hP hL hT ho.1 hx).items w hw
    · rw [List.mem_singleton.mp hw]; exact outside_eval hd hcall b hP hL hT ho.2 hy
  | .and a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h
    · cases h; exact .bool _
    · obtain ⟨y, hy, h⟩ := bind_ok h
      split at h <;> cases h; exact .bool _
    · cases h
  | .or a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h
    · cases h; exact .bool _
    · obtain ⟨y, hy, h⟩ := bind_ok h
      split at h <;> cases h; exact .bool _
    · cases h
  | .implies a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h
    · cases h; exact .bool _
    · obtain ⟨y, hy, h⟩ := bind_ok h
      split at h <;> cases h; exact .bool _
    · cases h
  | .remainder a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    split at h
    · split at h <;> cases h; exact .int _
    · cases h
  | .orElse k a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside, Bool.and_eq_true] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    have hox := outside_eval hd hcall a hP hL hT ho.1 hx
    split at h
    · cases h
      split
      · exact hox
      · cases hox; assumption
    · exact outside_eval hd hcall b hP hL hT ho.2 h
    · cases h
  | .listFind a f b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    cases h; exact .int _
  | .listRemoveAt a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    split at h <;> cases h
    exact .list fun w hw =>
      (outside_eval hd hcall a hP hL hT ho hx).items w (List.mem_of_mem_eraseIdx hw)
  | .listMap s t a item, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    cases h
    refine .list fun w hw => ?_
    obtain ⟨u, hu, hw⟩ := (mapM_ok hvs).2 w hw
    exact outside_eval hd hcall item (Given.cons
      (fun ha => (outside_eval hd hcall a hP hL hT ha hx).items u hu) hP) hL (hT.underItem hx hu) ho hw
  | .once t a item, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    exact outside_eval hd hcall item (Given.cons
      (fun ha => outside_eval hd hcall a hP hL hT ha hx) hP) hL (hT.under hx) ho h
  | .listAll a item, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    obtain ⟨b, rfl, _⟩ := allTrue_ok h
    exact .bool _
  | .choose c a b, okP, okL, T, params, lets, v, hP, hL, hT, ho, h => by
    simp only [eval] at h; simp only [outside, Bool.and_eq_true] at ho
    obtain ⟨x, hx, h⟩ := bind_ok h
    split at h
    · exact outside_eval hd hcall a hP hL hT ho.1 h
    · exact outside_eval hd hcall b hP hL hT ho.2 h
    · cases h

theorem outside_all (hd : M.dataOk env = true) (hcall : Hands env M call) :
    ∀ (es : List Expr) {okP okL : Nat → Bool} {T : Option Known} {params lets : List Value} {vs : List Value},
      Given M okP params → Given M okL lets →
      Typed env call T params lets → outsideAll M T okP okL es = true →
      evalAll call params lets es = .ok vs → ∀ w ∈ vs, Outside M w
  | [], okP, okL, T, params, lets, vs, hP, hL, hT, ho, h => by simp [evalAll, pure, Except.pure] at h; subst h; simp
  | e :: es, okP, okL, T, params, lets, vs, hP, hL, hT, ho, h => by
    simp only [evalAll] at h; simp only [outsideAll, Bool.and_eq_true] at ho
    obtain ⟨v, hv, h⟩ := bind_ok h
    obtain ⟨ws, hws, h⟩ := bind_ok h
    cases h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact outside_eval hd hcall e hP hL hT ho.1 hv
    · exact outside_all hd hcall es hP hL hT ho.2 hws w hw

theorem outside_kept (hd : M.dataOk env = true) (hcall : Hands env M call) :
    ∀ (es : List Expr) {okP okL keeps : Nat → Bool} {T : Option Known} {params lets : List Value} {vs : List Value},
      Given M okP params → Given M okL lets →
      Typed env call T params lets → outsideKept M T okP okL keeps es = true →
      evalAll call params lets es = .ok vs → Given M keeps vs
  | [], okP, okL, keeps, T, params, lets, vs, hP, hL, hT, ho, h => by
    simp [evalAll, pure, Except.pure] at h; subst h; intro k w hw; simp at hw
  | e :: es, okP, okL, keeps, T, params, lets, vs, hP, hL, hT, ho, h => by
    simp only [evalAll] at h; simp only [outsideKept, Bool.and_eq_true] at ho
    obtain ⟨v, hv, h⟩ := bind_ok h
    obtain ⟨ws, hws, h⟩ := bind_ok h
    cases h
    intro k w hw hk
    cases k with
    | zero =>
      simp at hw; subst hw
      exact outside_eval hd hcall e hP hL hT (by simpa [hk] using ho.1) hv
    | succ k => exact outside_kept hd hcall es hP hL hT ho.2 hws k w (by simpa using hw) hk

theorem outside_fields (hd : M.dataOk env = true) (hcall : Hands env M call) :
    ∀ (es : List (Nat × Expr)) {okP okL : Nat → Bool} {T : Option Known} {params lets : List Value}
      {cs : List (Nat × Value)},
      Given M okP params → Given M okL lets →
      Typed env call T params lets → outsideFields M T okP okL es = true →
      evalFields call params lets es = .ok cs → ∀ c ∈ cs, Outside M c.2
  | [], okP, okL, T, params, lets, vs, hP, hL, hT, ho, h => by simp [evalFields, pure, Except.pure] at h; subst h; simp
  | (i, e) :: es, okP, okL, T, params, lets, vs, hP, hL, hT, ho, h => by
    simp only [evalFields] at h; simp only [outsideFields, Bool.and_eq_true] at ho
    obtain ⟨v, hv, h⟩ := bind_ok h
    obtain ⟨ws, hws, h⟩ := bind_ok h
    cases h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact outside_eval hd hcall e hP hL hT ho.1 hv
    · exact outside_fields hd hcall es hP hL hT ho.2 hws w hw
end

/-- Whether a body gives a value made outside, and keeps only such values
in the slots `okL`, of the parameters `okP` made there. `Γ` has the types of
its parameters and slots, and `d` the slots that hold something. -/
def plainBlock (env : Env) (Γ : Ctx) (M : Making) (okP okL : Nat → Bool) :
    (Nat → Bool) → Block → Bool
  | d, .ret e => outside M (some ⟨env, d, Γ⟩) okP okL e
  | d, .letS k e rest => (!okL k || outside M (some ⟨env, d, Γ⟩) okP okL e) &&
    plainBlock env Γ M okP okL (extB d k) rest
  | d, .check _ rest => plainBlock env Γ M okP okL d rest
  | d, .ifS _ thn els rest => plainBlock env Γ M okP okL d thn &&
    plainBlock env Γ M okP okL d els && plainBlock env Γ M okP okL d rest
  | d, .loop k _ _ body rest =>
    plainBlock env Γ M okP okL (extB d k) body && plainBlock env Γ M okP okL d rest
  | _, _ => true

def FlowOutside (M : Making) (okL : Nat → Bool) : Flow → Prop
  | .returned v => Outside M v
  | .next lets => Given M okL lets

theorem Given.all {ok : Nat → Bool} {vs : List Value} (h : ∀ w ∈ vs, Outside M w) :
    Given M ok vs :=
  fun _ v hv _ => h v (List.mem_of_getElem? hv)

theorem outside_setSlot {okL : Nat → Bool} {lets : List Value} {k : Nat} {v : Value}
    (h : Given M okL lets) (hv : okL k = true → Outside M v) : Given M okL (setSlot lets k v) := by
  intro j w hw hj
  unfold setSlot at hw
  split at hw
  · rw [List.getElem?_set] at hw
    split at hw
    · rename_i hk
      subst hk
      cases hw; exact hv hj
    · exact h j w hw hj
  · rename_i hk
    rw [List.append_assoc] at hw
    rcases Nat.lt_or_ge j lets.length with hl | hl
    · rw [List.getElem?_append_left hl] at hw; exact h j w hw hj
    · rw [List.getElem?_append_right hl] at hw
      rcases Nat.lt_or_ge (j - lets.length) (k - lets.length) with hr | hr
      · rw [List.getElem?_append_left (by simpa using hr)] at hw
        have := List.mem_of_getElem? hw
        rw [List.mem_replicate] at this
        rw [this.2]; exact .none
      · rw [List.getElem?_append_right (by simpa using hr)] at hw
        have h0 : j - lets.length - (k - lets.length) = 0 := by
          have := (List.getElem?_eq_some_iff.mp hw).1
          simp at this; simpa using this
        simp [h0] at hw
        have hjk : j = k := by omega
        subst hjk; subst hw; exact hv hj

theorem outside_iterate {I : List Value → Prop} {round : List Value → Int → Except Failure Flow}
    (h : ∀ lets i flow, I lets → round lets i = .ok flow →
      match flow with | .returned v => Outside M v | .next lets => I lets) :
    ∀ (n : Nat) (i : Int) (lets : List Value) (flow : Flow), I lets →
      iterate round n i lets = .ok flow →
      match flow with | .returned v => Outside M v | .next lets => I lets
  | 0, _, _, _, hl, hr => by simp only [iterate] at hr; cases hr; exact hl
  | n + 1, i, lets, flow, hl, hr => by
    simp only [iterate] at hr
    obtain ⟨fl, hfl, hr⟩ := bind_ok hr
    have := h _ _ _ hl hfl
    cases fl with
    | returned w => cases hr; exact this
    | next => exact outside_iterate h n _ _ _ this hr

/-- Where a well-typed block goes on, its slots still have their types. -/
theorem block_next (hc : CallOk env call) {Γ : Ctx} {R : Ty} {d : Nat → Bool} {params : List Value}
    (hp : HasTys env params Γ.params) {b : Block} {lets after : List Value}
    (hb : checkBlock env Γ R d b = true) (hl : LetsOk env Γ (fun k => d k = true) lets)
    (h : evalBlock call params lets b = .ok (.next after)) :
    LetsOk env Γ (fun k => d k = true) after := by
  have := block_sound hc hp (checkBlock_sound hb) hl
  rw [h] at this; exact this.1

theorem outside_block (hd : M.dataOk env = true) (hc : CallOk env call) (hcall : Hands env M call)
    {Γ : Ctx} {R : Ty} {okP okL : Nat → Bool} {params : List Value}
    (hp : HasTys env params Γ.params) (hP : Given M okP params) :
    ∀ (b : Block) {d : Nat → Bool} {lets : List Value} {flow : Flow}, Given M okL lets →
      LetsOk env Γ (fun k => d k = true) lets → checkBlock env Γ R d b = true →
      plainBlock env Γ M okP okL d b = true → evalBlock call params lets b = .ok flow →
      FlowOutside M okL flow := by
  intro b
  induction b with
  | done => intro d lets flow hl _ _ _ h; simp only [evalBlock] at h; cases h; exact hl
  | ret e =>
    intro d lets flow hl ht _ hb h
    simp only [evalBlock] at h
    obtain ⟨w, hw, h⟩ := bind_ok h
    cases h
    exact outside_eval hd hcall e hP hl (.infer hc hp ht) hb hw
  | letS k e rest ih =>
    intro d lets flow hl ht hk hb h
    simp only [plainBlock, Bool.and_eq_true] at hb
    simp only [checkBlock] at hk
    split at hk
    case h_2 => cases hk
    rename_i t hkt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    simp only [evalBlock] at h
    obtain ⟨w, hw, h⟩ := bind_ok h
    have hwt : HasTy env w t := by
      have := eval_sound hc hp ht (infer_sound e _ _ hk.1)
      rw [hw] at this; exact this
    refine ih (outside_setSlot hl fun hk =>
      outside_eval hd hcall e hP hl (.infer hc hp ht) (by simpa [hk] using hb.1) hw) ?_ hk.2 hb.2 h
    rw [ext_extB]; exact ht.set hkt hwt
  | check cond rest ih =>
    intro d lets flow hl ht hk hb h
    simp only [checkBlock, Bool.and_eq_true] at hk
    exact ih hl ht hk.2 hb (check_ok h).2
  | ifS c thn els rest iht ihe ihr =>
    intro d lets flow hl ht hk hb h
    simp only [plainBlock, Bool.and_eq_true] at hb
    simp only [checkBlock, Bool.and_eq_true] at hk
    simp only [evalBlock] at h
    obtain ⟨w, _, h⟩ := bind_ok h
    split at h
    · obtain ⟨fl, hfl, h⟩ := bind_ok h
      have := iht hl ht hk.1.1.2 hb.1.1 hfl
      cases fl with
      | returned u => cases h; exact this
      | next => exact ihr this (block_next hc hp hk.1.1.2 ht hfl) hk.2 hb.2 h
    · obtain ⟨fl, hfl, h⟩ := bind_ok h
      have := ihe hl ht hk.1.2 hb.1.2 hfl
      cases fl with
      | returned u => cases h; exact this
      | next => exact ihr this (block_next hc hp hk.1.2 ht hfl) hk.2 hb.2 h
    · cases h
  | loop k a b body rest ihb ihr =>
    intro d lets flow hl ht hk hb h
    simp only [plainBlock, Bool.and_eq_true] at hb
    simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq] at hk
    simp only [evalBlock] at h
    obtain ⟨x, _, h⟩ := bind_ok h
    obtain ⟨y, _, h⟩ := bind_ok h
    split at h
    · obtain ⟨fl, hfl, h⟩ := bind_ok h
      have := outside_iterate
        (I := fun lets => Given M okL lets ∧ LetsOk env Γ (fun k => d k = true) lets)
        (fun lets i flow hl h => by
          have ht' : LetsOk env Γ (fun j => extB d k j = true) (setSlot lets k (.int i)) := by
            rw [ext_extB]; exact hl.2.set hk.1.1.2 (.int i)
          have ho := ihb (outside_setSlot hl.1 fun _ => .int i) ht' hk.1.2 hb.1 h
          cases flow with
          | returned v => exact ho
          | next after =>
            have hn := block_next hc hp hk.1.2 ht' h
            rw [ext_extB] at hn
            exact ⟨ho, hn.ext_weaken⟩) _ _ _ _ ⟨hl, ht⟩ hfl
      cases fl with
      | returned u => cases h; exact this
      | next => exact ihr this.1 this.2 hk.2 hb.2 h
    · cases h
  | write | ask | deferWrite | stop | repeatS | command | agg | fail | tryS =>
    intro d lets flow _ _ _ _ h; simp [evalBlock] at h

end

/-! ## The functions of a program -/

/-- The types of a body's parameters and slots. -/
def ctxOf (sig : List Ty × Ty) (letTypes : List Ty) : Ctx := ⟨sig.1, fun k => letTypes[k]?⟩

/-- Whether every function does with entities what `M` says, by what it
says of the functions they call. `lets` has the types of each one's let
slots. -/
def Making.closed (M : Making) (env : Env) (lets : List (List Ty)) (fns : List RFunction) : Bool :=
  M.dataOk env && fns.zipIdx.all fun x =>
    !(M.gives x.2).plain || match env.sigs[x.2]? with
      | none => true
      | some sig =>
        checkBlock env (ctxOf sig (lets.getD x.2 [])) sig.2 (fun _ => false) x.1.body &&
        plainBlock env (ctxOf sig (lets.getD x.2 [])) M (fun k => (M.gives x.2).keeps.contains k)
          (fun k => !(M.gives x.2).strange.contains k) (fun _ => false) x.1.body

/-- The slots a body keeps something in that was not made outside, when
those of `okL` were. -/
def strangeIn (env : Env) (Γ : Ctx) (M : Making) (okP okL : Nat → Bool) :
    (Nat → Bool) → Block → List Nat
  | d, .letS k e rest =>
    let more := strangeIn env Γ M okP okL (extB d k) rest
    if outside M (some ⟨env, d, Γ⟩) okP okL e then more else k :: more
  | d, .check _ rest => strangeIn env Γ M okP okL d rest
  | d, .ifS _ thn els rest => strangeIn env Γ M okP okL d thn ++
    strangeIn env Γ M okP okL d els ++ strangeIn env Γ M okP okL d rest
  | d, .loop k _ _ body rest =>
    strangeIn env Γ M okP okL (extB d k) body ++ strangeIn env Γ M okP okL d rest
  | _, _ => []

/-- All of them: each round finds one more, or none is left. -/
def strangeSlots (env : Env) (Γ : Ctx) (M : Making) (okP : Nat → Bool) (b : Block) :
    Nat → List Nat → List Nat
  | 0, found => found
  | n + 1, found =>
    let more := (strangeIn env Γ M okP (fun k => !found.contains k) (fun _ => false) b).filter
      (!found.contains ·)
    if more.isEmpty then found else strangeSlots env Γ M okP b n (found ++ more)

/-- What a function with the types `Γ` does with entities, where it is well
typed. -/
def Making.givesOf (M : Making) (env : Env) (Γ : Ctx) (typed : Bool) (b : Block) : Gives :=
  let every := (strangeIn env Γ M (fun _ => false) (fun _ => false) (fun _ => false) b).length + 1
  let slots := fun okP => strangeSlots env Γ M okP b every []
  let gives := fun okP => plainBlock env Γ M okP (fun k => !(slots okP).contains k) (fun _ => false) b
  let keeps := (List.range Γ.params.length).filter fun p => !gives (· != p)
  { plain := typed && gives fun _ => true
    keeps
    strange := slots fun k => keeps.contains k }

/-- What every function does with entities, by what those it calls do:
from "nothing" on, as many rounds as it takes. `Making.closed` checks what
is found. `typed` says of each its types, and whether it has them. -/
def Making.settle (M : Making) (env : Env) (fns : List ((Ctx × Bool) × RFunction)) :
    Nat → List Gives → Making
  | 0, found => { M with gives := fun f => found.getD f {} }
  | n + 1, found =>
    let M' := { M with gives := fun f => found.getD f {} }
    let next := fns.map fun x => M'.givesOf env x.1.1 x.1.2 x.2.body
    if next = found then M' else M.settle env fns n next

/-- **A function gives what is made outside when what it gives something of
is.** -/
theorem call_outside {M : Making} {env : Env} {lets : List (List Ty)} {fns : List RFunction}
    (hprog : ProgramTy env fns) (hM : M.closed env lets fns = true) :
    ∀ depth : Nat, Hands env M (callFn fns depth)
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [callFn] at h
  | depth + 1, f, args, ps, r, v, hf, hs, hp, ha, h => by
    rw [callFn_succ] at h
    split at h
    · rename_i g hg
      have hM0 := hM
      simp only [Making.closed, Bool.and_eq_true] at hM
      have := List.all_eq_true.mp hM.2 (g, f) (by
        rw [List.mem_iff_getElem?]; exact ⟨f, by simp [List.getElem?_zipIdx, hg]⟩)
      simp only [hf, Bool.not_true, Bool.false_or, hs, Bool.and_eq_true] at this
      simp only [Run.runBody] at h
      obtain ⟨flow, hflow, h⟩ := bind_ok h
      have := outside_block hM.1 (call_sound hprog depth)
        (call_outside hprog hM0 depth) hp ha g.body
        (by intro k w hw; simp at hw) (fun _ _ h => by simp at h) this.1 this.2 hflow
      cases flow with
      | returned w => cases h; exact this
      | next => cases h
    · cases h

/-! ## A program -/

/-- An invariant of an aggregate or an entity, on it as parameter 0; one
that reads data is for the prover (§7.44). -/
structure Rule where
  name : Name
  expr : Expr
  deriving Inhabited

/-- An aggregate or an entity: its constructors, the functions of the
program that make it, the name of the type of one that has no identity yet
(§7.34), its actions and deletions, and its invariants. -/
structure Decl extends Owner where
  creates : List Nat := []
  draft : Name := name
  rules : List Rule := []
  deriving Inhabited

structure Program where
  env : Env
  fns : List RFunction
  /-- The types of the let slots of each function. -/
  lets : List (List Ty) := []
  /-- The values and choices without an entity in them. -/
  dataNames : List Name := []
  decls : List Decl

mutual
/-- The literals of entities called `n` in an expression, at any depth. -/
def literals (n : Name) : Expr → List Expr
  | .entity m fs ds =>
    (if m = n then [.entity m fs ds] else []) ++ literalsAll n fs ++ literalsAll n ds
  | .param _ | .letVal _ | .bool _ | .int _ | .text _ | .dec _ | .none => []
  | .some e | .shape e _ _ | .field e _ | .neg _ e | .not e | .length e | .trim e | .count e
  | .isInt e | .toInt e | .isNone e | .distinct _ e | .held e | .inCase _ _ _ e | .isCase _ e | .caseOf _ e
  | .entityState e _ | .stateField e _ _ _ => literals n e
  | .list es | .record _ es | .join es | .call _ es => literalsAll n es
  | .withFields e fs => literals n e ++ literalsFields n fs
  | .entityWith .. | .entityMove .. | .listUpdate .. => []
  | .arith _ _ a b | .order _ _ a b | .textBefore _ a b | .equal a b | .itemAt a b | .append a b | .and a b | .or a b
  | .implies a b | .remainder a b | .orElse _ a b | .listFind a _ b | .listRemoveAt a b
  | .listMap _ _ a b | .listAll a b | .once _ a b => literals n a ++ literals n b
  | .choose a b c => literals n a ++ literals n b ++ literals n c
def literalsAll (n : Name) : List Expr → List Expr
  | [] => []
  | e :: es => literals n e ++ literalsAll n es
def literalsFields (n : Name) : List (Nat × Expr) → List Expr
  | [] => []
  | (_, e) :: es => literals n e ++ literalsFields n es
end

/-- The literals of `n` a constructor writes, wherever it does. One that is
kept in a `var` and replaced later counts too. -/
def madeIn (n : Name) : Block → List Expr
  | .ret e => literals n e
  | .letS _ e rest => literals n e ++ madeIn n rest
  | .check _ rest => madeIn n rest
  | .ifS _ thn els rest => madeIn n thn ++ madeIn n els ++ madeIn n rest
  | .loop _ _ _ body rest => madeIn n body ++ madeIn n rest
  | _ => []

namespace Program

def decl (P : Program) (n : Name) : Decl := (P.decls.find? (·.name == n)).getD {}

/-- How entities are made outside an aggregate: by the literals of their
constructors, and handed on by the functions that change none. -/
def making (P : Program) : Making :=
  let M : Making :=
    { owned := fun n => (P.decl n).lists.map fun o => (o.1, o.2.name), dataNames := P.dataNames }
  let starts := P.decls.map fun d => (d.name, (d.creates.flatMap fun k =>
    let body := (P.fns.getD k default).body
    madeIn d.name body ++ (if d.draft = d.name then [] else madeIn d.draft body)).filterMap fun
    | .entity n fs ds => some (M.literal n fs ds)
    | _ => none)
  let fns := P.fns.zipIdx.map fun (f, k) =>
    let sig := P.env.sigs.getD k ([], .bool)
    let lets := P.lets.getD k []
    ((ctxOf sig lets, checkBlock P.env (ctxOf sig lets) sig.2 (fun _ => false) f.body), f)
  ({ M with starts := fun n => (starts.lookup n).getD [] } : Making).settle P.env fns
    ((P.env.sigs.map (·.1.length + 1)).sum + 1) (P.fns.map fun _ => { plain := true })

end Program

/-- The slots a command keeps something in that may not be made outside,
when those of `held` may not: an aggregate, which its actions change, one a
store gives, and what is read out of one, as the parameters of a command
are. -/
def Program.keeps (P : Program) (M : Making) (Γ : Ctx) (held : List Nat) : Block → List Nat
  | .letS k e rest => (if new e then [] else [k]) ++ P.keeps M Γ held rest
  | .agg (.act k ..) rest => k :: P.keeps M Γ held rest
  -- What a store gives was made by another run.
  | .agg (.identify k ..) rest | .agg (.insert _ k _) rest | .agg (.save _ k _) rest
  | .agg (.assign _ k ..) rest
  | .agg (.get _ k ..) rest | .agg (.exist _ k ..) rest | .agg (.all _ k _) rest
  | .agg (.delete _ k _) rest => slot k ++ P.keeps M Γ held rest
  | .command (some k) _ _ rest => slot k ++ P.keeps M Γ held rest
  | .command none _ _ rest | .check _ rest | .write _ rest | .ask _ _ rest | .deferWrite _ rest
  | .agg (.make ..) rest => P.keeps M Γ held rest
  | .ifS _ a b rest => P.keeps M Γ held a ++ P.keeps M Γ held b ++ P.keeps M Γ held rest
  | .loop _ _ _ body rest | .repeatS body rest => P.keeps M Γ held body ++ P.keeps M Γ held rest
  | .tryS body tag fs rest =>
    P.keeps M Γ held body ++ slot tag ++ fs.flatMap (fun f => slot f.2) ++ P.keeps M Γ held rest
  | .done | .ret _ | .stop | .fail .. => []
where
  new (e : Expr) : Bool := outside M
    (some ⟨P.env, fun k => (Γ.slots k).isSome, Γ⟩)
    (fun k => (Γ.params[k]?).all M.data)
    (fun k => !held.contains k) e
  slot (k : Nat) : List Nat := if (Γ.slots k).any M.data then [] else [k]

/-- Whether every aggregate a command keeps in a new `let` is made outside
(`Program.made_outside`), when `held` is what it keeps that may not be. -/
def Program.keepsNew (P : Program) (M : Making) (Γ : Ctx) (held : List Nat) : Block → Bool
  | .agg (.make _ e) rest => Program.keeps.new P M Γ held e && P.keepsNew M Γ held rest
  | .letS _ _ rest | .check _ rest | .write _ rest | .ask _ _ rest | .deferWrite _ rest
  | .command _ _ _ rest | .agg _ rest => P.keepsNew M Γ held rest
  | .ifS _ a b rest => P.keepsNew M Γ held a && P.keepsNew M Γ held b && P.keepsNew M Γ held rest
  | .loop _ _ _ body rest | .repeatS body rest | .tryS body _ _ rest =>
    P.keepsNew M Γ held body && P.keepsNew M Γ held rest
  | .done | .ret _ | .stop | .fail .. => true

/-- Every slot of `Program.keeps`: each round finds more, or none is left. -/
def Program.held (P : Program) (M : Making) (Γ : Ctx) (b : Block) : Nat → List Nat → List Nat
  | 0, found => found
  | n + 1, found =>
    let more := ((P.keeps M Γ found b).filter (!found.contains ·)).eraseDups
    if more.isEmpty then found else P.held M Γ b n (found ++ more)

/-- **What a command keeps in a `let` is made outside**: the value of an
expression over parameters without an entity and slots that hold what was
made outside, where the checker says so. -/
theorem Program.made_outside {P : Program} {depth : Nat}
    (hprog : ProgramTy P.env P.fns) (hM : P.making.closed P.env P.lets P.fns = true) {Γ : Ctx}
    {d okP okL : Nat → Bool} {params lets : List Value} (hp : HasTys P.env params Γ.params)
    (hl : LetsOk P.env Γ (fun k => d k = true) lets) (hP : Given P.making okP params)
    (hL : Given P.making okL lets) {e : Expr} {v : Value}
    (ho : outside P.making (some ⟨P.env, d, Γ⟩) okP okL e = true)
    (hv : (eval (callFn P.fns depth) params lets e : Except Failure Value) = .ok v) : Outside P.making v := by
  have hd := hM
  simp only [Making.closed, Bool.and_eq_true] at hd
  exact outside_eval hd.1 (call_outside hprog hM depth) e hP hL
    (.infer (call_sound hprog depth) hp hl) ho hv

end Entia.Made
