import Entia.Core.States

/-!
# The entities of an owned list, by their states (SPEC.md §7.14.7)

Beside a real list stands a **marked** list: per entity, in order, the
states it is in and a mark that says how the checker follows it: in the
bag of the ones not looked at (`rest`), in the bag of the ones a loop is
done with (`done`), or one by one, in focus `j`. The checker keeps of a
bag how many entities are in each combination of states, up to two
(`Bag.Holds`). Every change of the list changes one place of the marked
list, so each lemma below is one count.
-/

namespace Entia.States
open Entia.Core Entia.Run

inductive Mark where
  | rest
  | done
  | focus (j : Nat)
  deriving Repr, DecidableEq, Inhabited

abbrev Marked := List (List Nat × Mark)

/-- A bag of the checker: every combination of states, at most twice. -/
abbrev Bag := List (List Nat)

/-- The bag counts the entities with mark `m`, up to two. -/
def Bag.Holds (b : Bag) (m : Mark) (zs : Marked) : Prop :=
  ∀ t, b.count t = min 2 (zs.count (t, m))

/-- One order of combinations of states, so that a bag has one form. -/
def before : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && before as bs)

def Bag.insert (t : List Nat) : Bag → Bag
  | [] => [t]
  | s :: b => if before t s then t :: s :: b else s :: Bag.insert t b

theorem Bag.count_insert (t s : List Nat) : ∀ b : Bag,
    (Bag.insert t b).count s = List.count s (t :: b)
  | [] => rfl
  | u :: b => by
    unfold Bag.insert
    split
    · rfl
    · rw [List.count_cons, Bag.count_insert t s b]
      simp only [List.count_cons]; omega

/-- One more entity in states `t`. -/
def Bag.add (b : Bag) (t : List Nat) : Bag := if b.count t < 2 then Bag.insert t b else b

/-- What the bag may be after one entity in states `t` left it: two stands
for two or more, so two may stay. -/
def Bag.take (b : Bag) (t : List Nat) : List Bag :=
  if b.count t = 2 then [b, b.erase t] else [b.erase t]

theorem Bag.Holds.mem {b : Bag} {m : Mark} {zs : Marked} (h : b.Holds m zs) (t : List Nat) :
    t ∈ b ↔ (t, m) ∈ zs := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, h t]; omega

theorem Bag.Holds.count_eq {b : Bag} {m : Mark} {zs zs' : Marked} (h : b.Holds m zs)
    (heq : ∀ t, zs'.count (t, m) = zs.count (t, m)) : b.Holds m zs' := fun t => by
  rw [h t, heq t]

theorem Bag.Holds.add {b : Bag} {m : Mark} {zs zs' : Marked} {t : List Nat} (h : b.Holds m zs)
    (heq : ∀ s, zs'.count (s, m) = zs.count (s, m) + if s = t then 1 else 0) :
    (b.add t).Holds m zs' := fun s => by
  have hs := h s
  have ht := h t
  rw [heq s]
  unfold Bag.add
  split
  · rw [Bag.count_insert, List.count_cons]
    by_cases hst : s = t
    · subst hst; simp; omega
    · simp [hst, Ne.symm hst]; exact hs
  · by_cases hst : s = t
    · subst hst; simp; omega
    · simp [hst]; exact hs

theorem Bag.Holds.take {b : Bag} {m : Mark} {zs zs' : Marked} {t : List Nat} (h : b.Holds m zs)
    (heq : ∀ s, zs'.count (s, m) + (if s = t then 1 else 0) = zs.count (s, m)) :
    ∃ b' ∈ b.take t, b'.Holds m zs' := by
  have herase : ∀ s, (b.erase t).count s = b.count s - if s = t then 1 else 0 := fun s => by
    rw [List.count_erase]
    by_cases hst : s = t
    · subst hst; simp
    · simp [hst, Ne.symm hst]
  have ht := h t
  have hqt := heq t
  simp at hqt
  unfold Bag.take
  by_cases h3 : 3 ≤ zs.count (t, m)
  · refine ⟨b, ?_, fun s => ?_⟩
    · rw [if_pos (by omega)]; simp
    · have hs := h s; have hq := heq s
      by_cases hst : s = t
      · subst hst; omega
      · simp [hst] at hq; rw [hs, hq]
  · refine ⟨b.erase t, by split <;> simp, fun s => ?_⟩
    have hs := h s; have hq := heq s
    rw [herase s]
    by_cases hst : s = t
    · subst hst; simp at hq ⊢; omega
    · simp [hst] at hq ⊢; rw [hs, hq]

/-! ## One place of a marked list changes -/

theorem count_set {zs : Marked} {i : Nat} {x y z : List Nat × Mark} (h : zs[i]? = some x) :
    (zs.set i y).count z + (if x = z then 1 else 0) = zs.count z + if y = z then 1 else 0 := by
  induction zs generalizing i with
  | nil => simp at h
  | cons w ws ih =>
    cases i with
    | zero =>
      simp at h; subst h
      simp only [List.set_cons_zero, List.count_cons, beq_iff_eq]; omega
    | succ i =>
      have := ih (i := i) (by simpa using h)
      simp only [List.set_cons_succ, List.count_cons]; omega

theorem count_eraseIdx {zs : Marked} {i : Nat} {x z : List Nat × Mark} (h : zs[i]? = some x) :
    (zs.eraseIdx i).count z + (if x = z then 1 else 0) = zs.count z := by
  induction zs generalizing i with
  | nil => simp at h
  | cons w ws ih =>
    cases i with
    | zero =>
      simp at h; subst h
      simp only [List.eraseIdx_cons_zero, List.count_cons, beq_iff_eq]
    | succ i =>
      have := ih (i := i) (by simpa using h)
      simp only [List.eraseIdx_cons_succ, List.count_cons]; omega

/-- An entity not looked at comes into focus: it leaves its bag. -/
theorem Bag.Holds.toFocus {b : Bag} {m : Mark} {zs : Marked} {i j : Nat} {t : List Nat}
    (hb : b.Holds m zs) (hm : m ≠ .focus j) (h : zs[i]? = some (t, m)) :
    ∃ b' ∈ b.take t, b'.Holds m (zs.set i (t, .focus j)) :=
  hb.take fun s => by
    have := count_set (y := (t, .focus j)) (z := (s, m)) h
    have hne : ((t, Mark.focus j) = (s, m)) = False := by simp [Ne.symm hm]
    simp only [hne, _root_.if_false, Prod.mk.injEq, and_true] at this
    simp only [eq_comm (a := s)]; omega

/-- A bag does not see a change of an entity with another mark. -/
theorem Bag.Holds.other {b : Bag} {m m1 m2 : Mark} {zs : Marked} {i : Nat} {t t' : List Nat}
    (hb : b.Holds m zs) (h1 : m1 ≠ m) (h2 : m2 ≠ m) (h : zs[i]? = some (t, m1)) :
    b.Holds m (zs.set i (t', m2)) :=
  hb.count_eq fun s => by
    have := count_set (y := (t', m2)) (z := (s, m)) h
    simpa [h1, h2] using this

/-- An entity in focus goes back to a bag. -/
theorem Bag.Holds.fromFocus {b : Bag} {m : Mark} {zs : Marked} {i j : Nat} {t : List Nat}
    (hb : b.Holds m zs) (hm : m ≠ .focus j) (h : zs[i]? = some (t, .focus j)) :
    (b.add t).Holds m (zs.set i (t, m)) :=
  hb.add fun s => by
    have := count_set (y := (t, m)) (z := (s, m)) h
    have hne : ((t, Mark.focus j) = (s, m)) = False := by simp [Ne.symm hm]
    simp only [hne, _root_.if_false, Prod.mk.injEq, and_true] at this
    simp only [eq_comm (a := s)]; omega

/-- An entity in focus leaves the list. -/
theorem Bag.Holds.dropFocus {b : Bag} {m : Mark} {zs : Marked} {i j : Nat} {t : List Nat}
    (hb : b.Holds m zs) (hm : m ≠ .focus j) (h : zs[i]? = some (t, .focus j)) :
    b.Holds m (zs.eraseIdx i) :=
  hb.count_eq fun s => by
    have := count_eraseIdx (z := (s, m)) h
    simpa [Ne.symm hm] using this

/-- An entity is appended. -/
theorem Bag.Holds.append {b : Bag} {m : Mark} {zs : Marked} {t : List Nat} (hb : b.Holds m zs) :
    (b.add t).Holds m (zs ++ [(t, m)]) :=
  hb.add fun s => by
    simp only [List.count_append, List.count_singleton, beq_iff_eq, Prod.mk.injEq, and_true]
    simp only [eq_comm (a := s)]

theorem Bag.Holds.appendOther {b : Bag} {m m1 : Mark} {zs : Marked} {t : List Nat}
    (hb : b.Holds m zs) (h : m1 ≠ m) : b.Holds m (zs ++ [(t, m1)]) :=
  hb.count_eq fun s => by simp [List.count_append, h]

/-! ## The abstract state and what it stands for -/

/-- One owned list of the root: the entities not looked at, and the ones the
loop over it is done with. -/
structure AList where
  rest : Bag := []
  done : Bag := []
  deriving Repr, DecidableEq, Inhabited

/-- The bag of the entities a loop is done with, or of the others. -/
def AList.bag (a : AList) : Bool → Bag
  | false => a.rest
  | true => a.done

def AList.setBag (a : AList) (d : Bool) (b : Bag) : AList :=
  if d then { a with done := b } else { a with rest := b }

def bagMark : Bool → Mark
  | false => .rest
  | true => .done

/-- One entity in focus: its list, its states, and whether the loop over the
list is done with it. -/
structure Focus where
  list : Nat
  states : List Nat
  done : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- What the checker knows at one point of a body: the root's states, its
owned lists, the entities in focus (none for a focus not in use), and the
let slots. -/
structure Abs where
  states : List Nat
  lists : List AList
  foci : List (Option Focus) := []
  slots : List AVal := []
  /-- The types of what the slots hold, where a body gave them one. -/
  types : List (Option Ty) := []
  /-- The owned lists a loop is walking now: none of them gets shorter or
  longer. -/
  looped : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- Field `f` of the root. -/
def Real.field (R : Real) (f : Nat) : Value := R.root.toEnt.fields.getD f .none

/-- The marked list has the entities of the real one, in order. -/
structure ListOk (zs : Marked) (v : Value) : Prop where
  length : v.items.length = zs.length
  states : ∀ (i : Nat) (w : Value) (t : List Nat) (m : Mark), v.items[i]? = some w → zs[i]? = some (t, m) → InStates t w

/-- What a checker follows the root by: the fields that are its owned lists,
and the functions that ask something of every item of a list. -/
structure Shape where
  lists : List Nat
  quant : Nat → Option Quant := fun _ => none
  /-- How entities are made outside the root. -/
  making : Making := {}
  /-- The type of an expression of the body, where the let slots have these
  types and the place expects this one, if any. -/
  infer : (Nat → Option Ty) → Option Ty → Expr → Option Ty := fun _ _ _ => none
  /-- What each let slot expects. -/
  lets : Nat → Option Ty := fun _ => none
  /-- Per owned list its entity, and the states one made outside the root may
  be in. -/
  starts : List (Name × List (List Nat)) := []
  /-- The entity the root is, when one may be put in the aggregate. -/
  name : Name := ""
  /-- What a root made outside may be: its states, and per owned list the
  states of its entities. -/
  born : List (List Nat × List Bag) := []
  /-- What the proof says of the values of a type made outside the root, of
  the values of a type, and of the arguments of the body; nothing computes
  with them. -/
  made : Ty → Value → Prop := fun _ _ => True
  typed : Ty → Value → Prop := fun _ _ => True
  params : List Value → Prop := fun _ => True

/-- The entities of a list, none looked at. -/
def restMarked (items : List Value) : Marked := items.map fun w => (tagsOf w.toEnt.dims, .rest)

theorem count_restMarked (items : List Value) (t : List Nat) (m : Mark) :
    (restMarked items).count (t, m) =
      if m = .rest then (items.map fun w => tagsOf w.toEnt.dims).count t else 0 := by
  unfold restMarked
  induction items with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.count_cons, ih]
    by_cases hm : m = .rest
    · subst hm; simp
    · simp [hm, Ne.symm hm]

/-- `v` can be the root, as `x` of `Shape.born` says. -/
structure Born (S : Shape) (x : List Nat × List Bag) (v : Value) : Prop where
  root : InStates x.1 v
  size : x.2.length = S.lists.length
  field : ∀ f ∈ S.lists, f < v.toEnt.fields.length
  items : ∀ f ∈ S.lists, ∀ w ∈ (v.toEnt.fields.getD f .none).items, ∃ t, InStates t w
  bags : ∀ (l f : Nat) (b : Bag), S.lists[l]? = some f → x.2[l]? = some b →
    b.Holds .rest (restMarked (v.toEnt.fields.getD f .none).items)

/-- What the checker reads calls by, and what it takes of the values made
outside the root, is right of the functions `call` runs. -/
class Reads (S : Shape) (call : Nat → List Value → Except Failure Value) : Prop where
  ok : Quants S.quant call
  int : ∀ n, S.made .int (.int n) ∧ S.typed .int (.int n)
  typed : ∀ {types : Nat → Option Ty} {exp : Option Ty} {params lets : List Value} {e : Expr} {t : Ty} {v : Value},
    S.params params → (∀ k t, types k = some t → ∃ v, lets[k]? = some v ∧ S.typed t v) →
    S.infer types exp e = some t → eval call params lets e = .ok v → S.typed t v
  eval : ∀ {R : Real} {types : Nat → Option Ty} {exp : Option Ty} {ps ls : List AVal} {params lets : List Value} {e : Expr} {t : Ty} {v : Value},
    R.made = S.made → HoldAll R ps params → HoldAll R ls lets → S.params params →
    (∀ k t, types k = some t → ∃ v, lets[k]? = some v ∧ S.typed t v) →
    makes S.making (S.infer types exp) ps ls e = true → S.typed t v → eval call params lets e = .ok v → S.made t v
  starts : ∀ {l : Nat} {n : Name} {tags : List (List Nat)} {v : Value},
    S.starts[l]? = some (n, tags) → S.made (.entityRef n) v → ∃ t ∈ tags, InStates t v
  born : ∀ {v : Value}, S.made (.entityRef S.name) v → ∃ x ∈ S.born, Born S x v

/-- The abstract state stands for a real one: `S` are the fields of the root
that are its owned lists, and `Z` the marked lists. -/
structure Rel (S : Shape) (σ : Abs) (R : Real) (Z : Nat → Marked) (lets : List Value) :
    Prop where
  root : InStates σ.states R.root
  made : R.made = S.made
  size : σ.lists.length = S.lists.length
  list : ∀ (l f : Nat), S.lists[l]? = some f → ListOk (Z l) (R.field f)
  bags : ∀ (l : Nat) (a : AList), σ.lists[l]? = some a → ∀ d, (a.bag d).Holds (bagMark d) (Z l)
  focus : ∀ (j : Nat) (x : Focus), σ.foci[j]? = some (some x) →
    x.list < S.lists.length ∧ ∃ i : Nat, R.at_ j = i ∧ (Z x.list)[i]? = some (x.states, .focus j)
  only : ∀ (l i : Nat) (t : List Nat) (j : Nat), l < S.lists.length → (Z l)[i]? = some (t, .focus j) →
    (∃ d, σ.foci[j]? = some (some ⟨l, t, d⟩)) ∧ R.at_ j = i
  slots : HoldAll R σ.slots lets
  short : σ.slots.length ≤ lets.length
  types : ∀ k t, σ.types.getD k none = some t → ∃ v, lets[k]? = some v ∧ S.typed t v

/-- The states the entities of owned list `l` are in. -/
def Abs.present (σ : Abs) (l : Nat) : List (List Nat) :=
  (σ.lists.getD l {}).rest ++ (σ.lists.getD l {}).done ++
    σ.foci.filterMap fun
      | some x => if x.list = l then some x.states else none
      | none => none

/-- What is known of the root in an abstract state, by an expression where
`exp` is expected. -/
def Abs.known (S : Shape) (σ : Abs) (exp : Option Ty := none) : Known where
  states := σ.states
  lists f := (S.lists.idxOf? f).map σ.present
  focus j :=
    match σ.foci[j]? with
    | some (some x) => (S.lists[x.list]?).map (·, x.states)
    | _ => none
  quant := S.quant
  making := S.making
  infer := S.infer (fun k => σ.types.getD k none) exp

theorem idxOf?_get {S : List Nat} {f l : Nat} (h : S.idxOf? f = some l) : S[l]? = some f := by
  rw [List.idxOf?, List.findIdx?_eq_some_iff_getElem] at h
  obtain ⟨hl, heq, _⟩ := h
  rw [List.getElem?_eq_getElem hl]
  simpa using heq

theorem Rel.present {S : Shape} {σ : Abs} {R : Real} {Z : Nat → Marked} {lets : List Value}
    (h : Rel S σ R Z lets) {l : Nat} (hl : l < S.lists.length) (t : List Nat) :
    t ∈ σ.present l ↔ ∃ m, (t, m) ∈ Z l := by
  have hl' : l < σ.lists.length := by rw [h.size]; exact hl
  have ha := List.getElem?_eq_getElem hl'
  have hg : σ.lists.getD l {} = σ.lists[l] := by simp [List.getD_eq_getElem?_getD, ha]
  have hr := (h.bags l _ ha false).mem t
  have hd := (h.bags l _ ha true).mem t
  simp only [AList.bag, bagMark] at hr hd
  simp only [Abs.present, hg, List.mem_append, hr, hd, List.mem_filterMap]
  constructor
  · rintro ((h1 | h1) | ⟨x, hx, hxt⟩)
    · exact ⟨_, h1⟩
    · exact ⟨_, h1⟩
    · cases x with
      | none => simp at hxt
      | some x =>
        simp only at hxt
        split at hxt
        · rename_i hll; cases hxt; subst hll
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
          obtain ⟨_, i, _, hi⟩ := h.focus j _ hj
          exact ⟨_, List.mem_iff_getElem?.mpr ⟨i, hi⟩⟩
        · cases hxt
  · rintro ⟨m, hm⟩
    cases m with
    | rest => exact Or.inl (Or.inl hm)
    | done => exact Or.inl (Or.inr hm)
    | focus j =>
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
      obtain ⟨⟨d, hd⟩, _⟩ := h.only l i t j hl hi
      exact Or.inr ⟨some ⟨l, t, d⟩, List.mem_iff_getElem?.mpr ⟨j, hd⟩, by simp⟩

/-- What the abstract state knows of the root is true of it, so expressions
read on it are right (`aEval_sound`). -/
theorem Rel.known {S : Shape} {σ : Abs} {R : Real} {Z : Nat → Marked} {lets : List Value}
    (h : Rel S σ R Z lets) : (σ.known S).Holds R where
  states := h.root
  lists f tags hf := by
    simp only [Abs.known, Option.map_eq_some_iff] at hf
    obtain ⟨l, hl, rfl⟩ := hf
    have hS := idxOf?_get hl
    have hlt : l < S.lists.length := (List.getElem?_eq_some_iff.mp hS).1
    have hok := h.list l f hS
    constructor
    · intro v hv
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
      have hi' : i < (Z l).length := by
        rw [← hok.length]; exact (List.getElem?_eq_some_iff.mp hi).1
      have hz := List.getElem?_eq_getElem hi'
      exact ⟨(Z l)[i].1, (h.present hlt _).mpr ⟨(Z l)[i].2, List.getElem_mem hi'⟩,
        hok.states i v _ _ hi hz⟩
    · intro t ht
      obtain ⟨m, hm⟩ := (h.present hlt t).mp ht
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
      have hi' : i < (R.field f).items.length := by
        rw [hok.length]; exact (List.getElem?_eq_some_iff.mp hi).1
      have hv := List.getElem?_eq_getElem hi'
      exact ⟨_, List.getElem_mem hi', hok.states i _ t m hv hi⟩
  focus j f t hf := by
    simp only [Abs.known] at hf
    split at hf
    case h_2 => cases hf
    rename_i x hx
    obtain ⟨f', hS, h'⟩ := Option.map_eq_some_iff.mp hf
    cases h'
    obtain ⟨_, i, hat, hz⟩ := h.focus j x hx
    have hok := h.list _ _ hS
    have hi : i < (R.field f).items.length := by
      rw [hok.length]; exact (List.getElem?_eq_some_iff.mp hz).1
    have hv := List.getElem?_eq_getElem hi
    exact ⟨i, _, hat, hv, hok.states i _ _ _ hv hz⟩

theorem Rel.knownAt {S : Shape} {σ : Abs} {R : Real} {Z : Nat → Marked} {lets : List Value}
    (h : Rel S σ R Z lets) (exp : Option Ty) : (σ.known S exp).Holds R :=
  ⟨h.known.states, h.known.lists, h.known.focus⟩

/-! ## A let slot is written -/

def setAVal (ls : List AVal) (k : Nat) (a : AVal) : List AVal :=
  if k < ls.length then ls.set k a else ls ++ List.replicate (k - ls.length) .any ++ [a]

theorem setAVal_getD (ls : List AVal) (k j : Nat) (a : AVal) :
    (setAVal ls k a).getD j .any = if j = k then a else ls.getD j .any := by
  unfold setAVal
  simp only [List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_set]
    by_cases h : j = k
    · subst h; simp [*]
    · simp [h, Ne.symm h]
  · rename_i hk
    by_cases h : j = k
    · subst h
      rw [List.getElem?_append_right (by simp; omega)]
      simp; rw [show j - (ls.length + (j - ls.length)) = 0 by omega]; simp
    · rw [if_neg h]
      by_cases h1 : j < ls.length
      · rw [List.append_assoc, List.getElem?_append_left h1]
      · have : ls[j]? = none := by simp; omega
        rw [this, List.append_assoc, List.getElem?_append_right (by omega)]
        by_cases h2 : j - ls.length < k - ls.length
        · rw [List.getElem?_append_left (by simpa using h2)]; simp [h2]
        · rw [List.getElem?_append_right (by simp; omega)]
          simp only [List.length_replicate]
          rw [List.getElem?_eq_none (by simp; omega)]

theorem setSlot_get {lets : List Value} {k j : Nat} {v w : Value} (hj : j ≠ k)
    (h : (setSlot lets k v)[j]? = some w) : lets[j]? = some w ∨ lets.length ≤ j := by
  unfold setSlot at h
  split at h
  · rw [List.getElem?_set_ne (Ne.symm hj)] at h; exact Or.inl h
  · by_cases h1 : j < lets.length
    · rw [List.append_assoc, List.getElem?_append_left h1] at h; exact Or.inl h
    · exact Or.inr (by omega)

theorem setSlot_length (lets : List Value) (k : Nat) (v : Value) :
    (setSlot lets k v).length = max lets.length (k + 1) := by
  unfold setSlot; split <;> simp <;> omega

theorem setAVal_length (ls : List AVal) (k : Nat) (a : AVal) :
    (setAVal ls k a).length = max ls.length (k + 1) := by
  unfold setAVal; split <;> simp <;> omega

theorem HoldAll.set {R : Real} {ls : List AVal} {lets : List Value} (h : HoldAll R ls lets)
    (hs : ls.length ≤ lets.length) {k : Nat} {a : AVal} {v : Value} (ha : a.Holds R v) :
    HoldAll R (setAVal ls k a) (setSlot lets k v) := by
  intro j w hw
  rw [setAVal_getD]
  by_cases hj : j = k
  · subst hj
    rw [slot_read] at hw; cases hw
    simpa using ha
  · rw [if_neg hj]
    rcases setSlot_get hj hw with h1 | h1
    · exact h j w h1
    · have : ls.getD j .any = .any := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [this]; trivial

/-- What a slot holds has a type, or none that is known. -/
def setType : List (Option Ty) → Nat → Option Ty → List (Option Ty)
  | [], _, .none => []
  | [], 0, t => [t]
  | [], k + 1, t => .none :: setType [] k t
  | _ :: ts, 0, t => t :: ts
  | u :: ts, k + 1, t => u :: setType ts k t

theorem setType_getD : ∀ (ts : List (Option Ty)) (k j : Nat) (t : Option Ty),
    (setType ts k t).getD j .none = if j = k then t else ts.getD j .none
  | [], k, j, .none => by simp [setType]
  | [], 0, j, some t => by cases j <;> simp [setType]
  | [], k + 1, 0, some t => by simp [setType]
  | [], k + 1, j + 1, some t => by
    simpa [setType] using setType_getD [] k j (some t)
  | u :: ts, 0, j, t => by cases j <;> simp [setType]
  | u :: ts, k + 1, 0, t => by simp [setType]
  | u :: ts, k + 1, j + 1, t => by simpa [setType] using setType_getD ts k j t

theorem setSlot_other {lets : List Value} {k j : Nat} {v w : Value} (hj : j ≠ k)
    (h : lets[j]? = some w) : (setSlot lets k v)[j]? = some w := by
  have hl := (List.getElem?_eq_some_iff.mp h).1
  unfold setSlot
  split
  · rw [List.getElem?_set_ne (Ne.symm hj)]; exact h
  · rw [List.append_assoc, List.getElem?_append_left hl]; exact h

/-- What slot `k` holds has the type `t`. -/
def Abs.typeSlot (σ : Abs) (k : Nat) (t : Option Ty) : Abs :=
  { σ with types := setType σ.types k t }

theorem Rel.typeSlot {S : Shape} {σ : Abs} {R : Real} {Z : Nat → Marked} {lets : List Value}
    {v : Value} {k : Nat} (h : Rel S σ R Z (setSlot lets k v)) {t : Option Ty}
    (ht : ∀ u, t = some u → S.typed u v) : Rel S (σ.typeSlot k t) R Z (setSlot lets k v) :=
  { h with
    types := fun j u hu => by
      simp only [Abs.typeSlot] at hu
      rw [setType_getD] at hu
      split at hu
      · rename_i hj; subst hj
        obtain ⟨w, hw⟩ : ∃ w, (setSlot lets j v)[j]? = some w :=
          ⟨_, List.getElem?_eq_getElem (by rw [setSlot_length]; omega)⟩
        rw [slot_read] at hw; cases hw
        have hw := slot_read lets j v
        exact ⟨_, hw, ht u hu⟩
      · exact h.types j u hu }

/-- A line that changes nothing of the root: a slot gets a value. -/
theorem Rel.set {S : Shape} {σ : Abs} {R : Real} {Z : Nat → Marked} {lets : List Value}
    (h : Rel S σ R Z lets) {k : Nat} {a : AVal} {v : Value} (ha : a.Holds R v) :
    Rel S { σ with slots := setAVal σ.slots k a, types := setType σ.types k none } R Z
      (setSlot lets k v) :=
  { h with
    types := fun j t ht => by
      rw [setType_getD] at ht
      split at ht
      · cases ht
      · rename_i hj
        obtain ⟨w, hw, hwt⟩ := h.types j t ht
        exact ⟨w, setSlot_other hj hw, hwt⟩
    slots := h.slots.set h.short ha
    short := by
      have := h.short
      simp only [setAVal_length, setSlot_length]; omega }

/-! ## An entity comes into focus -/

/-- A focus not in use. -/
def Abs.fresh (σ : Abs) : Nat := (σ.foci.idxOf? none).getD σ.foci.length

def setFocus (foci : List (Option Focus)) (j : Nat) (x : Option Focus) : List (Option Focus) :=
  if j < foci.length then foci.set j x else foci ++ [x]

theorem Abs.fresh_le (σ : Abs) : σ.fresh ≤ σ.foci.length := by
  unfold Abs.fresh
  cases h : σ.foci.idxOf? none with
  | none => simp
  | some j => exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp (idxOf?_get' h)).1
where
  idxOf?_get' {foci : List (Option Focus)} {j : Nat} (h : foci.idxOf? none = some j) :
      foci[j]? = some none := by
    rw [List.idxOf?, List.findIdx?_eq_some_iff_getElem] at h
    obtain ⟨hl, heq, _⟩ := h
    rw [List.getElem?_eq_getElem hl]
    simpa using heq

theorem Abs.fresh_free (σ : Abs) (x : Focus) : σ.foci[σ.fresh]? ≠ some (some x) := by
  unfold Abs.fresh
  cases h : σ.foci.idxOf? none with
  | none => simp
  | some j =>
    have : σ.foci[j]? = some none := Abs.fresh_le.idxOf?_get' h
    simp [this]

theorem setFocus_get {foci : List (Option Focus)} {j : Nat} (hj : j ≤ foci.length)
    (x : Option Focus) (k : Nat) :
    (setFocus foci j x)[k]? = if k = j then some x else foci[k]? := by
  unfold setFocus
  split
  · rw [List.getElem?_set]
    by_cases h : k = j
    · subst h; simp [*]
    · simp [h, Ne.symm h]
  · have : j = foci.length := by omega
    subst this
    by_cases h : k = foci.length
    · subst h; simp
    · rw [if_neg h]
      by_cases h1 : k < foci.length
      · rw [List.getElem?_append_left h1]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- Slots that say `a` say nothing from here on. -/
def forget (a : AVal) (ls : List AVal) : List AVal := ls.map fun x => if x = a then .any else x

theorem forget_getD (a : AVal) (ls : List AVal) (k : Nat) :
    (forget a ls).getD k .any = if ls.getD k .any = a then .any else ls.getD k .any := by
  simp only [forget, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ls[k]? <;> simp

theorem AList.bag_setBag (a : AList) (d d' : Bool) (b : Bag) :
    (a.setBag d b).bag d' = if d' = d then b else a.bag d' := by
  cases d <;> cases d' <;> rfl

theorem bagMark_inj {d d' : Bool} (h : d' ≠ d) : bagMark d ≠ bagMark d' := by
  cases d <;> cases d' <;> simp_all [bagMark]

theorem bagMark_focus (d : Bool) (j : Nat) : bagMark d ≠ .focus j := by cases d <;> simp [bagMark]

/-- One marked list replaced. -/
def setMarked (Z : Nat → Marked) (l : Nat) (zs : Marked) : Nat → Marked :=
  fun k => if k = l then zs else Z k

theorem ListOk.mark {zs : Marked} {v : Value} (h : ListOk zs v) {i : Nat} {t : List Nat}
    {m : Mark} (hz : zs[i]? = some (t, m)) (m' : Mark) : ListOk (zs.set i (t, m')) v where
  length := by simpa using h.length
  states k w s n hw hk := by
    rw [List.getElem?_set] at hk
    split at hk
    · rename_i hik; subst hik
      split at hk
      · cases hk; exact h.states i w t m hw hz
      · cases hk
    · exact h.states k w s n hw hk

/-- The entity of list `l` in states `t` comes into focus, leaving its bag
as `b`. -/
def Abs.enter (σ : Abs) (l : Nat) (d : Bool) (t : List Nat) (b : Bag) : Abs :=
  { σ with
    lists := σ.lists.set l ((σ.lists.getD l {}).setBag d b)
    foci := setFocus σ.foci σ.fresh (some ⟨l, t, d⟩)
    slots := forget (.pos σ.fresh) σ.slots }

theorem Rel.enter {S : Shape} {σ : Abs} {R : Real} {Z : Nat → Marked} {lets : List Value}
    (h : Rel S σ R Z lets) {l i : Nat} {t : List Nat} {d : Bool} (hl : l < S.lists.length)
    (hz : (Z l)[i]? = some (t, bagMark d)) :
    ∃ b ∈ ((σ.lists.getD l {}).bag d).take t,
      Rel S (σ.enter l d t b) { R with at_ := fun x => if x = σ.fresh then i else R.at_ x }
        (setMarked Z l ((Z l).set i (t, .focus σ.fresh))) lets := by
  have hl' : l < σ.lists.length := by rw [h.size]; exact hl
  have ha := List.getElem?_eq_getElem hl'
  have hg : σ.lists.getD l {} = σ.lists[l] := by simp [List.getD_eq_getElem?_getD, ha]
  have hb := h.bags l _ ha
  obtain ⟨b, hbm, hbh⟩ := (hb d).toFocus (bagMark_focus d σ.fresh) hz
  rw [hg]
  have hi : i < (Z l).length := (List.getElem?_eq_some_iff.mp hz).1
  refine ⟨b, hbm, ?_⟩
  constructor
  · exact h.root
  · exact h.made
  · simpa [Abs.enter] using h.size
  · intro k f hk
    simp only [setMarked]
    split
    · rename_i hkl; subst hkl; exact (h.list k f hk).mark hz _
    · exact h.list k f hk
  · intro k a hk d'
    simp only [Abs.enter, List.getElem?_set] at hk
    simp only [setMarked]
    by_cases hkl : k = l
    · subst hkl
      simp only [_root_.if_true, hl', Option.some.injEq] at hk
      subst hk
      rw [hg, AList.bag_setBag]
      simp only [_root_.if_true]
      split
      · rename_i hd; subst hd; exact hbh
      · rename_i hd
        exact (hb d').other (bagMark_inj hd) (Ne.symm (bagMark_focus d' _)) hz
    · rw [if_neg (Ne.symm hkl)] at hk
      rw [if_neg hkl]; exact h.bags k a hk d'
  · intro j x hx
    simp only [Abs.enter] at hx
    rw [setFocus_get σ.fresh_le] at hx
    split at hx
    · rename_i hj; subst hj; cases hx
      exact ⟨hl, i, by simp, by simp [setMarked, hi]⟩
    · rename_i hj
      obtain ⟨h1, i', h2, h3⟩ := h.focus j x hx
      refine ⟨h1, i', by simp [hj, h2], ?_⟩
      simp only [setMarked]
      split
      · rename_i hxl
        rw [hxl] at h3
        have : i ≠ i' := fun e => by
          
          subst e; rw [hz] at h3
          simp only [Option.some.injEq, Prod.mk.injEq] at h3
          exact bagMark_focus d j h3.2
        rw [List.getElem?_set_ne this]; exact h3
      · exact h3
  · intro k i' t' j hk hz'
    simp only [setMarked] at hz'
    have old : (Z k)[i']? = some (t', .focus j) →
        (∃ d', (setFocus σ.foci σ.fresh (some ⟨l, t, d⟩))[j]? = some (some ⟨k, t', d'⟩)) ∧
          (if j = σ.fresh then (i : Int) else R.at_ j) = i' := fun hz' => by
      obtain ⟨⟨d', h1⟩, h2⟩ := h.only k i' t' j hk hz'
      have hj : j ≠ σ.fresh := fun e => σ.fresh_free _ (e ▸ h1)
      exact ⟨⟨d', by rw [setFocus_get σ.fresh_le, if_neg hj]; exact h1⟩, by rw [if_neg hj]; exact h2⟩
    split at hz'
    · rename_i hkl; subst hkl
      rw [List.getElem?_set] at hz'
      split at hz'
      · rename_i hii; subst hii
        cases hz'
        exact ⟨⟨d, by simp only [Abs.enter]; rw [setFocus_get σ.fresh_le, if_pos rfl]⟩, by simp⟩
      · exact old hz'
    · exact old hz'
  · intro k v hv
    simp only [Abs.enter]
    rw [forget_getD]
    split
    · trivial
    · rename_i hne
      have := h.slots k v hv
      cases ha : σ.slots.getD k .any <;> rw [ha] at this hne <;> try exact this
      rename_i j
      have hj : j ≠ σ.fresh := fun e => hne (by rw [e])
      simpa [AVal.Holds, hj] using this
  · simpa [Abs.enter, forget] using h.short
  · exact h.types

/-! ## The root changes -/

theorem HoldAll.newRoot {R : Real} {ls : List AVal} {lets : List Value} (h : HoldAll R ls lets)
    (v : Value) : HoldAll { R with root := v } (forget .root ls) lets := by
  intro k w hw
  rw [forget_getD]
  split
  · trivial
  · rename_i hne
    have := h k w hw
    cases ha : ls.getD k .any <;> rw [ha] at this hne <;> first | exact this | exact absurd rfl hne

/-- The root is a new value in states `states` with the same owned lists:
fields that are no owned list are set, or a dimension moved. -/
def Abs.touch (σ : Abs) (states : List Nat) : Abs :=
  { σ with states, slots := forget .root σ.slots }

theorem Rel.touch {S : Shape} {σ : Abs} {R : Real} {Z : Nat → Marked} {lets : List Value}
    (h : Rel S σ R Z lets) {v : Value} {states : List Nat} (hv : InStates states v)
    (hsame : ∀ (k f : Nat), S.lists[k]? = some f → ({ R with root := v } : Real).field f = R.field f) :
    Rel S (σ.touch states) { R with root := v } Z lets where
  root := hv
  made := h.made
  size := h.size
  list k f hk := by rw [hsame k f hk]; exact h.list k f hk
  bags := h.bags
  focus := h.focus
  only := h.only
  slots := h.slots.newRoot v
  short := by simpa [Abs.touch, forget] using h.short
  types := h.types

/-- The entity in focus `j` is put back in states `t`. -/
def Abs.update (σ : Abs) (j : Nat) (x : Focus) (t : List Nat) : Abs :=
  { σ with foci := setFocus σ.foci j (some { x with states := t }), slots := forget .root σ.slots }

theorem Rel.update {S : Shape} {σ : Abs} {R : Real} {Z : Nat → Marked} {lets : List Value}
    (h : Rel S σ R Z lets) {j i f : Nat} {x : Focus} {v w : Value} {t : List Nat}
    (hx : σ.foci[j]? = some (some x)) (hat : R.at_ j = i) (hf : S.lists[x.list]? = some f)
    (hv : InStates σ.states v) (hw : InStates t w)
    (hitems : (({ R with root := v } : Real).field f).items = (R.field f).items.set i w)
    (hsame : ∀ (k f' : Nat), S.lists[k]? = some f' → k ≠ x.list →
      ({ R with root := v } : Real).field f' = R.field f') :
    Rel S (σ.update j x t) { R with root := v }
      (setMarked Z x.list ((Z x.list).set i (t, .focus j))) lets := by
  obtain ⟨hl, i', hi', hz⟩ := h.focus j x hx
  have : i' = i := by rw [hat] at hi'; exact (Int.ofNat.inj hi').symm
  subst this
  have hi : i' < (Z x.list).length := (List.getElem?_eq_some_iff.mp hz).1
  have hj : j ≤ σ.foci.length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp hx).1
  constructor
  · exact hv
  · exact h.made
  · exact h.size
  · intro k f' hk
    simp only [setMarked]
    split
    · rename_i hkl; subst hkl
      rw [hf] at hk; cases hk
      have hok := h.list _ f hf
      constructor
      · rw [hitems]; simpa using hok.length
      · intro n u s m hu hs
        rw [hitems, List.getElem?_set] at hu
        rw [List.getElem?_set] at hs
        split at hu
        · rename_i hn; rw [if_pos hn] at hs
          split at hu
          · subst hn
            simp only [hi, _root_.if_true] at hs
            cases hu; cases hs; exact hw
          · cases hu
        · rename_i hn; rw [if_neg hn] at hs
          exact hok.states n u s m hu hs
    · rename_i hkl; rw [hsame k f' hk hkl]; exact h.list k f' hk
  · intro k a hk d
    simp only [setMarked]
    split
    · rename_i hkl; subst hkl
      exact (h.bags _ a hk d).other (Ne.symm (bagMark_focus d j)) (Ne.symm (bagMark_focus d j)) hz
    · exact h.bags k a hk d
  · intro j' x' hx'
    simp only [Abs.update] at hx'
    rw [setFocus_get hj] at hx'
    split at hx'
    · rename_i hjj; subst hjj; cases hx'
      exact ⟨hl, i', hat, by simp [setMarked, hi]⟩
    · rename_i hjj
      obtain ⟨h1, n, h2, h3⟩ := h.focus j' x' hx'
      refine ⟨h1, n, h2, ?_⟩
      simp only [setMarked]
      split
      · rename_i hxl; rw [hxl] at h3
        have : i' ≠ n := fun e => by
          subst e; rw [hz] at h3
          simp only [Option.some.injEq, Prod.mk.injEq, Mark.focus.injEq] at h3
          exact hjj h3.2.symm
        rw [List.getElem?_set_ne this]; exact h3
      · exact h3
  · intro k n s j' hk hs
    simp only [setMarked] at hs
    simp only [Abs.update]
    rw [setFocus_get hj]
    have old : (n ≠ i' ∨ k ≠ x.list) → (Z k)[n]? = some (s, .focus j') →
        (∃ d, (if j' = j then some (some { x with states := t }) else σ.foci[j']?) =
          some (some ⟨k, s, d⟩)) ∧ R.at_ j' = n := fun hne hs => by
      obtain ⟨⟨d, h1⟩, h2⟩ := h.only k n s j' hk hs
      have : j' ≠ j := fun e => by
        subst e
        rw [hx] at h1; cases h1
        rw [hat] at h2
        exact hne.elim (fun h => h (Int.ofNat.inj h2).symm) (fun h => h rfl)
      exact ⟨⟨d, by rw [if_neg this]; exact h1⟩, h2⟩
    split at hs
    · rename_i hkl; subst hkl
      rw [List.getElem?_set] at hs
      split at hs
      · rename_i hn; subst hn
        cases hs; exact ⟨⟨x.done, by simp⟩, hat⟩
      · rename_i hn; exact old (Or.inl (Ne.symm hn)) hs
    · rename_i hkl; exact old (Or.inr hkl) hs
  · exact h.slots.newRoot v
  · simpa [Abs.update, forget] using h.short
  · exact h.types

/-- An entity in states `t` is appended to list `l`. -/
def Abs.append (σ : Abs) (l : Nat) (t : List Nat) : Abs :=
  { σ with
    lists := σ.lists.set l ((σ.lists.getD l {}).setBag false ((σ.lists.getD l {}).rest.add t))
    slots := forget .root σ.slots }

theorem Rel.append {S : Shape} {σ : Abs} {R : Real} {Z : Nat → Marked} {lets : List Value}
    (h : Rel S σ R Z lets) {l f : Nat} {v w : Value} {t : List Nat} (hf : S.lists[l]? = some f)
    (hv : InStates σ.states v) (hw : InStates t w)
    (hitems : (({ R with root := v } : Real).field f).items = (R.field f).items ++ [w])
    (hsame : ∀ (k f' : Nat), S.lists[k]? = some f' → k ≠ l →
      ({ R with root := v } : Real).field f' = R.field f') :
    Rel S (σ.append l t) { R with root := v } (setMarked Z l (Z l ++ [(t, .rest)])) lets := by
  have hl : l < S.lists.length := (List.getElem?_eq_some_iff.mp hf).1
  have hl' : l < σ.lists.length := by rw [h.size]; exact hl
  have ha := List.getElem?_eq_getElem hl'
  have hg : σ.lists.getD l {} = σ.lists[l] := by simp [List.getD_eq_getElem?_getD, ha]
  have hok := h.list l f hf
  constructor
  · exact hv
  · exact h.made
  · simpa [Abs.append] using h.size
  · intro k f' hk
    simp only [setMarked]
    split
    · rename_i hkl; subst hkl
      rw [hf] at hk; cases hk
      constructor
      · rw [hitems]; simp [hok.length]
      · intro n u s m hu hs
        rw [hitems] at hu
        by_cases hn : n < (Z k).length
        · rw [List.getElem?_append_left (by rw [hok.length]; exact hn)] at hu
          rw [List.getElem?_append_left hn] at hs
          exact hok.states n u s m hu hs
        · rw [List.getElem?_append_right (by rw [hok.length]; omega), hok.length] at hu
          rw [List.getElem?_append_right (by omega)] at hs
          cases hc : n - (Z k).length with
          | zero => rw [hc] at hu hs; cases hu; cases hs; exact hw
          | succ c => rw [hc] at hu; simp at hu
    · rename_i hkl; rw [hsame k f' hk hkl]; exact h.list k f' hk
  · intro k a hk d
    simp only [Abs.append, List.getElem?_set] at hk
    simp only [setMarked]
    by_cases hkl : k = l
    · subst hkl
      simp only [_root_.if_true, hl', Option.some.injEq] at hk
      subst hk
      rw [hg, AList.bag_setBag]
      simp only [_root_.if_true]
      cases d
      · exact (h.bags k _ ha false).append
      · exact (h.bags k _ ha true).appendOther (by simp [bagMark])
    · rw [if_neg (Ne.symm hkl)] at hk
      rw [if_neg hkl]; exact h.bags k a hk d
  · intro j x hx
    obtain ⟨h1, n, h2, h3⟩ := h.focus j x hx
    refine ⟨h1, n, h2, ?_⟩
    simp only [setMarked]
    split
    · rename_i hxl; rw [hxl] at h3
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h3).1]; exact h3
    · exact h3
  · intro k n s j hk hs
    simp only [setMarked] at hs
    split at hs
    · rename_i hkl; subst hkl
      by_cases hn : n < (Z k).length
      · rw [List.getElem?_append_left hn] at hs; exact h.only k n s j hk hs
      · rw [List.getElem?_append_right (by omega)] at hs
        cases hc : n - (Z k).length with
        | zero => rw [hc] at hs; simp at hs
        | succ c => rw [hc] at hs; simp at hs
    · exact h.only k n s j hk hs
  · exact h.slots.newRoot v
  · simpa [Abs.append, forget] using h.short
  · exact h.types

/-- The entity in focus `j` goes back to a bag, `d` whether the loop is done
with it. -/
def Abs.leave (σ : Abs) (j : Nat) (x : Focus) (d : Bool) : Abs :=
  { σ with
    lists := σ.lists.set x.list
      ((σ.lists.getD x.list {}).setBag d (((σ.lists.getD x.list {}).bag d).add x.states))
    foci := setFocus σ.foci j none }

theorem Rel.leave {S : Shape} {σ : Abs} {R : Real} {Z : Nat → Marked} {lets : List Value}
    (h : Rel S σ R Z lets) {j i : Nat} {x : Focus} (hx : σ.foci[j]? = some (some x))
    (hat : R.at_ j = i) (d : Bool) :
    Rel S (σ.leave j x d) R
      (setMarked Z x.list ((Z x.list).set i (x.states, bagMark d))) lets := by
  obtain ⟨hl, i', hi', hz⟩ := h.focus j x hx
  have : i' = i := by rw [hat] at hi'; exact (Int.ofNat.inj hi').symm
  subst this
  have hj : j ≤ σ.foci.length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp hx).1
  have hl' : x.list < σ.lists.length := by rw [h.size]; exact hl
  have ha := List.getElem?_eq_getElem hl'
  have hg : σ.lists.getD x.list {} = σ.lists[x.list] := by
    simp [List.getD_eq_getElem?_getD, ha]
  constructor
  · exact h.root
  · exact h.made
  · simpa [Abs.leave] using h.size
  · intro k f hk
    simp only [setMarked]
    split
    · rename_i hkl; subst hkl; exact (h.list _ f hk).mark hz _
    · exact h.list k f hk
  · intro k a hk d'
    simp only [Abs.leave, List.getElem?_set] at hk
    simp only [setMarked]
    by_cases hkl : k = x.list
    · subst hkl
      simp only [_root_.if_true, hl', Option.some.injEq] at hk
      subst hk
      rw [hg, AList.bag_setBag]
      simp only [_root_.if_true]
      split
      · rename_i hd; subst hd
        exact (h.bags _ _ ha d').fromFocus (bagMark_focus d' j) hz
      · rename_i hd
        exact (h.bags _ _ ha d').other (Ne.symm (bagMark_focus d' j)) (bagMark_inj hd) hz
    · rw [if_neg (Ne.symm hkl)] at hk
      rw [if_neg hkl]; exact h.bags k a hk d'
  · intro j' x' hx'
    simp only [Abs.leave] at hx'
    rw [setFocus_get hj] at hx'
    split at hx'
    · cases hx'
    · rename_i hjj
      obtain ⟨h1, n, h2, h3⟩ := h.focus j' x' hx'
      refine ⟨h1, n, h2, ?_⟩
      simp only [setMarked]
      split
      · rename_i hxl; rw [hxl] at h3
        have : i' ≠ n := fun e => by
          subst e; rw [hz] at h3
          simp only [Option.some.injEq, Prod.mk.injEq, Mark.focus.injEq] at h3
          exact hjj h3.2.symm
        rw [List.getElem?_set_ne this]; exact h3
      · exact h3
  · intro k n s j' hk hs
    simp only [setMarked] at hs
    simp only [Abs.leave]
    rw [setFocus_get hj]
    have old : (n ≠ i' ∨ k ≠ x.list) → (Z k)[n]? = some (s, .focus j') →
        (∃ d, (if j' = j then some none else σ.foci[j']?) = some (some ⟨k, s, d⟩)) ∧
          R.at_ j' = n := fun hne hs => by
      obtain ⟨⟨d, h1⟩, h2⟩ := h.only k n s j' hk hs
      have : j' ≠ j := fun e => by
        subst e
        rw [hx] at h1; cases h1
        rw [hat] at h2
        exact hne.elim (fun h => h (Int.ofNat.inj h2).symm) (fun h => h rfl)
      exact ⟨⟨d, by rw [if_neg this]; exact h1⟩, h2⟩
    split at hs
    · rename_i hkl; subst hkl
      rw [List.getElem?_set] at hs
      split at hs
      · split at hs
        · simp only [Option.some.injEq, Prod.mk.injEq] at hs
          exact absurd hs.2 (bagMark_focus d j')
        · cases hs
      · rename_i hn; exact old (Or.inl (Ne.symm hn)) hs
    · rename_i hkl; exact old (Or.inr hkl) hs
  · exact h.slots
  · exact h.short
  · exact h.types

/-- The entity in focus `j` leaves its list. -/
def Abs.drop (σ : Abs) (j : Nat) : Abs :=
  { σ with foci := setFocus σ.foci j none, slots := forget .root σ.slots }

/-- Only where no other focus is in the list: the positions after the one
that left are others now. -/
theorem Rel.drop {S : Shape} {σ : Abs} {R : Real} {Z : Nat → Marked} {lets : List Value}
    (h : Rel S σ R Z lets) {j i f : Nat} {x : Focus} {v : Value}
    (hx : σ.foci[j]? = some (some x)) (hat : R.at_ j = i) (hf : S.lists[x.list]? = some f)
    (halone : ∀ (j' : Nat) (x' : Focus), σ.foci[j']? = some (some x') → x'.list = x.list → j' = j)
    (hv : InStates σ.states v)
    (hitems : (({ R with root := v } : Real).field f).items = (R.field f).items.eraseIdx i)
    (hsame : ∀ (k f' : Nat), S.lists[k]? = some f' → k ≠ x.list →
      ({ R with root := v } : Real).field f' = R.field f') :
    Rel S (σ.drop j) { R with root := v } (setMarked Z x.list ((Z x.list).eraseIdx i)) lets := by
  obtain ⟨hl, i', hi', hz⟩ := h.focus j x hx
  have : i' = i := by rw [hat] at hi'; exact (Int.ofNat.inj hi').symm
  subst this
  have hj : j ≤ σ.foci.length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp hx).1
  -- No entity left in the list is in focus.
  have hnone : ∀ (n : Nat) (s : List Nat) (j' : Nat),
      ((Z x.list).eraseIdx i')[n]? ≠ some (s, .focus j') := fun n s j' hs => by
    rw [List.getElem?_eraseIdx] at hs
    have hj' : ∀ n', (Z x.list)[n']? = some (s, .focus j') → n' = i' := fun n' hn' => by
      obtain ⟨⟨d, h1⟩, h2⟩ := h.only _ n' s j' hl hn'
      have := halone j' _ h1 rfl
      subst this
      rw [hat] at h2; exact (Int.ofNat.inj h2).symm
    split at hs
    · have := hj' n hs; omega
    · have := hj' (n + 1) hs; omega
  constructor
  · exact hv
  · exact h.made
  · exact h.size
  · intro k f' hk
    simp only [setMarked]
    split
    · rename_i hkl; subst hkl
      rw [hf] at hk; cases hk
      have hok := h.list _ f hf
      constructor
      · rw [hitems, List.length_eraseIdx, List.length_eraseIdx, hok.length]
      · intro n u s m hu hs
        rw [hitems, List.getElem?_eraseIdx] at hu
        rw [List.getElem?_eraseIdx] at hs
        split at hu <;> rename_i hn
        · rw [if_pos hn] at hs; exact hok.states _ u s m hu hs
        · rw [if_neg hn] at hs; exact hok.states _ u s m hu hs
    · rename_i hkl; rw [hsame k f' hk hkl]; exact h.list k f' hk
  · intro k a hk d
    simp only [setMarked]
    split
    · rename_i hkl; subst hkl
      exact (h.bags _ a hk d).dropFocus (bagMark_focus d j) hz
    · exact h.bags k a hk d
  · intro j' x' hx'
    simp only [Abs.drop] at hx'
    rw [setFocus_get hj] at hx'
    split at hx'
    · cases hx'
    · rename_i hjj
      obtain ⟨h1, n, h2, h3⟩ := h.focus j' x' hx'
      refine ⟨h1, n, h2, ?_⟩
      simp only [setMarked]
      rw [if_neg fun hxl => hjj (halone j' x' hx' hxl)]; exact h3
  · intro k n s j' hk hs
    simp only [setMarked] at hs
    split at hs
    · exact absurd hs (hnone n s j')
    · rename_i hkl
      obtain ⟨⟨d, h1⟩, h2⟩ := h.only k n s j' hk hs
      refine ⟨⟨d, ?_⟩, h2⟩
      simp only [Abs.drop]
      rw [setFocus_get hj, if_neg fun e => ?_]
      · exact h1
      · subst e; rw [hx] at h1; cases h1; exact hkl rfl
  · exact h.slots.newRoot v
  · simpa [Abs.drop, forget] using h.short
  · exact h.types

end Entia.States
