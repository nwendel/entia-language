import Entia.Core.StateBags

/-!
# Running a body on abstract states (SPEC.md §7.14.7)

`aLet` runs one `let` of a body on an abstract state: a new value of the
root (a field set, a move, a change of an owned list), an entity of an
owned list coming into focus, or a value of anything else. Each is one of
the changes proved right in `StateBags.lean`. A change of an owned list it
does not know is refused (`none`), never skipped.
-/

namespace Entia.States
open Entia.Core Entia.Run

/-- A value that stays what it is when the root changes. -/
def AVal.Fixed : AVal → Bool
  | .root | .pos _ => false
  | _ => true

theorem HoldAll.fixed {R R' : Real} {ps : List AVal} {params : List Value}
    (h : HoldAll R ps params) (hm : R'.made = R.made) (hf : ps.all AVal.Fixed = true) :
    HoldAll R' ps params := by
  intro k v hv
  have := h k v hv
  rw [List.getD_eq_getElem?_getD] at this ⊢
  cases hk : ps[k]? with
  | none => trivial
  | some a =>
    have hfa := List.all_eq_true.mp hf a (List.mem_of_getElem? hk)
    rw [hk] at this
    cases a <;> simp_all [AVal.Holds, AVal.Fixed]

theorem nodup_get {S : List Nat} (h : S.Nodup) {i j x : Nat} (hi : S[i]? = some x)
    (hj : S[j]? = some x) : i = j := by
  obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.mp hj
  have hp := List.pairwise_iff_getElem.mp h
  rcases Nat.lt_trichotomy i j with hlt | heq | hlt
  · exact absurd (e1.trans e2.symm) (hp i j h1 h2 hlt)
  · exact heq
  · exact absurd (e2.trans e1.symm) (hp j i h2 h1 hlt)

/-- What typing gives of the root: its owned lists are fields it has, each
once. -/
structure Has (S : Shape) (R : Real) : Prop where
  nodup : S.lists.Nodup
  field : ∀ f ∈ S.lists, f < R.root.toEnt.fields.length

def Abs.setSlot (σ : Abs) (k : Nat) (a : AVal) : Abs := { σ with slots := setAVal σ.slots k a }

/-- Every entity of list `l` that may be the one looked for: the ones in
focus, and one of each bag, which comes into focus. -/
def Abs.picks (σ : Abs) (l k : Nat) : List Abs :=
  ((List.range σ.foci.length).filterMap fun j =>
    match σ.foci[j]? with
    | some (some x) => if x.list = l then some (σ.setSlot k (.pos j)) else none
    | _ => none) ++
  [false, true].flatMap fun d =>
    ((σ.lists.getD l {}).bag d).flatMap fun t =>
      (((σ.lists.getD l {}).bag d).take t).map fun b =>
        (σ.enter l d t b).setSlot k (.pos σ.fresh)

/-- Every focus before `n` on list `l` but `j` goes back to its bag. -/
def Abs.aloneTo (σ : Abs) (l j : Nat) : Nat → Abs
  | 0 => σ
  | n + 1 =>
    let σ' := σ.aloneTo l j n
    match σ'.foci[n]? with
    | some (some x) => if x.list = l ∧ n ≠ j then σ'.leave n x x.done else σ'
    | _ => σ'

/-- Every focus on list `l` but `j` goes back to its bag. -/
def Abs.alone (σ : Abs) (l j : Nat) : Abs := σ.aloneTo l j σ.foci.length

/-- The root with fields set: no owned list, or one change of one. -/
def aWith (S : Shape) (σ : Abs) (ps : List AVal) (fs : List (Nat × Expr)) :
    Option (List Abs) :=
  let K := σ.known S
  if fs.all fun x => (S.lists.idxOf? x.1).isNone then some [σ.touch σ.states]
  else match fs with
  | [(f, .listUpdate (.field r f') p item)] =>
    if f = f' ∧ aEval K ps σ.slots r = .root then
      match S.lists.idxOf? f, aEval K ps σ.slots p with
      | some l, .pos j =>
        match σ.foci[j]? with
        | some (some x) =>
          if x.list = l then
            (K.of (aEval K (.ent x.states :: ps) σ.slots item)).map fun t => [σ.update j x t]
          else none
        | _ => none
      | _, _ => none
    else none
  | [(f, .append (.field r f') item)] =>
    if f = f' ∧ aEval K ps σ.slots r = .root then
      match S.lists.idxOf? f with
      | some l =>
        if l ∈ σ.looped then none
        else match K.of (aEval K ps σ.slots item) with
        | some t => some [σ.append l t]
        | none =>
          if outside K.plain ps σ.slots 0 item then
            some ((S.starts.getD l []).map fun t => σ.append l t)
          else none
      | none => none
    else none
  | [(f, .listRemoveAt (.field r f') p)] =>
    if f = f' ∧ aEval K ps σ.slots r = .root then
      match S.lists.idxOf? f, aEval K ps σ.slots p with
      | some l, .pos j =>
        match (σ.alone l j).foci[j]? with
        | some (some x) =>
          if x.list = l ∧ l ∉ σ.looped then some [(σ.alone l j).drop j] else none
        | _ => none
      | _, _ => none
    else none
  | _ => none

/-- The root becomes one made outside, in slot `k`: every one it may be, of
those in `states` when these are known. -/
def Abs.born (S : Shape) (σ : Abs) (k : Nat) (states : Option (List Nat)) : List Abs :=
  (S.born.filter fun x => states.all (· == x.1)).map fun x =>
    { σ with
      states := x.1
      lists := x.2.map fun b => { rest := b }
      foci := []
      slots := setAVal (σ.slots.map fun
        | .root | .pos _ => .any
        | a => a) k .root }

/-- `let slot k = e` on an abstract state: every state it may give, or
`none` where the checker does not follow what `e` does to the root. -/
def aLet (S : Shape) (σ : Abs) (ps : List AVal) (k : Nat) (e : Expr) : Option (List Abs) :=
  let K := σ.known S
  let plain :=
    if k = 0 ∧ ¬S.born.isEmpty ∧ outside K.plain ps σ.slots 0 e then
      if σ.looped.isEmpty then some (σ.born S k (K.of (aEval K ps σ.slots e))) else none
    else some [σ.setSlot k (aVal K ps σ.slots e)]
  match e with
  | .listFind (.field r f) _ _ =>
    if aEval K ps σ.slots r = .root then
      match S.lists.idxOf? f with
      | some l => some (σ.setSlot k (.int (-1)) :: σ.picks l k)
      | none => plain
    else plain
  | .entityMove r d t _ =>
    if aEval K ps σ.slots r = .root then
      some [(σ.touch (σ.states.set d t)).setSlot k .root]
    else plain
  | .entityWith r fs =>
    if aEval K ps σ.slots r = .root then
      (aWith S σ ps fs).map (·.map fun σ' => σ'.setSlot k .root)
    else plain
  | _ => plain


end Entia.States
