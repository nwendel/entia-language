import Entia.Core.StateRuns

/-!
# Loops and whole bodies on abstract states (SPEC.md §7.14.7)

`aBlock` runs a body on an abstract state and gives every way it may end.
A loop is run until no round gives a state that was not seen; a loop over
an owned list, `0` to its last position, takes each entity once: the ones
it is done with are marked, and only where none is left does the body go
on. `aBlock_sound`: a real run ends in one of those ways.
-/

namespace Entia.States
open Entia.Core Entia.Run

/-- The ways a body may end: the state then, and the value returned, or
none where its end is reached. -/
abbrev Ends := List (Abs × Option AVal)

/-- What `f` gives for every one, together. -/
def collect {α β : Type} (f : α → Option (List β)) : List α → Option (List β)
  | [] => some []
  | x :: xs =>
    match f x, collect f xs with
    | some ys, some zs => some (ys ++ zs)
    | _, _ => none

/-- The loop is done with the entity in focus `j`. -/
def Abs.mark (σ : Abs) (j : Nat) (x : Focus) : Abs :=
  { σ with foci := setFocus σ.foci j (some { x with done := true }) }

/-- The next round of the loop over list `l`: any entity it is not done
with, its position in slot `k`. -/
def Abs.nexts (σ : Abs) (l k : Nat) : List Abs :=
  ((List.range σ.foci.length).filterMap fun j =>
    match σ.foci[j]? with
    | some (some x) =>
      if x.list = l ∧ x.done = false then some ((σ.mark j x).setSlot k (.pos j)) else none
    | _ => none) ++
  (σ.lists.getD l {}).rest.flatMap fun t =>
    ((σ.lists.getD l {}).rest.take t).map fun b =>
      ((σ.enter l false t b).mark σ.fresh ⟨l, t, false⟩).setSlot k (.pos σ.fresh)

/-- Every focus before `n` that no slot names goes back to its bag. -/
def Abs.tidyTo (σ : Abs) : Nat → Abs
  | 0 => σ
  | n + 1 =>
    match (σ.tidyTo n).foci[n]? with
    | some (some x) => if (σ.tidyTo n).slots.contains (.pos n) then σ.tidyTo n
        else (σ.tidyTo n).leave n x x.done
    | _ => σ.tidyTo n

/-- The end of a round: the slots of the loop's body mean nothing now. -/
def Abs.tidy (σ : Abs) (k : Nat) : Abs :=
  let σ' := { σ with slots := σ.slots.take k }
  σ'.tidyTo σ'.foci.length

/-- How a loop walks. -/
inductive Walk where
  /-- Over integers that are no positions of an owned list. -/
  | free
  /-- Over an owned list that a loop around it walks: any entity. -/
  | any (l : Nat)
  /-- Over an owned list: each entity once. -/
  | once (l : Nat)
  deriving Repr, DecidableEq

/-- No loop is done with any entity of list `l`. -/
def Abs.unwalked (σ : Abs) (l : Nat) : Bool :=
  (σ.lists.getD l {}).done.isEmpty && σ.foci.all fun
    | some x => x.list != l || !x.done
    | none => true

def walkOf (S : Shape) (σ : Abs) (ps : List AVal) (a b : Expr) : Walk :=
  match a, b with
  | .int 0, .arith .sub false (.count (.field r f)) (.int 1) =>
    if aEval (σ.known S) ps σ.slots r = .root then
      match S.lists.idxOf? f with
      | some l => if l ∈ σ.looped then .any l else if σ.unwalked l then .once l else .free
      | none => .free
    else .free
  | _, _ => .free

def Walk.enter (σ : Abs) : Walk → Abs
  | .once l => { σ with looped := l :: σ.looped }
  | _ => σ

def Walk.starts (k : Nat) (σ : Abs) : Walk → List Abs
  | .free => [σ.setSlot k .made]
  | .any l => σ.picks l k
  | .once l => σ.nexts l k

/-- The loop over list `l` has ended: it is done with none. -/
def Abs.reset (σ : Abs) (l : Nat) (looped : List Nat) : Abs :=
  { σ with
    lists := σ.lists.set l { rest := (σ.lists.getD l {}).done, done := [] }
    foci := σ.foci.map fun
      | some x => some (if x.list = l then { x with done := false } else x)
      | none => none
    looped }

/-- The state after a loop, if it may end where it is: a loop over a list
does where no entity is left. -/
def Walk.leave (looped : List Nat) (σ : Abs) : Walk → Option Abs
  | .once l =>
    if (σ.lists.getD l {}).rest.isEmpty && σ.foci.all fun
        | some x => x.list != l || x.done
        | none => true
    then some (σ.reset l looped) else none
  | _ => some σ

/-- Every state the rounds give, from the ones in the second argument on,
with what a round gives from each. -/
def close (round : Abs → Option Ends) : Nat → List Abs → List (Abs × Ends) →
    Option (List (Abs × Ends))
  | _, [], seen => some seen
  | 0, _ :: _, _ => none
  | n + 1, σ :: todo, seen =>
    if seen.any (·.1 = σ) then close round n todo seen
    else match round σ with
      | some outs =>
        close round n
          ((outs.filterMap fun o => if o.2.isNone then some o.1 else none) ++ todo)
          ((σ, outs) :: seen)
      | none => none

/-- Every way a body may end from an abstract state, or `none` where the
checker cannot follow it. -/
def aBlock (fuel : Nat) (S : Shape) (ps : List AVal) : Block → Abs → Option Ends
  | .done, σ => some [(σ, none)]
  | .ret e, σ => some [(σ, some (aEval (σ.known S) ps σ.slots e))]
  | .letS k e rest, σ =>
    match aLet S σ ps k e with
    | some σs => collect (aBlock fuel S ps rest) σs
    | none => none
  | .check _ _ rules rest, σ =>
    if rules.any fun c => aEval (σ.known S) ps σ.slots c.1 = .bool false then some []
    else aBlock fuel S ps rest σ
  | .ifS c thn els rest, σ =>
    let v := aEval (σ.known S) ps σ.slots c
    match (if v = .bool false then some [] else aBlock fuel S ps thn σ),
        (if v = .bool true then some [] else aBlock fuel S ps els σ) with
    | some xs, some ys =>
      collect (fun
        | (σ', none) => aBlock fuel S ps rest σ'
        | (σ', some a) => some [(σ', some a)]) (xs ++ ys)
    | _, _ => none
  | .loop k a b body rest, σ =>
    let walk := walkOf S σ ps a b
    let round := fun σ' => (collect (aBlock fuel S ps body) (walk.starts k σ')).map
      (·.map fun o => if o.2.isNone then (o.1.tidy k, none) else o)
    match close round fuel [walk.enter σ] [] with
    | some seen =>
      match collect (aBlock fuel S ps rest) (seen.filterMap fun p => walk.leave σ.looped p.1) with
      | some ends => some (seen.flatMap (·.2.filter (·.2.isSome)) ++ ends)
      | none => none
    | none => none
  -- What a command does is not in the body of an action.
  | _, _ => none


end Entia.States
