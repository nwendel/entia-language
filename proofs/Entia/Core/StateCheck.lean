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

/-- What an action does from a state between actions when `given` is known
of its arguments: every state it may leave, or `none` where the checker
cannot follow it. -/
def aAction (fuel : Nat) (S : Shape) (act : BodyAction) (given : List AVal) (σ : Abs) :
    Option Ends :=
  -- A deletion leaves no aggregate.
  if act.delete then some []
  else match act.body with
  | .letS 0 (.param 0) body =>
    match aBlock fuel S (.ent σ.states :: given) body { σ with slots := [.root] } with
    | some ends =>
      -- An action gives its aggregate, nothing else.
      if given.all AVal.Fixed && ends.all fun o => o.2.isNone || o.2 = some .root then
        some (ends.filterMap fun o => o.2.map fun _ => (o.1.rest, none))
      else none
    | none => none
  | _ => none

/-- Every state the actions reach from `starts`, each with every choice of
what may be known of its arguments. -/
def explore (fuel : Nat) (S : Shape) (acts : List (BodyAction × List (List AVal)))
    (starts : List Abs) : Option (List Abs) :=
  (close (fun σ => collect (fun act =>
    collect (fun given => aAction fuel S act.1 given σ) act.2) acts) fuel starts []).map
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


end Entia.States
