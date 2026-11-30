import Entia.Core.Check

/-!
# Hand-elaborated conformance cases

Core IR for some conformance cases and the showcase aggregate, checked with the
reference checker at build time (`#guard`). The conformance suite runs the
reference checker on Rust-exported Core IR for every case (see `Main.lean`);
these remain as fast build-time smoke tests.
-/

namespace Entia.Examples
open Entia.Core

def dim (name : Name) (states : List Name) : Dimension :=
  ⟨name, states.map fun s => { name := s }⟩

/-- A change action moving one dimension. -/
def act (name : Name) (d : Nat) (sources : List Nat) (target : Nat)
    (guard : TagExpr := .lit true) : Action :=
  { name, moves := [⟨d, sources, target⟩], guard }

/-- conformance/aggregates/order-showcase (actions in file name order) -/
def orderShowcase : AggregateDecl where
  name := "Order"
  dims := [
    dim "lifecycle" ["Draft", "Placed", "Confirmed", "Cancelled"],
    dim "payment" ["Unpaid", "Captured", "Refunded"],
    dim "fulfillment" ["NotShipped", "Shipped", "Delivered"]]
  actions := [
    act "toCancelledFromConfirmed" 0 [2] 3 (.is 2 [0]),
    act "toCancelledFromDraftOrPlaced" 0 [0, 1] 3,
    act "toCaptured" 1 [0] 1 (.is 0 [1, 2]),
    act "toConfirmed" 0 [1] 2,
    act "toDelivered" 2 [1] 2,
    act "toPlaced" 0 [0] 1,
    act "toRefunded" 1 [1] 2 (.is 0 [3]),
    act "toShipped" 2 [0] 1 (.and (.is 0 [2]) (.is 1 [1]))]
  invariants := [
    ⟨"noShippingCancelled", .not (.and (.is 2 [1, 2]) (.is 0 [3]))⟩,
    ⟨"shippedMeansPaid", .or (.not (.is 2 [1, 2])) (.is 1 [1])⟩]

#guard orderShowcase.summary == []

/-- conformance/invariants/violated-with-counterexample -/
def unguardedShipping : AggregateDecl where
  name := "Order"
  dims := [dim "lifecycle" ["Draft", "Confirmed", "Cancelled"],
           dim "fulfillment" ["NotShipped", "Shipped"]]
  actions := [
    act "cancel" 0 [0, 1] 2,
    act "confirm" 0 [0] 1,
    act "ship" 1 [0] 1]
  invariants := [⟨"cancelledIsNotShipped", .not (.and (.is 0 [2]) (.is 1 [1]))⟩]

#guard unguardedShipping.summary ==
  ["E0300 cancelledIsNotShipped: [cancel [lifecycle: Draft -> Cancelled], \
    ship [fulfillment: NotShipped -> Shipped]]"]

/-- conformance/invariants/guard-proves-invariant -/
def guardedShipping : AggregateDecl :=
  { unguardedShipping with
    actions := [
      act "cancel" 0 [0, 1] 2 (.is 1 [0]),
      act "confirm" 0 [0] 1,
      act "ship" 1 [0] 1 (.is 0 [1])] }

#guard guardedShipping.summary == []

/-- conformance/invariants/violated-in-initial-state -/
def startsDone : AggregateDecl where
  name := "Task"
  dims := [dim "lifecycle" ["Open", "Done"]]
  invariants := [⟨"startsDone", .is 0 [1]⟩]

#guard startsDone.summary == ["E0300 startsDone: []", "W0301 lifecycle.Done"]

/-- One action moving two dimensions at once breaks a rule that single
moves keep (conformance/actions/multi-dimension-move). -/
def cancelAndShip : AggregateDecl where
  name := "Order"
  dims := [dim "lifecycle" ["Open", "Cancelled"], dim "fulfillment" ["NotShipped", "Shipped"]]
  actions := [
    { name := "cancelShipped", moves := [⟨0, [0], 1⟩, ⟨1, [0], 1⟩] }]
  invariants := [⟨"cancelledIsNotShipped", .not (.and (.is 0 [1]) (.is 1 [1]))⟩]

#guard cancelAndShip.summary ==
  ["E0300 cancelledIsNotShipped: [cancelShipped [lifecycle: Open -> Cancelled, \
    fulfillment: NotShipped -> Shipped]]"]

/-- `new` actions choose the start states; a delete action has no successor
(conformance/actions/new-start-states, delete-action). -/
def importedOrder : AggregateDecl where
  name := "Order"
  dims := [dim "lifecycle" ["Draft", "Placed", "Archived"]]
  creates := [{ name := "draft", start := [0] }, { name := "import", start := [1] }]
  actions := [
    { name := "purge", delete := true, guard := .is 0 [2] },
    act "submit" 0 [0] 1]
  invariants := [⟨"neverArchived", .not (.is 0 [2])⟩]

#guard importedOrder.summary == ["W0301 lifecycle.Archived", "W0302 action 0"]
#guard importedOrder.initials == [[0], [1]]

/-- conformance/invariants/dead-transition-warning -/
def deadReview : AggregateDecl where
  name := "Task"
  dims := [dim "lifecycle" ["Open", "Done"], dim "review" ["Pending", "Approved"]]
  actions := [
    act "approve" 1 [0] 1 (.and (.is 0 [0]) (.is 0 [1])),
    act "finish" 0 [0] 1]

#guard deadReview.summary == ["W0301 review.Approved", "W0302 action 0"]

end Entia.Examples
