import Entia.Core.Check

/-!
# Hand-elaborated conformance cases

Core IR for the E2 conformance cases and the showcase entity, checked with
the reference checker at build time (`#guard`). Until the Rust front end
exports Core IR (E2), these keep the reference checker and the expected
results in `conformance/` in agreement by hand.
-/

namespace Entia.Examples
open Entia.Core

def dim (name : Name) (states : List Name) : Dimension :=
  ⟨name, states.map fun s => { name := s }⟩

/-- conformance/entities/order-showcase -/
def orderShowcase : EntityDecl where
  name := "Order"
  dims := [
    dim "lifecycle" ["Draft", "Placed", "Confirmed", "Cancelled"],
    dim "payment" ["Unpaid", "Captured", "Refunded"],
    dim "fulfillment" ["NotShipped", "Shipped", "Delivered"]]
  transitions := [
    { dim := 0, sources := [0], target := 1 },
    { dim := 0, sources := [1], target := 2 },
    { dim := 0, sources := [0, 1], target := 3 },
    { dim := 0, sources := [2], target := 3, guard := .is 2 [0] },
    { dim := 1, sources := [0], target := 1, guard := .is 0 [1, 2] },
    { dim := 1, sources := [1], target := 2, guard := .is 0 [3] },
    { dim := 2, sources := [0], target := 1, guard := .and (.is 0 [2]) (.is 1 [1]) },
    { dim := 2, sources := [1], target := 2 }]
  invariants := [
    ⟨"no-shipping-cancelled", .not (.and (.is 2 [1, 2]) (.is 0 [3]))⟩,
    ⟨"shipped-means-paid", .or (.not (.is 2 [1, 2])) (.is 1 [1])⟩]

#guard orderShowcase.summary == []

/-- conformance/invariants/violated-with-counterexample -/
def unguardedShipping : EntityDecl where
  name := "Order"
  dims := [dim "lifecycle" ["Draft", "Confirmed", "Cancelled"],
           dim "fulfillment" ["NotShipped", "Shipped"]]
  transitions := [
    { dim := 0, sources := [0], target := 1 },
    { dim := 0, sources := [0, 1], target := 2 },
    { dim := 1, sources := [0], target := 1 }]
  invariants := [⟨"cancelled-is-not-shipped", .not (.and (.is 0 [2]) (.is 1 [1]))⟩]

#guard unguardedShipping.summary ==
  ["E0300 cancelled-is-not-shipped: [lifecycle: Draft -> Cancelled, \
    fulfillment: NotShipped -> Shipped]"]

/-- conformance/invariants/guard-proves-invariant -/
def guardedShipping : EntityDecl :=
  { unguardedShipping with
    transitions := [
      { dim := 0, sources := [0], target := 1 },
      { dim := 0, sources := [0, 1], target := 2, guard := .is 1 [0] },
      { dim := 1, sources := [0], target := 1, guard := .is 0 [1] }] }

#guard guardedShipping.summary == []

/-- conformance/invariants/violated-in-initial-state -/
def startsDone : EntityDecl where
  name := "Task"
  dims := [dim "lifecycle" ["Open", "Done"]]
  invariants := [⟨"starts-done", .is 0 [1]⟩]

#guard startsDone.summary == ["E0300 starts-done: []", "W0301 lifecycle.Done"]

/-- conformance/invariants/showcase-mutation-shipped-means-paid -/
def shippedUnpaid : EntityDecl where
  name := "Order"
  dims := [dim "lifecycle" ["Draft", "Confirmed"],
           dim "payment" ["Unpaid", "Captured"],
           dim "fulfillment" ["NotShipped", "Shipped"]]
  transitions := [
    { dim := 0, sources := [0], target := 1 },
    { dim := 2, sources := [0], target := 1, guard := .is 0 [1] }]
  invariants := [⟨"shipped-means-paid", .or (.not (.is 2 [1])) (.is 1 [1])⟩]

#guard shippedUnpaid.summary ==
  ["E0300 shipped-means-paid: [lifecycle: Draft -> Confirmed, \
    fulfillment: NotShipped -> Shipped]",
   "W0301 payment.Captured"]

/-- conformance/invariants/unreachable-state-warning -/
def archivedUnreachable : EntityDecl where
  name := "Task"
  dims := [dim "lifecycle" ["Open", "Done", "Archived"]]
  transitions := [{ dim := 0, sources := [0], target := 1 }]

#guard archivedUnreachable.summary == ["W0301 lifecycle.Archived"]

/-- conformance/invariants/dead-transition-warning -/
def deadReview : EntityDecl where
  name := "Task"
  dims := [dim "lifecycle" ["Open", "Done"], dim "review" ["Pending", "Approved"]]
  transitions := [
    { dim := 0, sources := [0], target := 1 },
    { dim := 1, sources := [0], target := 1, guard := .and (.is 0 [0]) (.is 0 [1]) }]

#guard deadReview.summary == ["W0301 review.Approved", "W0302 transition 1"]

end Entia.Examples
