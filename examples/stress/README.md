# Stress test: an order flow in the Entia we want

These files are **not valid Entia today**. They are a realistic order flow
(customers, stock with reservations, orders with lines, payments through an
external payment service provider, refunds, shipping, cancellation,
expiry) written in the syntax Entia *should* have, to find where the
current design (SPEC v0, E0–E3, E4 private actions) cannot follow.

The gap report is [GAPS.md](GAPS.md). Every `// GAP Gn` comment in a file
points at a numbered gap there.

The examples were first written against the owned-lines proposal and then
aligned with SPEC §7.14 and §7.15 as committed in 496681a.

`scripts/check.sh` and the conformance runner do not look at `examples/`,
so these files never break the build. `entia check examples/stress` reports
hundreds of `E0900` and `E0100` diagnostics, which is expected.

## Groups

| Folder | Owns | Talks to others through |
| --- | --- | --- |
| `shared/` | `Money`, `Currency`, `Address`, `Sku`, money functions | (pure values and functions) |
| `customers/` | `Customer` | read by everyone |
| `inventory/` | `StockItem`, `Warehouse` | `onShipmentDispatched` handler, `reservationDrift` query |
| `sales/` | `Order` with owned lines | `placeOrder`, `cancelOrder` call inventory actions (G5); handlers for payment and shipping events |
| `payments/` | `Payment` with owned refunds | `onOrderPlaced` calls the PSP; `pspWebhook` inbound |
| `shipping/` | `Shipment` | emits `ShipmentDispatched` |

## Syntax used beyond SPEC v0

Marked by where it comes from, so nobody reads a guess as a decision.

| Construct | Example | Source |
| --- | --- | --- |
| aggregates, dimensions, tag invariants, change actions (constructors and deletions since D1), `when`, moves, `private action` | `Order.aggregate.entia`, `Order.cancel.action.entia` | SPEC §7.12, §7.13 (decided) |
| owned entities (`entity OrderLine` with `key` and a dimension, `List<OrderLine>`), `lines[id].status: A -> B`, `for each`, `if` on tags, `all`/`any`/`no lines.status is S` | `OrderLine.entia`, `Order.place.action.entia` | SPEC §7.14 (decided, E5) |
| `fails A | B` in the header, `fail Name { ... }`, built-in `NotEnabled`/`NotFound`/`DuplicateKey` | `StockItem.reserve.action.entia` | SPEC §7.15 (decided in E5, removed in A1, 2026-12-11) |
| data conditions in `if` (`quantity <= 0`), quantifiers over line data (`all line in lines: line.quantity > 0`), `fail` payloads that are fields | `StockItem.reserve.action.entia` | not designed; E0900 `expression` in SPEC 7.14.6 (G6) |
| expressions in action bodies (`reserved := reserved + quantity`) | everywhere | not designed (G6) |
| `rule name { <bool expr>, }` data rules on aggregates | `StockItem.aggregate.entia` | CONTEXT sketch (`rule totalCoversLines`); semantics not designed (G3) |
| derived fields `name: Type = expr` | `StockItem.available` | guess (G15) |
| `union` kind | `Currency`, `CancelReason`, command failure sets | guess (G8) |
| `fail` inside a creating action (a constructor since D1) | `Shipment.prepare.action.entia` | reserved in SPEC 7.15.2 (G13) |
| `command`, `query`, `event`, `job`, `permission`, `function` | `placeOrder.command.entia` | reserved kinds; bodies sketched from CONTEXT |
| `job ... on <event>`, `job ... for Order on enter ... at ...` | `expireUnpaidOrder.job.entia` | CONTEXT "instance scheduling", syntax guessed (G10) |
| `endpoint ... authenticated by ...` | `pspWebhook.endpoint.entia` | new, no kind exists (G11) |
| `transaction { ... }` inside a job | `onOrderPlaced.job.entia` | new (G11) |

## Not modelled

Returns (RMA), invoicing and bookkeeping export, promotions and discounts,
per-country VAT, multi-warehouse allocation, backorders, partial capture.
Each of them would add more of the same gaps (mostly G1, G3, G4), not new
kinds of gaps.
