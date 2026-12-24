# Stress test: an order flow

A realistic order flow in five groups: customers, stock with
reservations, orders with lines, payments through a payment service
provider (PSP) with refunds, and shipping. It began on 2026-11-30 as a
sketch in the Entia we wanted, to find where the design could not follow;
on 2026-12-12 it became a program that checks and runs. What the language
cannot express yet was cut. [GAPS.md](GAPS.md) says what happened to each
gap of the sketch, what was cut and what was found on the way.

## Groups

| Folder | Holds |
| --- | --- |
| `customers/` | `Customer`, kept by email; commands that keep customers in `db.json` |
| `inventory/` | `StockItem` with `available` and `reserved` counts; commands that keep stock in `db.json` |
| `sales/` | `Order` with its `OrderLine`s and three dimensions: `lifecycle`, `billing`, `fulfillment` |
| `payments/` | `Payment` with its `Refund`s |
| `shipping/` | `Shipment` |
| `flows/` | Commands that run one story end to end across all groups |

The rules on numbers are the actions' `requires` (`reserve` needs
`quantity <= available`, `requestRefund` needs `refunded + refundAmount
<= amount`), proved where a command calls them. The rules on states are invariants that `entia check` proves
for every order and payment (`Order`: a cancelled order holds no money and
no reserved line; nothing ships unpaid; a completed order was delivered).

## Running

Install the tool once (see the top-level README), then in this folder:

```
entia check
entia run happyPath           # placed, paid, shipped, delivered, completed
entia run placeOrder          # two lines reserve their stock
entia run cancelPlaced        # stock released, order cancelled
entia run cancelAuthorized    # payment voided first, then cancelled
entia run paymentDeclined     # the PSP says no; order cancelled
entia run refundInParts       # one refund succeeds, one fails at the PSP
entia run lostParcel          # the carrier loses the parcel
entia run outOfStock 12        # fails: OutOfStock, 10 available
entia run cancelPaid true       # fails: HoldsMoney
entia run shipUnpaid false      # fails: NotPaid
entia run refundTooMuch 1000    # fails: MoreThanCaptured, 250 left
```

A flow runs in memory and starts from nothing each time: a command that
keeps its data in a store cannot make or read order lines yet (GAPS.md
G24). Customers and stock can be kept in `db.json`:

```
entia run registerCustomer ann@example.com Ann
entia run suspendCustomer ann@example.com "too many returns"
entia run anonymizeCustomer ann@example.com
entia run addStock MUG-01 10
entia run receiveStock MUG-01 4
entia run countStock MUG-01 12
entia run listStock           # MUG-01: 12 available, 0 reserved
entia run discontinueStock MUG-01
```

Delete `db.json` to start over.

## Cut from the sketch

Jobs (payment expiry, reactions to events), events, queries other than
`listStock`, permissions, the PSP webhook endpoint, money with currencies
and VAT, times in states, partial shipments, shipments of some lines,
order totals, and failures that carry data. GAPS.md says why for each.
