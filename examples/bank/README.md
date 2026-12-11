# Bank: actions that work values out

An `Account` keeps a balance. Its actions compute with it (SPEC.md
§7.12.11): `deposit` works out `let total := balance + amount` and counts
deposits over 100 with an `if` on data; `withdraw` asks for enough money
with a rule on data that calls the function `fee`; `close` keeps the last
balance in the `Closed` state. Every expression reads the account as it was
before the action.

```
cd examples/bank
entia run everyday     # balance 200, one large deposit, closed
entia run overdraw     # NotEnabled: both isOpen and enough are broken
```
