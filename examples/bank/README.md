# Bank: actions that work values out

An `Account` keeps a balance. Its actions compute with it (SPEC.md
§7.12.11): `deposit` works out `let total := balance + amount` and counts
deposits over 100 with an `if` on data; `withdraw` asks for enough money
with a rule on data that calls the function `fee`; `close` keeps the last
balance in the `Closed` state. Each line reads the account as the lines
above it left it. `overdraw` tests what `withdraw` asks for before it calls
it: without the two `if`s it does not build.

```
cd examples/bank
entia run everyday     # balance 200, one large deposit, closed
entia run overdraw true 10     # fails with AccountClosed
entia run overdraw false 50    # fails with NotEnoughMoney, balance 10
```
