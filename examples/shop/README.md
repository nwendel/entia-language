# Shop: orders kept in a file

Commands that keep their orders in `FileDb` (SPEC.md §7.28): `db.json` in
this folder, plain JSON you can open and read. `placeOrder` places an order,
inserts it and, once it is saved, writes its id (`placed Order/1`, a
`defer`red write, SPEC.md §7.32.3); `confirmOrder` gets one by its id and confirms it, and the
file gets the change; `listOrders` writes the number of every order.

```
cd examples/shop
entia run placeOrder A-1001 3
entia run placeOrder A-1002 5
entia run confirmOrder Order/2 Ada
entia run listOrders
entia run confirmOrder Order/2 Bob    # NotEnabled: the file stays as it was
entia run confirmOrder Order/9 Bob    # NotFound
```

A command that fails changes nothing. Two runs on this folder at the same
time wait for each other (the lock file `db.json.lock`). Delete `db.json`
to start over.
