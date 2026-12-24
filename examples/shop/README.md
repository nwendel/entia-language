# Shop: orders kept in a file

Commands that keep their orders in `FileDb` (SPEC.md §7.28): `db.json` in
this folder, plain JSON you can open and read. An order declares its
identity, `identity number: String` (SPEC.md §7.33), and the file lists the
orders by it. `placeOrder` places an order, inserts it and, once it is
saved, writes its number (`placed A-1001`, a `defer`red write, SPEC.md
§7.32.3); `confirmOrder` gets one by its number and confirms it, and the
file gets the change; `listOrders` writes the number of every order.

```
cd examples/shop
entia run placeOrder A-1001 3
entia run placeOrder A-1002 5
entia run confirmOrder A-1002 Ada
entia run listOrders
entia run placeOrder A-1001 9         # AlreadyStored: the number is taken
entia run confirmOrder A-1002 Bob     # AlreadyConfirmed: the file stays as it was
entia run confirmOrder A-9999 Bob     # NotFound
```

A command that fails changes nothing. Two runs on this folder at the same
time wait for each other (the lock file `db.json.lock`). Delete `db.json`
to start over (one written before orders declared their identity, with
`Order/1` in it, is refused with `BrokenDatabase`).
