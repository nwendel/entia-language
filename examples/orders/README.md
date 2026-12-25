# Orders: a program you can run

An order with lines (entities with their own states), its actions, and
three commands. `sales/shipOrder.command.entia` runs an order through to shipped;
`sales/shipTooEarly.command.entia` with `false` finds a line still open, fails with
`NotPicked` and keeps nothing (without its `if` the call of `ship` does not build, because the
rule `allPicked` may not hold there); `sales/cancelConfirmed.command.entia`
cancels a confirmed order and a draft: the first keeps its `confirmedAt`,
the second has none (SPEC.md §7.12.3.1).

Install the tool once (see the top-level README), then in this folder:

```
cd examples/orders
entia check
entia run                        # lists the commands
entia run shipOrder
entia run shipOrder --trace      # the order after every member
entia run shipTooEarly false     # result "failed", exit code 1
entia run cancelConfirmed        # a cancelled order keeps its confirmation time
entia build                      # writes orders.wasm, the WebAssembly module
```

From the repository root the same works with the folder in front:
`entia run examples/orders shipOrder`.

The module needs nothing from its host. In Node 22 or later:

```js
import { readFileSync } from "node:fs";
const { instance } = await WebAssembly.instantiate(readFileSync("orders.wasm"));
const length = instance.exports.shipOrder(0); // 1 for a trace
const bytes = new Uint8Array(instance.exports.$memory.buffer, 0, length);
console.log(new TextDecoder().decode(bytes));
```

What the commands and the result mean: SPEC.md §7.16 and §12.
