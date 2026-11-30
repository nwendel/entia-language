# Orders: a program you can run

An order with lines (entities with their own states), its actions, and
three commands. `sales/shipOrder.entia` runs an order through to shipped;
`sales/shipTooEarly.entia` tries to ship while a line is still open, so the
action fails and the command keeps nothing; `sales/cancelConfirmed.entia`
cancels a confirmed order and a draft: the first keeps its `confirmedAt`,
the second has none (SPEC.md §7.12.3.1).

```
entia check examples/orders
entia run examples/orders shipOrder
entia run examples/orders shipOrder --trace     # the order after every member
entia run examples/orders shipTooEarly          # result "failed", exit code 1
entia run examples/orders cancelConfirmed       # a cancelled order keeps its confirmation time
entia build examples/orders -o orders.wasm      # the WebAssembly module
```

The module needs nothing from its host. In Node 22 or later:

```js
import { readFileSync } from "node:fs";
const { instance } = await WebAssembly.instantiate(readFileSync("orders.wasm"));
const length = instance.exports.shipOrder(0); // 1 for a trace
const bytes = new Uint8Array(instance.exports.memory.buffer, 0, length);
console.log(new TextDecoder().decode(bytes));
```

What the commands and the result mean: SPEC.md §7.16 and §12.
