# Entia

**A personal experiment**, not meant for production use; it may change
completely at any time.

Entia is a statically typed, declaration-first language for line-of-business
applications, designed to be written by AI: strict, provable, one way to do things.

Where the ideas come from:

- Domain-Driven Design: values, entities, aggregates
- Eiffel, Dafny, SPARK: `requires`, `ensures`, invariants, proved at build time
- Ada: `:=` and readable words over symbols
- Elm: the client model
- F#: the pipeline `|>`
- Z3: the prover that checks your rules at build time
- Lean: the proofs behind the compiler

*Entia non sunt multiplicanda praeter necessitatem*: "entities must not be
multiplied beyond necessity" (Occam's razor), where the name comes from.

## Try it

Install with `install.cmd` on Windows or `scripts/install.sh` elsewhere
(needs [Rust](https://rustup.rs)), then:

```
cd examples/orders
entia check
entia run shipOrder
```

## Read more

[SPEC.md](SPEC.md), [PLAN.md](PLAN.md), [docs/CONTEXT.md](docs/CONTEXT.md),
[docs/AUTHORING.md](docs/AUTHORING.md).
