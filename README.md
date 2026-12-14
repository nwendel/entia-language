# Entia

**A personal experiment.** Entia is a language I am designing for fun and
learning. It is not meant for production use, may change completely at any
time, and comes with no support.

Entia is a statically typed, declaration-first language for line-of-business
applications, designed to be written by AI: strict, provable, one way to do things.

Inspired by Domain-Driven Design (values, entities, aggregates), Eiffel and
Dafny (contracts proved at build time), Ada (`:=`, readable words over
symbols) and Elm (the client model).

*Entia non sunt multiplicanda praeter necessitatem.*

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
