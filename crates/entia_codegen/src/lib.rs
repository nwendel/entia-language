//! Compiles the run form of a checked program (`entia_check::run`) to one
//! WebAssembly module with garbage-collected types (SPEC.md §12.5). The
//! module exports `memory` and one function per command; calling it runs
//! the command and leaves its JSON result in memory.

mod build;
mod runtime;

pub use build::{Check, CheckedRule, compile, compile_checked};
