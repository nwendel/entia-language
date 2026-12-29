//! Compiles the run form of a checked program (`entia_check::run`) to one
//! WebAssembly module with garbage-collected types (SPEC.md §12.5). The
//! module exports its memory ([`MEMORY`]) and one function per command;
//! calling it runs the command and leaves its JSON result in memory.

mod build;
mod runtime;

pub use build::{Check, CheckedRule, compile, compile_checked, compile_constants, compile_to_run};

/// The name a module exports its memory by: one that no command can have
/// (SPEC.md §12.5).
pub const MEMORY: &str = "$memory";

/// The function `() -> length` that leaves the steps of the trace so far in
/// memory, which a module with a store has: when a store cannot be read the
/// host ends the run, and writes its result (SPEC.md §7.28.7).
pub const TRACE: &str = "$trace";
