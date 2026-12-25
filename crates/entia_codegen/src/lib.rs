//! Compiles the run form of a checked program (`entia_check::run`) to one
//! WebAssembly module with garbage-collected types (SPEC.md §12.5). The
//! module exports its memory ([`MEMORY`]) and one function per command;
//! calling it runs the command and leaves its JSON result in memory.

mod build;
mod runtime;

pub use build::{Check, CheckedRule, compile, compile_checked};

/// The name a module exports its memory by: one that no command can have
/// (SPEC.md §12.5).
pub const MEMORY: &str = "$memory";
