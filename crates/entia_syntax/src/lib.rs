//! Entia syntax. E0 contains the lexer (SPEC.md §1.1, §2); the error-tolerant
//! parser and canonical formatter arrive in E1.

pub mod lexer;

pub use lexer::{Keyword, Token, TokenKind, lex, lex_bytes};
