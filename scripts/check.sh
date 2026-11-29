#!/usr/bin/env bash
# The one pass/fail command: formatting, lints, unit tests, conformance,
# Lean build, and the open proof obligations. CI runs exactly this.
set -euo pipefail
cd "$(dirname "$0")/.."

cargo fmt --all --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace --quiet
cargo build --workspace --quiet
target/debug/entia-conformance --impl target/debug/entia

if command -v lake >/dev/null 2>&1; then
  (cd proofs && lake build)
  # Open obligations are tracked like failing tests, but do not fail the build.
  sorries=$(grep -rn --include='*.lean' -w 'sorry' proofs/Entia | grep -v '^\s*--' || true)
  echo "open proof obligations (sorry): $(printf '%s' "$sorries" | grep -c . || true)"
  printf '%s\n' "$sorries"
else
  echo "lake not found: skipping the Lean build (CI runs it)" >&2
fi
