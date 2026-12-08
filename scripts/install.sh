#!/usr/bin/env bash
# Installs the `entia` developer tool: builds it once and puts it in
# ~/.cargo/bin, which rustup already added to PATH. Run it again after
# pulling changes to update the tool.
set -euo pipefail
repo="$(cd "$(dirname "$0")/.." && pwd)"
if ! command -v cargo >/dev/null 2>&1; then
  echo "Rust is not installed. Install it from https://rustup.rs, open a new terminal, and run this script again." >&2
  exit 1
fi
echo "Building entia. The first build also builds the Z3 prover from source, which can take 30 minutes or more; later builds are quick."
if ! cargo install --path "$repo/crates/entia_cli" --locked --force --quiet; then
  # Z3 needs CMake, a C++ compiler and Python. Without them, install the
  # tool without the prover so that everything else works.
  echo
  echo "The build with the prover failed (see the messages above). Building without it..."
  cargo install --path "$repo/crates/entia_cli" --locked --force --quiet --no-default-features
  echo
  echo "Installed WITHOUT the prover: programs with 'invariant' in a value or 'requires' on a function are refused."
  echo "To get the prover, install CMake, a C++ compiler and Python, then run this script again."
fi
echo
echo "Installed. Try it:"
echo "  cd $repo/examples/orders"
echo "  entia run"
echo "  entia run shipOrder"
