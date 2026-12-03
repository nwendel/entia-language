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
echo "Building entia (the first build takes a few minutes)..."
cargo install --path "$repo/crates/entia_cli" --locked --force --quiet
echo
echo "Installed. Try it:"
echo "  cd $repo/examples/orders"
echo "  entia run"
echo "  entia run shipOrder"
