#!/usr/bin/env bash
# Run from any directory after fetching the pinned Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -f "$tmp/audit" "$tmp/oracle"; rmdir "$tmp"' EXIT
lake build
lake env lean Audit.lean | tee "$tmp/audit"
expected=$(grep -c '^#print axioms ' Audit.lean)
actual=$(grep -Ec "depends on axioms: \\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\\]$" "$tmp/audit")
if [[ "$expected" != "$actual" ]]; then
    echo "Expected $expected audited declarations with standard axioms, got $actual." >&2
    exit 1
fi

manifest=experiments/Cargo.toml
cargo test --release --locked --manifest-path "$manifest" --all-targets
cargo run --release --locked --manifest-path "$manifest"
cargo run --release --locked --manifest-path "$manifest" --example four
cargo run --release --locked --manifest-path "$manifest" --example oracle >"$tmp/oracle"
diff -u experiments/results/oracle.txt "$tmp/oracle"

(cd latex && latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex)
if grep -E 'undefined references|Citation .* undefined|Overfull' latex/main.log; then
    exit 1
fi
