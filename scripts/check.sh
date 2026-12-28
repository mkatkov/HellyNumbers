#!/usr/bin/env bash
# Run from any directory after fetching the pinned Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -f "$tmp/audit" "$tmp/oracle"; rmdir "$tmp"' EXIT
# Keep the two expensive families of kernel reductions in separate stages.
lake build HellyNumbers.Search.Fifteen
lake build HellyNumbers.Search.Census29
lake build HellyNumbers.Search.Census31
lake build
lake env lean Audit.lean | tee "$tmp/audit"
expected=$(grep -c '^#print axioms ' Audit.lean)
actual=$(grep -Ec "^'HellyNumbers\.[^']+' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\])$" "$tmp/audit")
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
python3 scripts/check_tables.py
python3 scripts/check_small.py

(cd latex && latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex)
if grep -E 'undefined references|Citation .* undefined|Overfull' latex/main.log; then
    exit 1
fi
for label in cor:support prop:wide cor:cubicclasses thm:fifteen thm:low; do
    if ! grep -Fq "\newlabel{$label}" latex/main.aux; then
        echo "Missing label $label in compiled manuscript." >&2
        exit 1
    fi
done
