# Research handoff

Start with the [assessment and execution record](program.md). The original
four workstreams are integrated. Run `scripts/check.sh` after fetching
the Mathlib cache. It checks the library, 65 axiom reports, the Rust
tests, the saved witness file, [table transcription](../scripts/check_tables.py) and the LaTeX build.

See the [internal proof review](review.md) for scope and unresolved checks.

## Open directions

* **Cubic range.** Determine whether the exponent or the constant is
  optimal for actual obstructions. The [geometry guide](geometry-check.md)
  identifies the separate estimates and strict inequalities.
* **Four-element families.** All six permitted graphs occur at 29.
  Parametrize the incompatible classes of each graph and determine
  the moduli where they occur. Use the [orbit data](computation.md).
* **Thresholds.** Count classes between successive thresholds and
  determine whether incompatible maximizers occur for $j\ge4$,
  $N\le h^2$ and $(j-1)^3N\le32h^2<j^3N$.
* **Publication.** Independently review the prior-art comparisons,
  graph parity proof, asymptotic and supplementary geometry. Obtain
  subject-expert feedback before making a priority claim.
