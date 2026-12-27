# Proof handoff

**Next proof obligation.** Formalize the equivalence between compatible
minimal obstructions and primitive vectors in [the classification](extremal.md).
The existing [formal theorem](../HellyNumbers/Formula.lean) supplies the
upper-bound argument and [its exposition](theorem.md) gives notation.
Start with deletion fits, gluing and uniqueness, then the threshold count.
This isolates the one exceptional size, four, where two-coordinate overlaps
can have determinant of magnitude N.

The [cubic extension](cubic.md) can proceed independently. First check the
nonvertex index lemma and the polygon constant. The older [linear
bound](lattice.md) applies to arbitrary pairs of fits. The new argument
needs minimality. Both new notes contain paper proofs. Before submission, extend the initial reviews of
lattice polygons and on minimal infeasible translate
families, and distinguish the formalized range in the manuscript.

Run the residue check from this repository with

    cargo run --release --locked --manifest-path experiments/Cargo.toml --example four

See the [parallel research program](program.md) for dependencies and verification steps.
