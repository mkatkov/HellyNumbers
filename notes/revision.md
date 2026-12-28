# Response to the mathematical review

The initial review covered a working tree based on b2a58c5. Commit
d27870c records the search library and regression checks. The complete
proof snapshot cited in the paper is
**f4ab4b624f0dcd453065bf6db93d4d0909dd5ad4**.
The subsequent editorial revision adds that reference, bibliography
details and two illustrative examples.

## Classification and overlap

The report identified a genuine restriction in the wording of the
overlap lemma. Its proof applies to any subset of an obstruction.
The fit deleting a nonvertex already covers every index outside the
subset. This gives a unique direction for fits on a fixed deletion
of an extremizer. Two different deletions have a smaller intersection.

The referee's [divisibility argument](../latex/divisibility.tex)
now gives a separate criterion for compatible classes of size $k+1$.
For the Lean proof, retain one whole deletion gcd and one prime from
each of the remaining $k-2$ gcds. This divisor suffices to make the
minor vanish. The argument works for candidate primitive sets before
establishing minimality, which is essential for the converse.

| Claim | [Lean declaration](../HellyNumbers/Wide.lean) |
|---|---|
| Common divisor with a primorial bound | PrimitiveLift.privateProduct |
| Vanishing of the two-coordinate determinant | privateMinor |
| Proportionality and realization | PrimitiveLift.proportional_wide, PrimitiveLift.critical_wide |
| Compatible classification at $NP_{k-2}>2h^2$ | classification_wide |
| Passage to $j^3N>32h^2$ | cube_product, classification_cubic |
| Representatives at $h=L_j$ | threshold_classification_cubic, threshold_count |
| One deletion, two fits | Critical.deletion_cubic |
| All extremizers for $j\ge4$ and $(j-1)^3N>32h^2$ | classification_all_cubic |

The [revised corollary](../latex/cubic-classes.tex) distinguishes the
two regimes. In the remaining gap
$N\le h^2$ and $(j-1)^3N\le32h^2<j^3N$ for $j\ge4$, whether incompatible
maximizers occur remains open here. No optimality claim is made for 32.

## Attribution and presentation

The [related work](../latex/literature.tex) credits the one-row support
bound and complementary products separately from the modular reduction.
It distinguishes the classical vertex-area bound of Andrews and the
asymptotic work of Bárány and Tokushige from the use of minimality to
control nonvertices. The manuscript also records the analogy with
deletion divisors in additive bases. The support proof, strict hypotheses,
zero convention, threshold count at three and graph encoding are explicit.

## Verification

The [check script](../scripts/check.sh) audits 53 declarations, compares
the Rust oracle with its saved witnesses and runs the transcription checks.
The [table tests](../scripts/check_tables.py) now parse the printed radius
formula, including its exceptions and fallback, and match graph names
to their numerical codes. The compiled document must contain the labels
for the support, divisibility, cubic classification and radius results.

The formal proofs do not verify the Rust implementation.
The orbit interpretation, graph parity, refined index estimate, Pick
comparison and asymptotic remain paper arguments. The review establishes
no guarantee of priority.

The cited snapshot passed the entire script from a fresh Git archive
with no project build products. Only the pinned Lean dependency directory
was reused. All 53 audit entries passed, five Rust tests and three Python
tests passed, the witness comparison was exact and the paper compiled.
The declaration audit checks the standard Lean axioms and also accepts
declarations using no axioms.
