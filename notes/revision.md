# Response to the mathematical review

The initial review covered a working tree based on b2a58c5. Commit
d27870c records the search library and regression checks. The initial revision used proof snapshot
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
| Compatible classification at $NP_{k-2}\ge 2h^2$ | classification_wide |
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

The [check script](../scripts/check.sh) audits the selected declarations, compares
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


## Second review of af3e29a

The [new theorem](../latex/low.tex) completes every radius under
$N>h^2+(h-1)^2$. The [formal proof](../HellyNumbers/Low.lean) passes
from signed residues to the quotient of the unit group by sign. Below
the second eligible prime the interval consists of consecutive powers.
The [cyclic argument](../HellyNumbers/Arc.lean) uses an anchor and
two extreme displacements. At the exact boundary $r=3d$ all three
points can still be needed. Below the first eligible prime, absence of
obstructions is a separate theorem because the formal Helly number
requires an attaining witness.

The second review also observed that $W_i<M$ in the divisibility
argument. The paper and Lean now include equality in $NP_{k-2}\ge2h^2$.
The certificate algorithm tests one candidate from each opposite pair,
so for $N>2$ it starts with at most $1+|B|/2$ coordinates. Sharpness
of the certificate size does not settle the optimal modulus scale.

The literature section credits Deschamps and Grekos through the explicit
attribution in Deschamps and Farhi, and compares the square-grid problem
of Acketa and Žunić with the varying-lattice estimate. The draft
identifies internal review and AI assistance. Journal peer review and
a public archival deposit remain separate steps.

The audit now covers 65 declarations. The [direct enumeration](../scripts/check_small.py)
tests all 935 admissible low-radius cases through modulus 250 and a
further case at $(N,h)=(315,8)$. The tests compare the formula to
intersections of modular multiplier sets without assuming an upper
bound on the obstruction size.

The proof snapshot for this revision is
**0acb3ff93503a155d762271df952d2992257bbe7**. A fresh extraction of
the source ZIP passed the complete check script with only the pinned
Lean packages reused. All 65 axiom reports, five Rust tests, five Python
tests, the exact oracle comparison and the LaTeX build passed. The
final manuscript adds the commit identifier and refines the abstract
and bibliography layout. No public repository URL is configured.
