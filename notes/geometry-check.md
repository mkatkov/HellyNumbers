# Verification of the cubic range

The entry point is [cubic_formula](../HellyNumbers/Cubic.lean). It assumes
$1<N$, $3\le j$, $\mathrm{cost}(N,j)\le h<\mathrm{cost}(N,j+1)$ and
$32h^2<j^3N$. It includes both the upper bound and an attaining family.
It does not assume $h^2<N$ or primality of $N$.

## Points where the formal proof differs from the paper

1. **Nonvertices.** [Overlap](../HellyNumbers/Overlap.lean) defines enclosure
   by testing all integer linear functionals. Two independent points fix a
   functional up to a determinant denominator. Three-row minors vanish by
   divisibility by $N^2$ and the strict inequality $6h^3<N^2$. This proof
   also covers two retained points, where the functional is already fixed.
   If an enclosed point lay in their enlarged integer span, the third fit
   would extend. Adjoining each such point therefore raises the lattice
   index by at least two. The index argument uses only the integer span,
   so no assumption that the points are primitive is needed.
2. **Choosing vertices.** [Exposed](../HellyNumbers/Exposed.lean) minimizes
   the cardinality of an enclosing subset. Omitting any one of its points
   supplies a strict separating functional. Every two retained directions
   are independent. Choose signs to expose the upper side, sort by first
   coordinate, and add the opposite endpoint. Strict separation gives
   strictly decreasing successive slopes. Distinct absolute first
   coordinates follow from minimality of the original obstruction.
3. **The constant 32.** [Chain](../HellyNumbers/Chain.lean) sums the first
   coordinate increments and the total variation of the second coordinate.
   Their sum is at most $4h$. On the right half of the unit diamond the
   second coordinate drops monotonically. Its telescoping differences,
   including the bound for the closing edge, give a chord sum at most two.
   [Polygon](../HellyNumbers/Polygon.lean) uses a supporting-line inequality
   for reciprocal squares in place of the paper's Hölder step. The resulting
   factor is $2(4h)^2=32h^2$.
4. **Small vertex counts.** [SmallVertex](../HellyNumbers/SmallVertex.lean)
   bounds the covolume by $2h^2$ for two opposite pairs and $h^2$ for
   three. [CubicBounds](../HellyNumbers/CubicBounds.lean) combines these
   with the index growth. The inequality $s^3\le32\cdot 2^{s-3}$ is tight
   at $s=4$. The proof uses strict inequalities at the modulus cutoff.
5. **Assembly.** The [support reduction](../HellyNumbers/Support.lean)
   applies to compatible families even outside the original modulus range.
   [Lower](../HellyNumbers/Lower.lean) proves the construction under
   $2h<N$ and $h^2<2^{j-3}N$, both consequences of the cubic hypotheses.

The separate Pick estimate, the refined rank-two index product in the
[literature review](literature-geometry.md), and optimality of the constant
are outside this formal proof. Run `scripts/check.sh` to build and audit it.
