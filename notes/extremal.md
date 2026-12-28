# Classification of minimal obstructions

**Proof obligation.** Determine which families attain the Helly bound
up to permutation, individual sign changes and a common unit multiplier.
In particular, determine whether the private-prime construction exhausts
the extremizers. The [classification](../HellyNumbers/Classification.lean) and
[threshold count](../HellyNumbers/Count.lean) are verified in Lean.
The parity argument below is on paper. See the [independent enumeration](computation.md)
for the six graph types.

Use $h\ge3$, $N>h^2$, and the signed interval restricted to units as in
[the theorem](theorem.md). A minimal obstruction has no common fitting
unit multiplier, and each single deletion has one. Write $m$ for its size.

## Primitive integer representatives

For $m\ge5$ the classes of minimal obstructions are in bijection with
unordered sets of $m$ distinct positive integers $W_i$ coprime to $N$,
of collective gcd one, such that
$$
 M=\max_i W_i>h,\qquad
 \max_{k\ne i} W_k\le h d_i\quad\text{for all }i,\qquad
 d_i=\gcd_{k\ne i} W_k .
$$
The map reduces the coordinates modulo $N$. For $m=4$ this classifies
exactly the families with all six overlap determinants zero, defined below.

Indeed the [gluing argument](theorem.md) constructs the primitive vector
from deletion fits whenever all pairs of fits are proportional on their
overlaps. This holds for $m\ge5$ by three-coordinate rigidity. Adjust
individual signs to obtain positive coordinates. Conversely division
by $d_i$ fits each deletion and shows that the entries are distinct
modulo sign, by retaining any pair. A full fit would be proportional on
each deletion to $(W_k/d_i)_{k\ne i}$ by rigidity on at least three
entries. The resulting ratios to $W_k$ coincide since the deletions
overlap. Primitivity makes the common ratio a nonzero integer by Bézout,
contradicting $M>h$. The same comparison of deletion fits for two
equivalent families, after matching signs and permuting indices, gives
rationally proportional vectors. Primitivity and positivity give uniqueness.

This is a finite parametrization. If $W_*=M$, every $d_i$ for $i\ne *$
is at least two and they are pairwise coprime divisors of $M$. For
distinct $i,l\ne *$, $d_i\le M/d_l\le h$, hence $M\le h^2$.

## Exact count at the thresholds

Let $\ell_1<\ell_2<\cdots$ be primes coprime to $N$ and take
$h=\ell_2\cdots\ell_j$, $j\ge4$. The extremal size is $j+1$.
All classes have the following form, with no repetitions.
$$
 r=\ell_1^a<\ell_2,\quad a\ge1,\qquad
 W_*=rh,\qquad W_1=h,\qquad
 W_i=\frac{rh}{\ell_i}t_i\quad(2\le i\le j),
 \quad 1\le t_i\le\lfloor\ell_i/r\rfloor,\quad (t_i,N)=1 .
$$

Order the $j$ nonmaximal indices by increasing $d_i$. Then $d_i\ge\ell_i$
since the first $i$ divisors have $i$ distinct eligible prime factors
at most $d_i$. But
$$
 h\ge M/d_1\ge d_2\cdots d_j\ge\ell_2\cdots\ell_j=h.
$$
Hence $d_i=\ell_i$ for $i\ge2$, $d_1=r$ is as above and $M=rh$.
Also $h d_*$ divides $W_1<M$ by pairwise coprimality. As $d_*<r$
and it is coprime to both $r$ and $N$, we have $d_*=1$. This bounds
all other entries by $h$ and forces $W_1=h$. Divisibility by $M/d_i$
gives the stated parameters.

Conversely $W_1$ omits $\ell_1$ and $W_i$ omits $\ell_i$ for $i\ge2$
since $t_i<\ell_i$. This distinguishes the entries and gives gcd one.
After removing $W_*$ all remaining entries are at most $h$. Removing
$W_1$ permits division by $r$, and removing $W_i$ permits division by
$\ell_i$ for $i\ge2$. The parametrization now proves the claim.

Thus the count is
$$
 \sum_{r=\ell_1^a<\ell_2,\ a\ge1}
 \prod_{i=2}^j \#\{1\le t\le\lfloor\ell_i/r\rfloor:(t,N)=1\}.
$$
If every integer through $h$ is a unit, $r=2$ and the count is
$\prod_{i=2}^j(\ell_i-1)/2^{j-1}$.
At $h=105$ this gives six classes, with entries $210,105,70$,
one of $42,84$ and one of $30,60,90$.
For $j=3$ the formula counts just the classes with compatible overlaps.

## Four-element exception

Choose one fit per deletion. On the common pair of indices of any two
deletions, form the determinant of the two restricted fits. It is
$0$ or $\pm N$ by the size bound. Whether it vanishes is independent
of choices by rigidity on each retained triple. All six vanish exactly
when the above gluing works. For $N>2h^2$ this is automatic.

**Parity.** Denote by $\sigma_{ik}$ the sign on coordinate $k$ after
deleting $i$. For deletions $i,j$ with overlap $k,l$, the product
$\sigma_{ik}\sigma_{jk}\sigma_{il}\sigma_{jl}$ is negative exactly for
a nonzero determinant. Indeed two cross products of the same sign differ
by less than $N$, while opposite signs preclude equality. Multiplying
over all six pairs uses each sign twice. Thus the number of nonzero
determinants is even.

**Finite check.** For $N=p^2$, $h=p-1$, enumerate signed four-element
unit families containing 1. Test each triple containing 1 by intersecting
masks of positive multipliers below $p$. Test the remaining triple using
all unsigned unit multipliers. Reject a simultaneous fit and quotient by
common unit scaling by trying each member as anchor.
The [Rust check](../experiments/examples/four.rs) gives these counts.
Only the anchored column counts families before scaling. All other counts
are orbits, grouped by the number of nonzero determinants.

| $p$ | Anchored | Orbits | 0 | 2 | 4 | 6 |
|---:|---:|---:|---:|---:|---:|---:|
| 11 | 12 | 3 | 0 | 2 | 1 | 0 |
| 13 | 6 | 2 | 0 | 1 | 1 | 0 |
| 17 | 41 | 12 | 2 | 7 | 2 | 1 |
| 19 | 52 | 13 | 3 | 0 | 10 | 0 |
| 23 | 104 | 26 | 10 | 9 | 7 | 0 |
| 29 | 372 | 94 | 20 | 40 | 33 | 1 |
| 31 | 388 | 97 | 20 | 31 | 46 | 0 |

These are computational checks on unit residues. In particular,
searching only the primitive vectors would miss most four-element
classes at 17 and 19. A parametrization of the incompatible cases
remains open.

## Beyond the square range

The [divisibility argument](../latex/divisibility.tex) proves the
compatible classification for size $k+1$ when $k\ge3$, $N>2h$ and
$NP_{k-2}\ge 2h^2$. At size $j+1$ the cubic hypothesis suffices because
$16P_{j-2}\ge j^3$. Two fits on the same deletion are proportional.
Two different deletions overlap in only $j-1$ indices, so the analogous
argument needs the stronger $(j-1)^3N>32h^2$ and $j\ge4$. See the
[formal statements](../HellyNumbers/Wide.lean).
