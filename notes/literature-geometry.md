# Bounded reconstruction, sparse Bézout identities and lattice polygons

The closest match I found to the arithmetic of the [main theorem](theorem.md)
is in the literature on *smallest support of integer solutions*. Both the
prime product starting at the second prime and the construction omitting
one prime at a time have precedents. The question for this project is how
a modular intersection problem reduces to that arithmetic, and when its
extremizers lift back to the modular problem.

## A dictionary for the arithmetic threshold

For a nonempty integer row $A$ of positive entries let $f(A)$ denote
the largest, over right hand sides $b$ in the integer span, of the minimum
number of nonzero coordinates in an integer solution of $Ax=b$.
The right hand side $b=\gcd(A)$ realizes the maximum, since multiplying
one solution by an integer never increases its support. Write $F_N(h)$
for the maximum of $f(A)$ over rows with $A_i\le h$ and $(A_i,N)=1$.

**Exact overlap with prior work.** Y. Dubey and S. Liu,
[On the smallest support size of integer solutions to linear equations](https://doi.org/10.1007/s10107-025-02202-7),
[preprint, Theorem 1, equation (3)](https://arxiv.org/pdf/2307.08826#page=2),
give a determinant bound whose one-row specialization is
$$
\frac{\max A_i}{\gcd(A)}\ge p_2\cdots p_{f(A)}.
$$
I. Aliev, J. De Loera, F. Eisenbrand, T. Oertel and R. Weismantel,
[The Support of Integer Optimal Solutions, proof of Theorem 2](https://arxiv.org/pdf/1712.08923#page=5),
use $P_k/p_i$ with $P_k$ the $k$th primorial. The gcd is one and deleting
entry $i$ leaves gcd $p_i$. The original
[Cook, Fonlupt and Schrijver example, p. 65](https://ir.cwi.nl/pub/10058/10058D.pdf#page=3)
uses arbitrary distinct primes and signs chosen from a Bézout identity.
Every term is necessary even for integer coefficients. The later paper
[Sparse approximation in lattices and semigroups, §1.1](https://link.springer.com/article/10.1007/s10107-026-02340-6)
cites Dubey and Liu while studying error at fixed support. Their signed optimization application differs from
the unit-translate problem. These two sources already give the exact
unrestricted one-row support threshold.

**Restriction to eligible primes.** Let $\ell_i$ enumerate primes coprime
to $N$. Choose a minimum subrow with the original gcd, divide it by this
gcd, and call the resulting entries $a_1,\ldots,a_k$. If $k\ge2$, for
each $i$ a prime $q_i$ divides all entries except $a_i$ and misses $a_i$.
These primes are distinct and coprime to $N$. The entry corresponding to
the smallest $q_i$ is divisible by all the others. Thus $h\ge\ell_2\cdots
\ell_k$. Conversely $a_i=(\prod_{r=1}^k\ell_r)/\ell_i$ realizes $k$.
This proves $F_N(h)=\max\{k\ge1:\ell_2\cdots\ell_k\le h\}$, with
empty product one. This short restriction argument is supplied here.

**Reduction from the Helly problem.** Once compatible deletion fits yield
a primitive vector $W$, take absolute values, choose a maximum $W_*=M>h$
and put $d_i=\gcd_{k\ne i}W_k$. The row
$$
A=(W_i/d_*)_{i\ne *}
$$
has gcd one, entries at most $h$, and each entry is coprime to $N$.
For $i\ne *$, $d_i\ge M/h>1$ and $(d_i,d_*)=1$ by primitivity.
Omission of $A_i$ therefore leaves a common factor $d_i$. This gives
$f(A)=m-1$ for an obstruction of size $m$. In the range $F_N(h)\ge3$,
$N>h^2$, rigidity applies to every putative counterexample to the upper
bound, since it would have at least five indices. The matching modular
construction adjoins an outlying multiple $M$ to the prime-omission row
and excludes a simultaneous fit. Consequently the formal theorem admits
the interpretation
$$
H(N,h)=1+F_N(h).
$$
The equality here compares extremal values. It does not imply every row
can be lifted. The [support reduction](../HellyNumbers/Support.lean) is now verified,
alongside the direct prime-product formula.

## Independent motivation from vector rational reconstruction

Normalize a nonempty instance by an index $u_0$. After replacing the
multiplier by its negative if needed, put $d$ equal to the positive short
representative of $au_0$. A fit is equivalent to
$$
1\le d\le h,\quad (d,N)=1,\qquad
x_i\equiv d(u_i/u_0)\pmod N,\quad |x_i|\le h.
$$
Conversely $a=d/u_0$ works. A common gcd of the numerators and denominator
can be cancelled because it is invertible modulo $N$. The problem thus
asks for a bounded common denominator. The Helly theorem bounds how
many constraints suffice to certify failure. In the normalized system
a certificate uses at most $H$ ratios, or at most $H-1$ if the selected
obstruction contains the original anchor. A family omitting that anchor
need not be minimal when the denominator restriction remains imposed.

C. Bright and A. Storjohann,
[Vector Rational Number Reconstruction, introduction](https://cs.uwaterloo.ca/~cbright/reports/issac47c-bright.pdf),
give the common-denominator setting and recall the ordinary scalar
uniqueness condition $N>2h^2$ in our notation. They study recovery at
smaller moduli as well. The present three-coordinate lemma uses distinct
absolute values up to sign to obtain deterministic proportionality for
$N>h^2$. It makes no recovery complexity claim.

J. Cilleruelo and M. Z. Garaev,
[Congruences involving product of intervals and sets with small multiplicative doubling modulo a prime and applications, Lemmas 2 and 3](https://arxiv.org/pdf/1404.5070#page=6),
count primitive positive pairs $x\equiv cy\pmod p$ in a rectangle by
$O(1+XY/p)$ and prove uniqueness for $XY<p$. The lattice and scalar
cross-product method are directly relevant. The signed setting permits
opposite signs of the cross products. Here the overlap indices can give
nonprimitive pairs and the modulus can be composite.

## What the geometry contributes

The lattice $y\equiv cx\pmod N$ has determinant $N$. The
[linear estimate](lattice.md) uses Pick's formula on the convex hull of
the signed pairs in lattice coordinates. The [cubic estimate](cubic.md)
uses a stronger hypothesis, minimal infeasibility, to control points
that are not vertices. The following comparisons use $2v$ vertices,
vertex lattice covolume $\delta$ and a containing square of area $4h^2$.

* I. Bárány and N. Tokushige,
  [The Minimum Area of Convex Lattice n-Gons, introduction and Theorem 1](https://citeseerx.ist.psu.edu/document?doi=092edc7e893305a0aa245f263463fb17351dcfb5&repid=rep1&type=pdf),
  review the cubic order and prove convergence of the normalized minimum
  area. The finite Rabinowitz bound they quote, $A(n)>n^3/(8\pi^2)$,
  gives $v^3\delta<4\pi^2 h^2$ after changing lattice basis.
* S. Wagner,
  [An Elementary Proof of an Inequality for Convex Lattice Polygons](https://www.math.tugraz.at/~wagner/polygons.pdf),
  gives a lower estimate with leading coefficient $1/72$, corresponding
  to $v^3\delta\le(36+o(1))h^2$. The error matters for small $v$.
* D. M. Acketa and J. D. Žunić,
  [On the Maximal Number of Edges of Digital Convex Polygons Included into a Square Grid](https://cccg.ca/proceedings/1991/paper52.pdf),
  study the ordinary square grid. I. Bárány and M. Prodromou,
  [On maximal convex lattice polygons inscribed in a plane convex set, Theorem 1.1](https://www.renyi.hu/~barany/cikkek/104.pdf),
  relate the leading asymptotic for a fixed body to its maximal affine
  perimeter. Passing to a basis of our varying lattice changes the
  shape of the square. A fixed-body limit alone does not yield a uniform
  finite constant.

The exponent three has classical antecedents. The direct square estimate
$32$ uses the box widths and the angular ordering of edges. I have not
established priority or optimality for this constant.

## A refinement from nonredundant generators

I. Aliev, G. Averkov, J. A. De Loera and T. Oertel,
[Sparse representation of vectors in lattices and semigroups](https://doi.org/10.1007/s10107-021-01657-8),
[Theorem 7 and Lemmas 1–2](https://orca.cardiff.ac.uk/id/eprint/140840/7/Aliev2021_Article_SparseRepresentationOfVectorsI.pdf),
bound a nonredundant subset of a finite abelian group by the number
of primary cyclic summands. This applies twice. In the primitive vector
argument, the $W_i$ for $i\ne *$ generate $\mathbb Z/M\mathbb Z$
irredundantly. In the cubic proof, let $L$ be the span over the integers
of all overlap points and $L_V$ the span of the vertices. The nonvertex
lemma says the $t$ remaining pairs give a nonredundant generating set in
$L/L_V$ after selecting one sign per pair. This quotient has at most two
cyclic factors. Hence, with $D=[L:L_V]$,
$$
t\le\sum_p\min(2,\nu_p(D)),\qquad
\delta=D\,\operatorname{covol}(L)
\ge N\prod_{i=1}^t p_{\lceil i/2\rceil}.
$$
Indeed the least possible product uses each smallest prime twice before
moving to the next. This strengthens $2^t N$ when $t\ge3$. It leaves
the all-vertex case untouched, so it does not by itself improve the
uniform constant. This consequence is a proposed paper refinement.

## Checks on the cubic proof

* For a nonvertex, deleting its pair retains every extreme pair. Two
  independent retained points determine the linear functional over the
  rationals. All other retained points satisfy it because the three-column
  determinants vanish. When only two points remain no determinant is
  needed. The third fit already covers the two indices outside the overlap.
* The first congruence multiplier is a unit. An integral combination for
  the omitted point therefore transfers to the original indices modulo
  $N$. The linear functional on that combination gives an integral
  representative bounded by convexity. This is exactly the contradiction
  required to invoke nonredundancy.
* For the edge argument the normalized directions lie on the unit
  $\ell^1$ diamond. Half of its $\ell^\infty$ perimeter is two, including
  when the first direction lies in the interior of a side. The sum of
  chord lengths is at most this arc length. Hölder uses
  $a_{v+1}=a_1$. The cases $v=2,3$ require their separate determinants.
* The application uses $j^3\le32\cdot2^{j-3}$, with equality at four.
  The resulting strict size inequalities suffice for all determinant
  comparisons. For the lower construction $M\le\ell_1 h$ follows
  separately when the initial product already exceeds $h$ and when a
  preceding power exists. In particular $M+h<N$ so the extra index
  remains distinct up to sign.

These manual checks are supplemented by the [Lean proof](../HellyNumbers/Cubic.lean).
Priority remains undetermined. Further searches should
track citations under integer linear rank, minimal Bézout support, bounded
simultaneous reconstruction, maximal convex lattice polygons, and
nonredundant generators of finite abelian groups.
