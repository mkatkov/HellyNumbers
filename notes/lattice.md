# An extension beyond the square-root range

**Proof obligation.** The proof of the [exact formula](theorem.md) needs
proportionality of two simultaneous fits only on the overlaps of large
families. Use their cardinality to weaken the condition $N>h^2$. The
following argument is on paper only.

## Proposition

Write $\ell_1<\ell_2<\cdots$ for the primes coprime to $N>1$. Suppose
$\ell_2\ell_3\le h$. Let
$$
  j=\max\{s\ge3:\ell_2\cdots\ell_s\le h\}.
$$
Then the Helly number of unit translates of the signed unit interval
of radius $h$ modulo $N$ is $j+1$ whenever
$$
                         jN>4h^2 .
$$
In particular, when every integer through $h$ is a unit, one can combine
this with the Lean theorem to use $N>\min(1,4/j)h^2$. There is a strict
improvement for $j\ge5$. For instance at $h=1155$ this includes prime
moduli in $(1067220,1334025]$.

## A lattice bound for signed representatives

[J. Cilleruelo and M. Z. Garaev, Lemmas 2–3](https://arxiv.org/pdf/1404.5070#page=6)
use a lattice of congruent pairs and a uniqueness argument for small
positive fractions modulo a prime. For our signed interval one can keep
track of the exact constant using [Pick's theorem](https://mathworld.wolfram.com/PicksTheorem.html).

Suppose two multipliers fit $s$ distinct unsigned indices. The pairs
$(x_i,y_i)$ of signed representatives lie in
$$
 \Lambda=\{(x,y)\in\mathbb Z^2:y\equiv cx\pmod N\}
$$
where $c$ is the ratio of the multipliers. A basis is $(1,c),(0,N)$,
so the covolume is $N$. If the two vectors of representatives are
not proportional, the convex hull of the pairs and their negatives
has dimension two. The $2s$ points are distinct because their first
coordinates are distinct up to sign. Zero is an interior point by
central symmetry. With $I$ interior and $B$ boundary lattice points,
$I+B\ge2s+1$ and $I\ge1$. Applying Pick after the linear change to
lattice coordinates gives
$$
 4h^2\ \ge\ \mathrm{area}\ \ = N(I+B/2-1)\ \ge\ Ns .
$$
Hence the fits are rationally proportional when $sN>4h^2$. No primitive
point assumption is needed.

## Upper bound and sharpness

A minimal non-fitting family of size $m\ge j+2$ would give overlaps of
size $m-2\ge j$. Two indices differing by sign or giving identical
translates would violate minimality. The lattice bound therefore applies
to every overlap. Gluing and the private prime divisors in the original
proof give $h\ge\ell_2\cdots\ell_{m-1}$, a contradiction.

To check sharpness, write $r=\ell_1$, $P=\prod_{i=1}^j\ell_i$ and let
$M=P r^b$ be the first such multiple exceeding $h$. We still have
$h<M\le rh$. The indices are $M$ and $P/\ell_i$ as before. They are
distinct up to sign since $h\ge(r+1)^{j-1}\ge j(r+1)$ and hence
$M+h\le h^2/j<N$. For the middle inequality use
$3^{j-2}\ge j$ for $j\ge3$. Every proper subfamily has a fit by the
same divisions as before.

A common fit on all indices would agree on the $j$ small indices with
an integer multiple $t$ of their given representatives, by the lattice
bound and their gcd of one. Thus its coefficient is $t$ modulo $N$,
where $1\le |t|\le rh/P$. Since $P/r^2>\ell_3\cdots\ell_j\ge j$,
$$
 h < |t|M \le r^2h^2/P < h^2/j < N-h .
$$
This rules out fitting $M$. The proof gives a sufficient range and
does not establish the location of a sharp transition.
