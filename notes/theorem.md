# The Helly number of multiplicative translates of a signed interval

A modular data set $U$ is known up to a common change of scale by a unit.
Can its elements all be represented in $[-h,h]$ after such a change?
If this fails, how few entries suffice to certify failure?
Here $|x|_N$ denotes the distance to the nearest multiple of $N$.

The exact formula is proved in [Lean](../HellyNumbers/Formula.lean), with
the [primorial specialization](../HellyNumbers/Primorial.lean) and
[translation to intersections of sets](../HellyNumbers/Translates.lean).
The [square-modulus results](../HellyNumbers/Examples.lean) give all
odd primes through 23. See also the [formalized cubic extension](cubic.md) and the [area argument](lattice.md).

## Theorem

Let $h\ge15$, $N>h^2$, and assume each of $1,\ldots,h$ is a unit modulo
$N$. In $G=(\mathbb Z/N\mathbb Z)^\times$ put
$B=\{\pm1,\ldots,\pm h\}$ and $F_u=u^{-1}B$ for $u\in G$.
Write $P_j$ for the product of the first $j$ primes. The smallest $H$
such that every family of $F_u$ with empty intersection contains a
subfamily of size at most $H$ with empty intersection is
$$
                H=1+\max\{j:P_j\le 2h\}.
$$
In particular $H=4$ for $15\le h<105$, and $H=5$ for $105\le h<1155$.
For prime squares take $h=p-1$, $N=p^2$. The same proof works for larger powers
and for composite moduli satisfying both hypotheses.

**More generally**, let $N>h^2$ and use only the elements of the
signed interval that are units. Let $\ell_1<\ell_2<\ldots$ be the primes
not dividing $N$. If $\ell_2\ell_3\le h$, the exact formula becomes
$$
 H=1+\max\{j\ge3:\ell_2\ell_3\cdots\ell_j\le h\}.
$$
If $\ell_2\ell_3>h$ the upper bound four still holds. The proof below
includes this version. The first theorem follows by taking all primes
up to $h$ to be available.

Call a family *fitting* if there is a unit $a$ with all $au_i\in B$.
Identify indices differing by sign since they give the same set.
When a fit exists, take the unique signed representatives $x_i$ of
$au_i$ in $[-h,h]$. They are nonzero and have distinct absolute values.

### Rigidity on three or more indices

Given two fits with representatives $x_i,y_i$, each determinant
$D_{ij}=x_i y_j-y_i x_j$ is divisible by $N$. Its absolute value is
less than $2N$. A nonzero determinant therefore has absolute value $N$,
and $x_i y_i$ and $x_j y_j$ have opposite signs since each cross product
has absolute value less than $N$. If $D_{ij}\ne0$, take a third index $k$.
At least one of $D_{ik},D_{jk}$ vanishes by the sign condition. But
$$
 D_{ij}x_k=D_{ik}x_j-D_{jk}x_i
$$
then forces $|x_k|$ to be zero or to equal $|x_i|$ or $|x_j|$.
This is impossible. Thus the vectors are rationally proportional.

### Upper bound

Take an inclusion-minimal non-fitting family of size $m$. As $H\ge4$
it suffices to treat $m\ge5$. Choose a fit after each single deletion.
Two of these integer vectors agree up to a nonzero rational scalar on
their common $m-2\ge3$ indices by rigidity. Fix the scale of the first
vector and scale all others to agree with it. Any two rescaled vectors
agree on their entire overlap because they agree on a nonzero coordinate
common to all three vectors. They define one rational vector. Clear
denominators and divide by the common gcd to get a primitive signed
integer vector $W$ with all coordinates nonzero.

Let $d_i=\gcd_{j\ne i}|W_j|$. The vector $(W_j/d_i)_{j\ne i}$ is
primitive and proportional to the integral fit after deleting $i$.
That fit is an integer multiple of it by Bézout, so $|W_j|/d_i\le h$
for $j\ne i$. The multiple divides a unit coordinate and is therefore
invertible modulo $N$. Consequently $W_j u_k\equiv W_k u_j\bmod N$
for each pair, by using a deletion outside the pair. Any prime dividing
$N$ and one $W_j$ would divide them all, contradicting primitivity.
Thus all $W_j$ are units. If every
$|W_j|\le h$, then $W_j/u_j$ gives a single unit fitting all indices.

Choose $k$ with $M=|W_k|$ maximal. Thus $M>h$. The $m-1$ numbers
$d_i$ for $i\ne k$ are at least two, divide $M$, and are pairwise
coprime because $W$ is primitive. Choose a prime $q_i\mid d_i$ for
each such index and let $s$ index the smallest of these primes. Then
$$
   h\ \ge\ M/d_s\ \ge\ \prod_{i\ne k,s}q_i\ \ge\ \ell_2\cdots\ell_{m-1}.
$$
The last inequality discards the smallest of $m-1$ distinct primes
coprime to $N$. This proves the claimed upper bounds.

### Sharpness

Suppose $\ell_2\ell_3\le h$. Take $j$ maximal in the displayed
formula. Put $P=\ell_1\cdots\ell_j$ and let $M=P\ell_1^b$ for the
least $b\ge0$ with $M>h$. Then $M\le\ell_1 h$, even if $b=0$.
Both $P$ and $M$ are units. Use the $j+1$ indices
$$
                 M,\quad P/\ell_1,\ldots,P/\ell_j .
$$
They are distinct up to sign since $\ell_1^2<h$ and $M+h<N$.
Deleting $M$ gives a fit with coefficient one. Deleting $P/\ell_i$
gives a fit by division by $\ell_i$, since all remaining entries are
divisible by $\ell_i$ and at most $\ell_1 h$.

If the entire family fit, rigidity on the last $j\ge3$ entries would
force their signed representatives to be $t(P/\ell_i)$ for a nonzero
integer $t$, since their gcd is one. The fitting coefficient is
congruent to $t$ modulo $N$, and $|t|\le \ell_1h/P$. But
$$
             h<|t|M\le \ell_1^2h^2/P < h^2/\ell_3 < N-h ,
$$
so $M$ cannot fit. This proves sharpness.

At $N=p^2$, $h=p-1$ for $p=17,19$, the example is
$\{30,15,10,6\}$. The four deletion multipliers in that order are
$1,2^{-1},3^{-1},5^{-1}$ modulo $N$.

## Dual covering formulation

Write $C=G\setminus B$. A family indexed by $U$ fails to fit exactly
when the sets $u^{-1}C$ cover $G$. Thus the same formula gives the
largest size of an inclusion-minimal cover of the unit group by translates
of this particular dense set. Each deletion witness is a point covered by
exactly one member. The distinction between minimum size and inclusion
minimality matters here.
