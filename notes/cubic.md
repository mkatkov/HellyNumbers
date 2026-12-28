# A cubic range for the exact Helly number

**Proof obligation.** Force proportionality on overlaps of deletion fits in a
minimal obstruction. The [area argument](lattice.md) used every bounded
lattice point equally. Minimality makes nonvertices expensive in lattice
index. The following proof is now [verified in Lean](../HellyNumbers/Cubic.lean).
See the [formal geometry guide](geometry-check.md) for the chain construction.

Use the notation of [the theorem](theorem.md). For $N>1$ let
$\ell_1<\ell_2<\cdots$ enumerate primes coprime to $N$. Assume
$h\ge\ell_2\ell_3$ and take $j$ maximal with $\ell_2\cdots\ell_j\le h$.
For unit translates of the signed interval restricted to units,
$$
                 j^3 N>32h^2\quad\Longrightarrow\quad H=j+1 .
$$
One may use the union with the original range $N>h^2$. The gain starts at
$j=4$ where the new condition is $N>h^2/2$.

For context see [Cilleruelo and Garaev, Lemmas 2–3](https://arxiv.org/pdf/1404.5070#page=6)
on congruence lattices and [Wagner](https://www.math.tugraz.at/~wagner/polygons.pdf)
on cubic area bounds for convex lattice polygons. The estimates used here
are proved below.

## Overlap lemma

Let $N>2h$ and $N^2>6h^3$. In a minimal non-fitting family of $m=s+2$
unit indices, $s\ge3$, choose fits deleting two different indices
respectively. If their restrictions to the common $s$ indices are
nonproportional over $\mathbb Q$, then $s^3N\le32h^2$.

Indeed, put $P_i=(x_i,y_i)$ for their signed representatives on the
overlap. They belong to the lattice $y\equiv c x\bmod N$ of covolume $N$,
where $c$ is the ratio of the fitting multipliers. The points are distinct
up to sign by minimality. Their symmetric convex hull $K=\mathrm{conv}\{\pm P_i\}$
is two-dimensional with $2v$ vertices. Write $t=s-v$, $L$ for their
integer span and $L_V$ for the span of just the vertices.

**Each nonvertex $P_k$ lies outside the integer span of the other points.**
Take a third fit deleting $k$, with representatives $z_i$. On the remaining
overlap every three-row determinant with columns $x,y,z$ is divisible by
$N^2$, by subtracting suitable multiples of the first column from both
others. Its absolute value is at most $6h^3$, so it vanishes. The remaining
points include all vertex pairs and span the plane. Hence there is a rational
linear functional $f$ with $z_i=f(P_i)$ there, also when just two points
remain. By convexity $|f|\le h$ throughout $K$. If $P_k=\sum_{i\ne k}n_i P_i$
with integer coefficients over the overlap, the first coordinate and
invertibility of its multiplier give $u_k\equiv\sum n_i u_i\bmod N$ for
the original indices. Thus $f(P_k)=\sum n_i z_i$ is an integer representing
the third multiplier times $u_k$. It extends that fit to the whole family,
a contradiction.

Adjoining the nonvertex pairs one by one therefore enlarges the lattice
by index at least two each time. Consequently
$\delta=\mathrm{covol}(L_V)\ge 2^t\mathrm{covol}(L)\ge 2^t N$.

**Vertex estimate.** Traverse half the polygon counterclockwise with edges
$e_1,\ldots,e_v$ and set $e_{v+1}=-e_1$. Write $a_i=\|e_i\|_1$,
$w_i=e_i/a_i$, $D_i=\det(w_i,w_{i+1})$. Consecutive edges have positive
determinant at least $\delta$. Half the total coordinate variation gives
$\sum_{i=1}^v a_i\le4h$ since each coordinate has width at most $2h$.
The $w_i$ traverse half the unit diamond in cyclic order, ending at
$-w_1$. Its half-perimeter in the infinity norm is two. Thus
$$
 \sum_{i=1}^v D_i\le\sum_{i=1}^v\|w_{i+1}-w_i\|_\infty\le2
$$
by writing $D_i=\det(w_i,w_{i+1}-w_i)$. Hölder gives
$$
 v^3\delta\le\left(\sum_{i=1}^v(D_i a_i a_{i+1})^{1/3}\right)^3
 \le \left(\sum D_i\right)\left(\sum a_i\right)^2\le32h^2 .
$$
For $v\ge4$, $v^3 2^{s-v}\ge s^3$ since $(1+1/v)^3\le2$ at every
step. For $v=2$ two independent vertices give $\delta\le2h^2$.
For $v=3$ two vertex pairs have the same sign of $x_i y_i$. They are
independent since distinct extreme pairs cannot lie on the same line
through the origin. Their determinant has magnitude at most $h^2$, so
$\delta\le h^2$. Both small cases give $2^{s-3}N\le h^2$.
Now $s^3\le32\cdot2^{s-3}$ for $s\ge3$ by checking 3 and 4 and using
the same ratio bound. This proves the lemma.

## Application and sharpness

We have $h\ge15\cdot4^{j-3}$ and $D=\ell_2\cdots\ell_{j-1}\ge3\cdot2^{j-3}$.
The assumed inequality gives $N>h^2/2^{j-3}$, so $N^2>15h^3$ and
$N>3h^2/D\ge3\ell_j h$. For $m\ge j+2$ the lemma forces all overlaps
to be proportional. The gluing and gcd argument in [the theorem](theorem.md)
then gives $h\ge\ell_2\cdots\ell_{m-1}$, impossible.

Put $P=\ell_1\cdots\ell_j$, $C=\ell_1^b$ with $b\ge0$ least such that
$M=CP>h$. Then $M\le\ell_1 h$ and $C\le h/(D\ell_j)$.
Take $M,P/\ell_1,\ldots,P/\ell_j$. Deleting $M$ permits multiplier one,
and deleting $P/\ell_i$ permits division by $\ell_i$. If a full fit had
signed representatives $y_0,y_1,\ldots,y_j$, then for each $i\ge1$,
$$
 y_0\equiv C\ell_i y_i\pmod N,\qquad
 |y_0-C\ell_i y_i|\le h+h^2/D<N .
$$
Thus $y_0$ is divisible by every $C\ell_i$, hence by their lcm $M>h$,
although $0<|y_0|\le h$. This proves sharpness without requiring
proportionality on the smaller overlaps of the construction.
