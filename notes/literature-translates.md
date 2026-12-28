# A guide to the same question in other terminology

The most useful independent motivation is a certificate question for
simultaneous modular approximation. Given many frequencies, can one
certify that every admissible argument misses the prescribed tolerance
on at least one frequency? The theorem computes the worst possible
size of a shortest certificate. A second motivation comes from
irredundant covers of a finite group.

## Exact translations

Write $G=(\mathbb Z/N\mathbb Z)^\times$, $B=G\cap\{\pm1,\ldots,\pm h\}$,
$C=G\setminus B$ and $A=U^{-1}=\{u^{-1}:u\in U\}$. Inverses here are
multiplicative. The notation $-B=B$ does not imply $B^{-1}=B$.

**Minimal complements.** Taking set complements inside $G$ gives
$$
  \bigcap_{u\in U} u^{-1}B=\varnothing
  \quad\Longleftrightarrow\quad
  \bigcup_{a\in A} aC=G
  \quad\Longleftrightarrow\quad AC=G.
$$
Deletion corresponds to deletion on either side. Thus $H$ is exactly
the largest cardinality of a minimal multiplicative complement $A$ of
the prescribed dense set $C$. Each deletion fit for $u$ is a point
covered only by $u^{-1}C$. This recovers the private witnesses of a
minimal cover.

[N. Alon, N. Kravitz and M. Larson, *Inverse problems for minimal complements
and maximal supplements*](https://arxiv.org/abs/2006.00534) ask when a
prescribed set can occur as a minimal complement of **some** partner.
The partner here is fixed in advance. Minimality is required on just
the $A$ side. The paper's maximal supplements involve uniqueness of
representations, another condition altogether.

**Upper transversals.** Form the hypergraph on $G$ with edges $xC^{-1}$
for all $x\in G$. Since $x\in aC$ iff $a\in xC^{-1}$, its upper
transversal number is $H$. This gives an arithmetic family of regular,
uniform, vertex-transitive hypergraphs with an exact answer. See
[M. A. Henning and A. Yeo, *Upper transversals in hypergraphs*,
European Journal of Combinatorics 78 (2019), 1–12](https://doi.org/10.1016/j.ejc.2019.01.002)
for the parameter and [their manuscript, §1](https://findresearcher.sdu.dk/ws/files/155808435/Upper_Transversals_in_Hypergraphs.pdf#page=3)
for the definition. Duplicated edges can be discarded.

**Bohr sets.** Use the cyclic convention in
[B. Green, *Additive combinatorics*, §5.4](https://people.maths.ox.ac.uk/greenbj/papers/additive-combinatorics.pdf#page=45).
Define $D(U,\eta)=\{a\in\mathbb Z/N\mathbb Z:\|au/N\|_{\mathbb R/\mathbb Z}\le\eta
\text{ for all }u\in U\}$, with distance to the nearest integer.
Feasibility is precisely $D(U,h/N)\cap G\ne\varnothing$. For prime $N$,
failure says $D(U,h/N)=\{0\}$. The theorem therefore measures the
largest size of an inclusion-minimal frequency set that cuts a Bohr set
down to zero at this fixed width. For composite $N$ a nonzero argument
may be a nonunit, so the restriction to $G$ matters. The usual estimates
of Bohr set size in terms of frequency count address the forward question.

## An existing ingredient inside the proof

**Minimal generating sets.** There is a second cyclic group here.
After gluing, set $M=\max_i W_i>h$ using positive primitive coordinates,
and discard the maximum. The remaining integers generate the additive
group $\mathbb Z/M\mathbb Z$ since their gcd together with $M$ is one.
Deleting any one of them, say $W_i$, leaves a subgroup of index
$d_i=\gcd_{k\ne i}W_k$ because this gcd includes $M$. The bound
$d_i\ge M/h>1$ proves irredundancy. [S. Harper, *The maximal size of a
minimal generating set*, §1](https://arxiv.org/pdf/2303.09509#page=1)
recalls the formula for nilpotent groups, which gives $m(C_M)=\omega(M)$
for a cyclic group of order $M$. Each distinct prime dividing $M$ counts
once. This explains the familiar private-prime mechanism.

The quantitative step retains the **indices**. They are pairwise
coprime by primitivity and divide $M$. If there are $s$ of them, order
them increasingly. Each of the first $i$ supplies a distinct prime
coprime to $N$ at most $d_i$, so $d_i\ge\ell_i$. Consequently
$$
 h\ge M/d_1\ge d_2\cdots d_s\ge\ell_2\cdots\ell_s .
$$
The group-theoretic count alone loses the first division. A novelty
assessment should separate the familiar irredundancy argument from
the passage to this auxiliary modulus and the quantitative inequalities.

## Similar formulations with different parameters

* [B. Bollobás, S. Janson and O. Riordan, *On covering by translates of
  a set*, §§1–2](https://arxiv.org/pdf/0910.3815#page=2) minimize the
  number of translates in a cover. This distinction can be large. If
  $|G|>|B|^2$, choose $t\notin BB^{-1}$. Then $B$ and $tB$ are disjoint,
  so two translates of $C$ suffice when $B$ is nonempty. Yet $H$ is
  unbounded along such examples, by taking primes $N>4h^2+1$ as $h$
  increases and using the primorial formula.
* [Z. Chen, I. E. Shparlinski and A. Winterhof, *Covering sets for
  limited-magnitude errors*](https://arxiv.org/pdf/1310.0120#page=1)
  construct small sets whose products with a prescribed punctured
  interval cover the residue ring. For prime modulus and symmetric
  interval, restricting their product to units yields exactly the
  translate-cover problem for $B$. Here the translated set is instead
  $C$, the **complement** of that interval in the units, and we seek
  large irredundant covers. This is a related modular covering problem
  with a different target quantity.
* [M. Domokos and E. Szabó, *Helly dimension of algebraic groups*](https://arxiv.org/abs/0911.0404)
  study intersections of closed cosets. The interval contains the
  identity and generally fails closure under multiplication. For
  example $2,h\in B$ but $2h\notin B$ in the full-unit range $h\ge15$,
  $N>h^2$. A coset containing the identity would be a subgroup.
* [G. Conant and A. Pillay, *Approximate subgroups with bounded
  VC-dimension*, §1](https://arxiv.org/pdf/2004.05666#page=3) measure
  VC dimension using the system of left translates. Our fitting
  witnesses realize all one-point deletions as traces on $U$ of
  translates of $B$, while the full trace is impossible. Shattering
  would require every trace, including the full one.
* [J. Håstad, J. C. Lagarias and A. M. Odlyzko, *On the Distribution
  of Multiplicative Translates of Sets of Residues (mod p)*, §1](https://www-users.cse.umn.edu/~odlyzko/doc/arch/mult.translates.pdf)
  study the expected least ordinary residue under random multiplication.
  Our feasibility test compares a minimum over multipliers of a
  **maximum** of signed distances with $h$. We then optimize over
  deletion-minimal failures. Searching only by the phrase
  “multiplicative translates” conflates these statistics.

## Citation follow-up

[Alon, Kravitz and Larson, introduction](https://arxiv.org/pdf/2006.00534#page=1)
trace the existence question back to Nathanson. For a fixed finite nonempty
subset of the integers, one can pass from a complement to a minimal one.
[Biswas and Saha, On non-minimal complements](https://arxiv.org/pdf/2007.08507#page=1)
discuss their results and give conditions excluding a set from being a
minimal complement of any partner. Neither the existence argument nor
that inverse exclusion question evaluates the maximum size for the fixed
partner considered here.

## Search coverage and limits

The search covered openly indexed papers, author manuscripts, publisher
records and arXiv using combinations of “Helly number”, “translates”,
“minimal complement”, “irredundant cover”, “upper transversal”,
“upper domination”, “minimal generating set”, “Bohr set”, “dilates”,
“rectification”, “VC dimension”, “primorial”, and “modular interval”.
The exact reformulations and comparisons above are deductions for this
project. The linked sources establish the surrounding definitions or
results. I found no matching modular Helly formula in these sources.
This does not determine priority. A next review should trace citations
to and from the fixed-partner complement and upper-transversal literature
in MathSciNet and zbMATH, including non-English records, and compare
the actual hypotheses of any candidate theorem.
