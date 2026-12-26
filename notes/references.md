# Related work and next questions

**Proof obligation.** Establish whether known results supply an upper bound
on the size of a minimal non-fitting family, particularly when $h^2\ge N$.
The references below describe precisely what enters the argument.

* M. Domokos and E. Szabó, [Helly dimension of algebraic groups](https://arxiv.org/abs/0911.0404).
  Their Helly parameter concerns cosets. Here the translated set is a
  specified signed interval, generally not a subgroup. The compactness
  question is similar. Their bound does not give our product formula.
* J. Cilleruelo and M. Z. Garaev, [Congruences involving product of intervals
  and sets with small multiplicative doubling modulo a prime and applications](https://arxiv.org/abs/1404.5070),
  especially Lemmas 2 and 3. Their congruence lattice and uniqueness of
  small positive fractions motivate the signed comparison of two fits.
  Both signs and composite moduli matter here. Our three-coordinate argument
  works even when two-coordinate determinants can equal $\pm N$.
* [Pick's theorem](https://mathworld.wolfram.com/PicksTheorem.html)
  applied in a basis of that lattice gives the explicit bound $sN\le4h^2$
  on a nonproportional overlap of size $s$. This is the input to the
  [wider-range proof](lattice.md).
* The [prime number theorem](https://mathworld.wolfram.com/PrimeNumberTheorem.html)
  yields $H(N,h)\sim\log h/\log\log h$ for full unit intervals as
  $h\to\infty$ in the proven range. Indeed $\log P_j\sim j\log j$.
  This asymptotic concerns a sequence of admissible moduli.

## Problems worth pursuing

1. Determine the first genuine failure of the product formula as the
   interval grows for a fixed modulus. The area bound supplies a sufficient
   condition. Equality or failure of that condition does not give a counterexample.
2. Classify extremal configurations up to signed indices and common scaling.
   For minimal obstructions of size at least five, inspect the primitive
   glued vector and its private divisors in the [upper bound](theorem.md).
   A product just below the threshold severely restricts their prime factors.
3. Classify the possible patterns of nonzero determinants in four-element obstructions.
4. Treat asymmetric intervals and unions of intervals only after identifying
   a substitute for rigidity, or a reason it must fail.

## Publication

This is a working research record. A targeted literature search located
no identical formula. That is not a determination of priority. The precise
contribution to evaluate is the threshold, the matching construction and
the extension beyond the square-root range. The result has potential as
a short paper in combinatorial number theory.

[INTEGERS](https://math.colgate.edu/~integers/) and the
[Bulletin of the Australian Mathematical Society](https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/information/about-this-journal)
are possible venues. These notes and proofs were developed with AI assistance.
Independently review the proofs, references and novelty before submission.
[INTEGERS' instructions](https://math.colgate.edu/~integers/submit.html)
require author-written prose and disclosure of AI assistance.
