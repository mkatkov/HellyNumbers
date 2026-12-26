# Helly numbers of multiplicative translates

How many residues can be needed to show that **no single unit multiplier**
moves them all into a short signed interval?

Let $G=(\mathbb Z/N\mathbb Z)^\times$ and
$B=G\cap\{\pm1,\ldots,\pm h\}$. Write $H(N,h)$ for the largest size
of an inclusion-minimal family of translates $u^{-1}B$ with empty
intersection. Such a family is a certificate that no multiplier works.

## The exact formula

For $N>h^2$, $h\ge15$ and every integer through $h$ a unit modulo $N$,

$$
H(N,h)=1+\max\{j:P_j\le2h\},
\qquad P_j=\prod_{i=1}^j p_i
$$

where $p_i$ is the $i$-th prime. For example, the value is four for
$15\le h<105$ and five for $105\le h<1155$. At both $N=17^2,h=16$
and $N=19^2,h=18$, the four indices $30,15,10,6$ attain the bound.

For arbitrary $N>h^2$, list the primes coprime to $N$ as
$\ell_1<\ell_2<\cdots$. If $\ell_2\ell_3\le h$, replace the test in
the maximum by $\ell_2\cdots\ell_j\le h$. This statement and the
sharp examples are verified in Lean. A separate proof on paper extends
the range to $jN>4h^2$.

* [Proof and examples](notes/theorem.md)
* [Extension using lattice area](notes/lattice.md)
* [Related work, open problems and publication considerations](notes/references.md)
* [Cubic range on paper](notes/cubic.md) and [classification on paper](notes/extremal.md)
* [Assessment and parallel research program](notes/program.md)

## Lean verification

The only direct dependency is Mathlib, pinned by the Lake manifest.
With the Lean toolchain managed by elan, run the following in a fresh checkout.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

| File | Main contribution |
|---|---|
| [Rigidity](HellyNumbers/Rigidity.lean) | Proportionality of signed representatives on three common indices |
| [Glue](HellyNumbers/Glue.lean) | A global integer vector from single-deletion witnesses |
| [Upper](HellyNumbers/Upper.lean) | Private prime divisors and the product bound |
| [Lower](HellyNumbers/Lower.lean) | A matching construction for each admissible set of primes |
| [Formula](HellyNumbers/Formula.lean) | `exact_formula` for the primes coprime to the modulus |
| [Primorial](HellyNumbers/Primorial.lean) | `primorial_formula` for a full interval of units |
| [Translates](HellyNumbers/Translates.lean) | `HellyNumber.translates` in the unit group, including sharpness |
| [Square](HellyNumbers/Square.lean) and [Examples](HellyNumbers/Examples.lean) | Independent divisor bound and exact square-modulus cases through 23 |

The two square-modulus files use a separate namespace, `HellyNumbers.Square`, with canonical
unit representatives modulo $p^2$. At $h=p-1$, the Helly numbers are
three for 3, 5 and 7, and four for 11, 13, 17, 19 and 23.

## Reproduce the finite search

```sh
cargo run --release --manifest-path experiments/Cargo.toml
```

This enumerates signed unit subsets containing 1, of sizes two through
four at 3, 5, 7, 11 and 13. The Rust code found small critical examples.
Lean checks the claims separately.
