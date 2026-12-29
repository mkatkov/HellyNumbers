# Helly numbers of multiplicative translates

How many residues can be needed to show that **no single unit multiplier**
moves them all into a short signed interval?

Let $G=(\mathbb Z/N\mathbb Z)^\times$ and
$B=G\cap\{\pm1,\ldots,\pm h\}$. Write $H(N,h)$ for the largest size
of an inclusion-minimal family of translates $u^{-1}B$ with empty
intersection. Such a family is a certificate that no multiplier works.

Imagine receiving a modular vector whose coordinates share an unknown
unit scale. A fit recovers a scale under which every coordinate is small.
A short certificate identifies a few coordinates that rule out every scale.

There is also a covering question. Put $C=G\setminus B$. How large can
a cover of $G$ by translates of $C$ be if removing any member breaks it?
When $N$ is prime and $N>4h^2+1$, two translates suffice to cover $G$,
yet the largest inclusion-minimal cover grows without bound as $h$ grows.
The two questions have exactly the same certificate size.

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
sharp examples are verified in Lean. Lean also verifies the exact value $j+1$ when
$j^3N>32h^2$ for $j\ge3$ with the same prime-product thresholds.
The [classification](HellyNumbers/Wide.lean) and threshold count cover
compatible extremizers throughout this range. When $j\ge4$, they cover
all extremizers if $N>h^2$ or $(j-1)^3N>32h^2$. For a fixed size $k+1$
with $k\ge3$, the independent condition $NP_{k-2}\ge 2h^2$ and $N>2h$
suffices for the compatible classification.

Lean also verifies the relationship to the sparsest integer solutions
of a single equation. The prime-product bound in that setting has prior
literature, as detailed in the reviews below.

## All radii for large moduli

For $N>h^2+(h-1)^2$ and $h\ge1$, the following cases give an exact answer.
Write $q=\ell_1$ and $K=(\mathbb Z/N\mathbb Z)^\times/\{\pm1\}$.

| Radius | Helly number |
|---|---|
| $h<q$ | Zero for trivial $K$, otherwise two |
| $q\le h<\ell_2$ | Let $d=\lfloor\log_q h\rfloor$ and $r$ be the order of $q$ in $K$. The answer is three if $2d<r\le3d$ and two if $r>3d$ |
| $\ell_2\le h<\ell_2\ell_3$ | Three |
| $h\ge\ell_2\ell_3$ | The product formula above |

The order always exceeds $2d$ in the second row. For example, at radius
two the answers at moduli seven and eleven are three and two respectively.
The [cyclic interval proof](latex/low.tex) explains the change.

## Further reading

* [Response to the mathematical review](notes/revision.md)
* [Manuscript source](latex/main.tex) and [build instructions](#build-the-paper)
* [Group covers, transversals and Bohr sets](notes/literature-translates.md)
* [Sparse integer solutions, reconstruction and lattice geometry](notes/literature-geometry.md)
* [Proof and examples](notes/theorem.md)
* [Extension using lattice area](notes/lattice.md)
* [Related work, open problems and publication considerations](notes/references.md)
* [Cubic range](notes/cubic.md), [formal geometry](notes/geometry-check.md) and [classification](notes/extremal.md)
* [Boundary search, determinant graphs and witnesses](notes/computation.md)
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
| [Support](HellyNumbers/Support.lean) | Bézout support and reduction from compatible families |
| [Classification](HellyNumbers/Classification.lean) | Unique primitive representatives and converse |
| [Count](HellyNumbers/Count.lean) | Exact threshold enumeration with eligible primes |
| [Wide](HellyNumbers/Wide.lean) | Classification by divisibility, cubic threshold representatives and uniqueness of the direction on a deletion |
| [Cubic](HellyNumbers/Cubic.lean) | Cubic overlap bound and exact formula |
| [Small](HellyNumbers/Small.lean) | Exact value three from the second eligible prime to the four-point threshold under the determinant bound |
| [Low](HellyNumbers/Low.lean) | Exact values below the second eligible prime, including absence in the trivial quotient |
| [ArcGroup](HellyNumbers/ArcGroup.lean) | Local certificates for containment in a translate of consecutive powers |
| [Boundary](HellyNumbers/Boundary.lean) | Decidable fit and criticality predicates, with a five-point obstruction at 127 |
| [Fifteen](HellyNumbers/Search/Fifteen.lean) | Complete radius-15 theorem for $N>30$ coprime to $15!$, including absence at 31 |
| [FourProof](HellyNumbers/Search/FourProof.lean) | Exact anchored quadruple enumeration without duplicates |
| [Graphs](HellyNumbers/Search/Graphs.lean) | Six graph witnesses at $29^2$ |
| [Square](HellyNumbers/Square.lean) and [Examples](HellyNumbers/Examples.lean) | Independent divisor bound and exact square-modulus cases through 23 |

The two square-modulus files use a separate namespace, `HellyNumbers.Square`, with canonical
unit representatives modulo $p^2$. At $h=p-1$, the Helly numbers are
three for 3, 5 and 7, and four for 11, 13, 17, 19 and 23.

After fetching the Lean cache, run `scripts/check.sh` for the build, axiom
audit, Rust tests, witness comparison and paper compilation. This requires
Python 3, Rust with Cargo, TeX Live and latexmk in addition to Lean.

## Kernel verification

For $2h<N$, use `fitsDecidable` or `criticalDecidable` on finite sets.
For explicit lists, [certificate_iff](HellyNumbers/Search/Witness.lean)
gives the full decision procedure. A short list of deletion witnesses
suffices for `certificate_sound`. In both cases the checker excludes
all possible common multipliers.

[upper_sound](HellyNumbers/Search/Sound.lean) converts a successful
bitmask search to a universal bound. The final exceptional modulus at
radius 15 is 127, where the exact value is five. The search proofs use
`decide +kernel`. Rust is an independent implementation and is never
called by Lean. The [review](notes/review.md) records how the paper
interprets the computed census and which arguments remain informal.

## Reproduce the finite search

```sh
cargo run --release --locked --manifest-path experiments/Cargo.toml
```

This enumerates signed unit subsets containing 1, of sizes two through
four at 3, 5, 7, 11 and 13. The Rust code found small critical examples.
Lean checks the claims separately.

To reproduce the four-element orbit and determinant table through 31, run

```sh
cargo run --release --locked --manifest-path experiments/Cargo.toml --example four
```

The independent search checks all six graph types and the modulus
boundary at radius 15. The output includes full deletion witnesses.

```sh
cargo test --release --locked --manifest-path experiments/Cargo.toml --test oracle
cargo run --release --locked --manifest-path experiments/Cargo.toml --example oracle
```

## Build the paper

The [aiXiv preparation guide](submission/README.md) describes attribution,
the release citation, metadata and local PDF checks. To produce a review
package without uploading, run `python3 submission/prepare.py`.

With a standard TeX Live installation and latexmk, run

```sh
cd latex
latexmk -pdf -halt-on-error main.tex
```

This creates `latex/main.pdf`. Generated TeX files and the PDF are ignored by Git.
