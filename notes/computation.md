# Independent finite checks

Reproduce the [witness file](../experiments/results/oracle.txt) with

```sh
cargo run --release --locked --manifest-path experiments/Cargo.toml --example oracle
```

The release executable took 0.18 seconds here after compilation. The five
[regression tests](../experiments/tests/oracle.rs) took 0.84 seconds on
the same run. These times are illustrative.

## Why the enumeration is exhaustive

The [oracle](../experiments/src/lib.rs) identifies opposite units and
anchors one index to 1 by scaling. Every minimal obstruction admits this
normalization, since repeated signed classes would contradict minimality.
It extends increasing prefixes. For each multiplier it stores either
a fit or the unique index missed. Two misses can never become one under
extension. A prefix lacking a private witness for any index cannot extend
to a minimal obstruction, since restricting a final deletion witness
would supply one. No infeasible prefix needs extending. An independent
subset loop with no anchoring or pruning verifies all orbits for
$3\le N\le25$ and $1\le h\le\lfloor N/2\rfloor$.

## Determinant graphs

For the eight prime squares below we stop at size four. For each surviving
quadruple we rescan all unit multipliers modulo sign, then minimize over
the entire scaling orbit. The number of distinct anchors times the
stabilizer order modulo sign must equal four. In the witness file the
six determinants use pair order 12, 13, 14, 23, 24, 34. The vector
$a$ gives a multiplier for each deletion in order.

| p | Empty | Adjacent edges | Matching | Triangle with pendant edge | Cycle | Complete |
|---:|---:|---:|---:|---:|---:|---:|
| 7 | 0 | 0 | 0 | 0 | 0 | 0 |
| 11 | 0 | 2 | 0 | 0 | 1 | 0 |
| 13 | 0 | 0 | 1 | 0 | 1 | 0 |
| 17 | 2 | 6 | 1 | 0 | 2 | 1 |
| 19 | 3 | 0 | 0 | 4 | 6 | 0 |
| 23 | 10 | 8 | 1 | 3 | 4 | 0 |
| 29 | 20 | 35 | 5 | 6 | 27 | 1 |
| 31 | 20 | 30 | 1 | 1 | 45 | 0 |

Parity permits only 0, 2, 4 or 6 edges. Two edges meet or are disjoint,
and their complements give the two four-edge types. Thus all six
permitted graph types actually occur, even at the single prime 29.
The table counts 247 orbits in total. Graph type alone does not determine
an orbit.

## Modulus boundary at radius 15

We searched all 38 integers $30<N\le225$ with $\gcd(N,15!)=1$, without
a cardinality limit. These are primes since $17^2>225$.

| Admissible modulus | Exact value by enumeration |
|---|---:|
| 31 | 0 |
| 37 | 10 |
| 41, 43, 47 | 8 |
| 53, 59 | 6 |
| 61 through 101, 107, 109, 127 | 5 |
| All other admissible moduli in the search | 4 |

At 31 the interval contains every unit. The four-element construction
$\{30,15,10,6\}$ becomes critical at 73 in this search and remains
critical thereafter, including at 127 where a larger obstruction exists.
[Lean](../HellyNumbers/Boundary.lean) verifies that $\{1,2,19,38,40\}$
is critical at 127, so the predicted value four fails there. The [formal search](../HellyNumbers/Search/Fifteen.lean) proves
the upper bound five and the entire table. It normalizes by a deletion
multiplier and branches on short entries. This differs from the Rust
search, which anchors an entry at one. Together with the theorem above 225,
this makes 127 the largest exceptional full-unit modulus for $h=15$.

## Census verification

[Lean](../HellyNumbers/Search/FourProof.lean) proves membership and
uniqueness of anchored tuples. For each of the eight primes, the kernel
evaluates the canonical filter and graph bins. The [review](review.md)
explains the orbit interpretation. The table checks compare all six
bins with Rust, and recover the anchored counts from stabilizers.

## Threshold checks

The tests verify each predicted row directly and check pairwise inequivalence
by scaling through all signed units. The cases $(N,h)=(11027,105)$ and
$(7^6,165)$ give six and ten classes. At $(3^{11},385)$ the first two
eligible primes are 2 and 5. The two possible powers 2 and 4 give sixteen
and two classes respectively. Exhaustiveness in these large cases comes
from [the classification and count](../HellyNumbers/Count.lean).
