# Assessment and parallel research program

## Recommendation

The four research workstreams are integrated. I would lead the paper
with the modular certificate theorem and the cubic extension. The
classification and count supply a second result with a different purpose,
describing compatible extremal classes at a threshold and all classes under the stronger overlap bound. The six determinant graph
types are now realized. Classifying all incompatible quadruples within
each type is still open.

### Standalone assessment after verification

These are subjective grades for this project, independent of any application.

| Dimension | Grade | Reason |
|---|---:|---|
| Mathematical interest | 9/10 | A sharp formula, a classification and an unexpected nonmonotone boundary |
| Originality | 7/10 | The modular passage and nonvertex argument look promising. Prime omission and the arithmetic threshold have direct precedents. Priority is uncertain. |
| Proof reliability | 9.5/10 | The main results have kernel-checked proofs. Finite searches and several auxiliary arguments have separate evidence. |
| Computational evidence | 9/10 | Two independent searches agree, with complete small-instance checks and explicit witnesses |
| Publication readiness | 8/10 | A reproducible draft with a clear scope still needs expert review of novelty, exposition and attribution |

There is a simple reason to care about the extremum. For prime
$N>4h^2+1$, two translates of the complement of the signed interval
can cover the entire group, yet an inclusion-minimal cover can be
arbitrarily large as $h$ grows. The first assertion follows by choosing
a translate disjoint from the interval, since the ratio set has at most
$4h^2$ elements. The second is the primorial formula. In data terms,
the same theorem bounds how many entries of a modular vector one must
exhibit to certify the failure of a common change of scale.

## Where the contribution lies

The arithmetic has close precedents. The [support comparison](literature-geometry.md)
identifies the one-row case of Dubey and Liu and the prime-omission example
of Aliev and coauthors. Both the prime product and the omission pattern
should be credited. The [translate review](literature-translates.md)
explains the connections to minimal complements, Bohr sets and upper
transversals. These reformulations suggest different audiences for the
same theorem.

The claim to evaluate for novelty is the exact passage between these
problems. Rigidity forces compatible deletion fits, gluing turns them
into one primitive vector, and discarding the maximum produces an
indispensable Bézout row. The reverse extremal construction adjoins one
large coordinate. The relation $H=1+S_N(h)$ compares worst cases and
makes no assertion that every row lifts. A second candidate contribution
is the deduction of lattice nonredundancy from minimal infeasibility.
The search has established relevant prior work, not priority.

| Claim | Current evidence | Main risk or next check |
|---|---|---|
| Exact value for $N>h^2$, $h\ge\ell_2\ell_3$ | Lean, including translates and sharpness | Keep the hypotheses visible in every statement |
| Specified prime squares through 23 | Separate Lean proofs | Avoid extrapolating the small cases |
| Support interpretation and small-radius corollary | [Support](../HellyNumbers/Support.lean), [Small](../HellyNumbers/Small.lean) and [Low](../HellyNumbers/Low.lean) | The small-radius bound is sufficient |
| Classification and threshold counts | [Classification](../HellyNumbers/Classification.lean) and [Count](../HellyNumbers/Count.lean) | Four-element classification requires compatibility |
| $j^3N>32h^2$ | [Cubic](../HellyNumbers/Cubic.lean) and [geometry guide](geometry-check.md) | The optimal constant is open |
| Graph types and boundary | [Two enumerations](computation.md) and [formal counterexample](../HellyNumbers/Boundary.lean) | [Kernel proof for all admissible moduli](../HellyNumbers/Search/Fifteen.lean) |

Run `scripts/check.sh` to verify the current checkout. The
[review](review.md) separates the formal results from the paper
arguments. The expanded audit covers 65 declarations. The independent Rust
checks include 247 four-element orbits and all 38 full-unit moduli
between 30 and 225 at radius 15. At 127 the predicted four fails even
though the original four-element construction remains critical.

## Original work allocation and acceptance criteria

The sections below record the plan used to assign work. The agents used
disjoint files in a shared working tree. After the parallel sessions ended,
the coordinator completed the chain integration, threshold converse and
count, and final verification. The code and tests above are the record
of what ran. External publication review remains independent.

### Four agents, first round

Use separate branches or worktrees, one owner for each new file. Read the
current modules as dependencies. Keep the existing declarations stable.
A coordinator owns the imports in HellyNumbers.lean, the audit list and
the manuscript. Do not update a shared dependency cache concurrently.

| Agent | Independent assignment | Deliverable and acceptance criterion |
|---|---|---|
| A. Compatibility | Extract the exact hypotheses used after rigidity in Glue and Upper. Work in HellyNumbers/Compatible.lean. | Given $m\ge4$, $N>2h$ and compatible deletion choices, construct a primitive unit vector with the deletion bounds. Instantiate it for $m\ge5$, $N>h^2$ without strengthening assumptions. |
| B. Classification | In HellyNumbers/Primitive.lean start from an abstract positive primitive vector satisfying the deletion inequalities. | Prove the converse, uniqueness up to signed permutation and common scale, and $M\le h^2$. Check that the converse for four indices only targets compatible families. No dependency on A for this direction. |
| C. Geometry | In notes/geometry-check.md and HellyNumbers/Overlap.lean isolate the third-fit determinant, span and convexity argument. | Derive the nonvertex exclusion assuming $N^2>6h^3$ and $N>2h$. Handle the two retained points explicitly. State the lattice index consequence separately from the polygon bound. |
| D. Computation | In experiments/tests and a new example implement a direct signed-unit oracle independent of the existing masks. | Check all deletions, full infeasibility and scaling orbits. Match the table for small primes, test stabilizers, and save explicit witnesses with the six determinant values. Give exact search limits and runtimes. |

### Second round and integration

1. **A and B** combine the two directions into a bijection. A proves the
   eligible-prime support formula and the reduction to a row. B orders
   the deletion gcds and proves the threshold counting formula. Test the
   six classes at $h=105$, for example with prime $N=11027$ (checked by trial division), and a composite case with an eligible prime gap.
2. **C** proves the polygon estimate independently for any centrally
   symmetric lattice polygon in the square. Review the half-perimeter in
   the infinity norm and split out two and three vertex pairs. Combine
   with the index estimate, then use A's compatibility interface. Keep
   the stronger rank-two index refinement separate so the cubic result
   can be reviewed without it.
3. **D** searches along the modulus boundary and records whether the
   construction fails, a larger obstruction exists, or an exact value
   has actually been certified. For a lower bound supply a witness. For
   an upper bound provide exhaustive coverage or a proof. For four points,
   distinguish adjacent from disjoint nonzero determinant pairs before
   counting graph types up to permutations.
4. **Coordinator** exchanges proof reviews between A and C and between
   B and D. Integrate each completed result separately. Require a clean
   build, an expanded axiom audit, named finite regression cases, and a
   manuscript statement matching the implemented hypotheses. Record
   any failed examples and keep unresolved claims labeled.

## Publication checks

* Trace citations in both directions from the sparse-support and minimal
  complement papers, including the earlier construction credited to Cook,
  Fonlupt and Schrijver. Compare each theorem's quantifiers and parameter
  normalization. Obtain a subject expert's priority review.
* Have a reader reproduce the small-radius proof, threshold count and
  cubic constant without using the computational output. Check equality
  cases of every strict modulus bound.
* Automate the commands in the [README](../README.md), inspect the PDF
  after changes and record the final software revision. Review the draft
  for authorship, AI use and the selected venue's current submission rules.
