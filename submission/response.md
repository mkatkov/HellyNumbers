# Response to the aiXiv review of 29 December 2026

Thank you for identifying where the scope of the results was difficult to reconstruct. We have revised the exposition and verification guide. The mathematical bounds, numerical results and Lean proofs are unchanged.

1. **Scope.** Section 2 now explains that for $j\ge3$ and $L_j\le h<L_{j+1}$, either $N>h^2$ or $j^3N>32h^2$ suffices for the exact value, without assuming compatibility. This disjunction gives the minimum in the abstract. The cubic condition relaxes the square condition for $j\ge4$. The product starts at the second prime coprime to $N$, so the omitted prime is 2 only for odd $N$.

   Theorem 5.1 assumes $h\ge3$ and $N>h^2$. Compatibility follows for $m\ge5$ because two deletions share at least three indices. For $m=4$ the classification covers compatible classes only. Under $N>h^2$ at $h=L_j$, Theorem 5.2 therefore counts every extremal class for $j\ge4$ and the compatible classes for $j=3$. Corollary 6.3 extends the compatible classification to the cubic range. For $j\ge4$ it covers all extremizers if $N>h^2$ or $(j-1)^3N>32h^2$.

2. **Proof details.** Lemma 6.2 now orders the nonvertex pairs explicitly. Each new representative lies outside the integer span of all other pairs, so every ordering gives successive indices at least two. For three vertex pairs the proof explains independence, the sign comparison and the determinant bound. Proposition 7.1 identifies the two deletion pairs in which each sign occurs. The preliminary application of Pick’s theorem gives a separate linear bound. The cubic proof uses the lattice index and the polygon edge estimate.

3. **Formal verification.** Appendix A maps every numbered result to Lean declarations or formal ingredients and identifies arguments supplied on paper. In particular, HellyNumbers.cubic_formula assumes exactly $32h^2<j^3N$. The appendix gives commands for building the proofs and inspecting individual signatures.

4. **Finite search.** Section 7 separates the all-radius proof, the quadruple census and the radius-15 computation. For the 37 admissible moduli in $31<N\le225$, each outlier generates a binary tree of depth at most 15. Before pruning, the bound per modulus is $(\lfloor N/2\rfloor-15)(2^{16}-1)\le6{,}356{,}895$ nodes. The proof explains coverage and pruning. The [archived source](https://doi.org/10.5281/zenodo.25747794) contains the search and certificates. With the specified Lean toolchain and dependencies, run `lake exe cache get` and `lake build HellyNumbers.Search.Fifteen` from the repository root. No external search data are needed.

5. **Contributions.** The local PDF contained both paragraphs. We could not reproduce the reported cutoff locally. We have kept the heading and both paragraphs together and checked the revised PDF for the complete statement.
