# Fully adaptive Boolean multiplication and permutation matrix query frontiers

This package proves lower bounds for read-only entry queries and write-only outputs whose coordinates may be chosen adaptively. It answers the two distinct open quantum matrix-product questions in the conclusion of [Beame–Kornerup–Whitmeyer, November 18 2026](https://arxiv.org/html/2609.26678v3), and closes the corresponding classical Boolean multiplication output-order gap in their [SIAM J. Comput. 55(3), 2026 paper](https://homes.cs.washington.edu/~beame/papers/quantum-matrix.pdf), Theorem 6.15 and Corollary 6.16. All proofs are unconditional in their specified raw-entry query models.

For ordinary square Boolean AND-OR products of side n, let T be worst-case query count, S peak bits/qubits including control, and V the maximum augmented sum of mutable state at actual query boundaries (including O(log n) address/control overhead). With bounded-error correctness and arbitrary output order:

* Classical: T V >= Omega(n^6), so T >= Omega(n^3/sqrt(S+log n)). Standard tiled schedules match the peak and cumulative tradeoffs. The rectangular classical query-space frontier is also matched up to polylogarithms in the dimensions.
* Quantum: T^3 V >= Omega(n^10), so T >= Omega(n^2.5/(S+log n)^.25). The previous strongest lower exponent required output-oblivious algorithms. **A matching intermediate-space quantum upper is not proved.**
* Both have compulsory T >= Omega(n²). The square lower bounds remain valid for a sufficiently small fixed positive global Hamming error fraction, with errors arbitrarily placed among output coordinates.

For true permutation matrix mapping P A Q, with unknown P,Q given by coherent Boolean equality-entry queries and fixed known A with all entries distinct, the complete quantum query tradeoff is soft-Theta(n^1.5+n^2.5/(S+log n)), with tight augmented cumulative lower Omega(n^2.5) up to logarithmic upper overhead. The independent-function-row theorem in the prior paper did not cover correlated true permutations. This is not a direct permutation-value query problem. Classical PAQ peak tradeoffs are known and credited; the package gives a self-contained fixed-source cumulative comparison.

## Proofs

* [QUANTUM.md](QUANTUM.md): fixed expander source on balanced true permutation classes, symmetric-group partial-shuffle noise and multiplicative query progress, uniform avoidance event contraction by the permanent inequality and Holder, then adaptive cumulative charging.
* [CLASSICAL.md](CLASSICAL.md): same source with an enlarged matching transcript, switching, and exact conditional zero-constraint rarity; complete square and polylog-tight rectangular frontier.
* [ROBUST.md](ROBUST.md): degree-capped uniform marginal extraction from arbitrary imperfect output graphs and cumulative charging of correct-enough intervals, with the approximate identity-copy compulsory bound.
* [PAQ.md](PAQ.md): direct harmonic subgroup compression and the separate permutation mapping frontier.

Run `bash replay.sh` to check the pinned manifest and replay all four exact finite control streams. These controls test identities and finite cases; the analytic proofs establish the stated asymptotic bounds. The package does not claim a new ordinary arithmetic matrix multiplication exponent, quantum intermediate-state optimal algorithm, gate or runtime complexity, or hardware speed.
