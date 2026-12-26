# Oblivious robust sparse matrix products and tensor contractions

This result gives a nonadaptive reduction from robust output-sparse multiplication to any exact sparse multiplication algorithm. It also establishes sharp aspect-ratio obstructions for volume-capped separable queries, including an information lower bound for signed one-sparse maps.

* **Robustification.** Given a real tensor of fixed order with N entries and any k, issue a fixed polylogarithmic list of separable signed one-sparse query maps, each with at most k potential outputs. Total queried volume and decoding time are k times polylogarithmic factors. With high probability for each fixed input X, the O(k)-sparse result satisfies ||X−X̃||∞ ≤ ||X_{−k}||F/√k. No tail-scale estimate, adaptive compressed product, knapsack, or additive dimension-sized budget scan is needed. The exact sparse matrix-multiplication oracle transfers directly, as does a fixed multilinear tensor contraction in which each free index belongs to one input tensor.
* **Converse.** When every axis has size at least k, arbitrary dense nonadaptive separable queries of volume at most k need Ω_d(log^(d−1)(2k)) queries even for exact k-sparse recovery. At this minimum query order, total volume Ω_d(k log^(d−1)(2k)) is necessary and sufficient for exact recovery with unrestricted dense maps. The dense construction uses classical universal hyperbolic-cross interpolation and does not have the near-output decoder or sparsity-preserving maps of the robust upper. A separate finite-information bound applies to signed one-sparse queries at any axis lengths.

The relevant prior is Bringmann–Fischer–Nakos, [Robustifying Sparse Matrix Multiplication, ESA 2026](https://arxiv.org/html/2607.01427v1), particularly Theorem 2 and §1.3: their adaptive column-budget/knapsack reduction achieves the sparse arithmetic rate; the advance here is an oblivious, scale-free reduction at that rate with a near-output decoder and fixed-order contraction generality. This is not a new dense-MM exponent, a measured hardware result, a universally faster implementation, or an exact-k output count for the robust guarantee. Exact RealRAM and ordinary bounded integer/common-grid arithmetic with a compatible exact oracle are covered; arbitrary independently scaled exponents and rational denominators are not asserted. See both proofs for model details and lower-bound hypotheses.

## Contents and exact replay

* [Robust construction and proof](robust-contraction/README.md)
* [Query-shape and information converse](separable-query-converse/README.md)

Run `bash replay_all.sh` using Python 3 and standard shell tools. The standalone checks evaluate exact finite prefix cancellations, literal split products and signed contractions, a noiseless/noisy group beam, independence constructions, rectangular support ranks and hyperbolic interpolation, and signed measurement variances. They are algebraic checks, not empirical proofs of the asymptotic results.
