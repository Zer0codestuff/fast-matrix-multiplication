# Near-linear arity dependence for thin higher-order matrix multiplication

For k input tensors X_j, each omitting its own exterior axis, the k-wise matrix product is

    Y[i_1,...,i_k] = sum_z product_{j=1}^k X_j[i_1,...,i_{j-1},i_{j+1},...,i_k,z].

Let exterior widths be n_1,...,n_k, inner width M and a_k=(k+1)^(-4096k).
The deterministic construction in [PROOF.md](PROOF.md) computes the exact product in soft-O(product n_i) arithmetic and indexing time whenever M<=min(n_i)^a_k, for every fixed k>=2. Its uniform time is at most 2^{O(k² log(k+1))}(log N)^{O(k)} product n_i, N=2+max(M,n_i).

The improvement is the scale of the **proved sufficient width** as arity increases: log(1/a_k)=O(k log k), versus the doubly exponential width guarantee in Bringmann–Gorbachev, [arXiv:2612.27091v1](https://arxiv.org/abs/2612.27091v1), Appendix A. Alman–Li–Pant–Pratt–Williams, [arXiv:2611.05082v1](https://arxiv.org/abs/2611.05082v1), Theorem 1 and §3.4, previously obtained subnaive balanced dense hyperclique contraction with exponent savings of doubly exponential scale. The earlier one-pair cancellation and weak-design construction are credited; the new simultaneous bucket/identity versus all-collision identity and one-small-exterior induction yield the improved dependence. These explicit constants are deliberately conservative; we do not claim a numerical improvement at each fixed small arity, a first subnaive algorithm, or a tight lower bound.

For balanced K-index dense scalar hyperclique contraction, the same construction saves at least n^{a_{K-1}} up to the stated overhead. In particular for 3<=K<=c log log n/log log log n (sufficiently small c), the uniform real-arithmetic and indexing bound is n^K exp(-(log n)^{3/4}) for sufficiently large n.

The classical-base proof uses only the established thin two-wise primitive and does not rely on the recent exact ordinary matrix multiplication exponent. [RING.md](RING.md) separately imports Uznański's December 16 exact below-threshold integer-circuit theorem at a pinned primary revision; under that named base input, the same reductions give O_k(product n_i) total ring operations over every commutative unital ring, including Z. This removes even the polylog arithmetic factor for fixed arity. It is not a new verification of that primary theorem or a noncommutative, arbitrary-bit, ordinary square exponent, or hardware-performance claim.

## Reproduction

Run `bash replay.sh` from this directory. The exact integer/rational verifier checks coefficient identities, row injectivity, overlap moments and conditional expectations, shyness, two-bank indexing and invalid masks, recursive exponent and volume budgets. It does not benchmark asymptotically large instances. Finite checks complement the proof and independent adversarial reviews, rather than replace them.
