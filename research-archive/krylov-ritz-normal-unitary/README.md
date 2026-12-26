# Random Krylov Ritz matrices: the normal obstruction and the unitary guarantee

26 December 2026.

The following two theorems settle a sharp qualitative boundary in the random-start Ritz conditioning question from [Amsel et al., Simons Workshop Problem 3.5, arXiv:2602.05394v3](https://arxiv.org/html/2602.05394v3#S3.SS3). They concern exact Krylov compression, not running Arnoldi in a fixed floating-point format.

**Normal-input obstruction.** There are deterministic complex diagonal normal and real normal matrices, with norm at most one, distinct eigenvalues and polynomial-bit dyadic entries, whose exact Ritz compression at a prescribed Krylov dimension from **ordinary iid Gaussian starts** has every eigenbasis condition at least exp(Ω(k√log k)) with probability at least 0.9, where the dimension n is Θ(k^25). A disk of radius 2^(-k-1) is in its ε_k-pseudospectrum for ε_k=exp(-Θ(k√log k)), on the same event. As a result there is no uniform bound polynomial in n times ε^β on expected pseudospectral area for ANY fixed β>0, and no polynomial high-probability condition guarantee even for normal input. See [the complete proof](NORMAL-OBSTRUCTION.md). The ordinary iid law is obtained via literal near-copy pairs of spectral nodes, rather than assumed weighted starts; a uniform finite separation and real/dyadic realization are proved.

**Unitary-input guarantee.** For every complex unitary matrix, without a node-spacing or Vandermonde hypothesis and including repeated eigenvalues, the actual Ritz matrices from a standard circular complex Gaussian start simultaneously have unit-column diagonalizers of condition at most 128 n^5/η² with probability at least 1−η. Fixed positive variance scales in the distinct eigenspaces are permitted. The proof is a direct identity for spectral projector norm in terms of the original scalar weight derivatives, and Koebe's one-quarter theorem for the rational inverse branch omitting its own node. See [the complete proof](UNITARY-CONDITIONING.md). This positive theorem does not claim real-Gaussian conjugate-paired weights.

The August 2026 update to the workshop question cites Peng's negative example for arbitrary diagonalizable matrices with extremely ill-conditioned input eigenbasis. The normal obstruction above answers the explicit remaining normal-input question (input eigenbasis condition one); the unitary theorem establishes the opposite behavior on the circle, including the cited circulant shift. The normal construction is not a counterexample for Hermitian Lanczos or for unitary input. No ordinary matrix multiplication exponent, new rank, or measured hardware performance is claimed. The proof and benchmark scope of this qualitative numerical linear algebra result should not be confused with a dense-MM arithmetic improvement.

[Prior literature and independent checks](AUDIT-AND-PRIOR.md).

## Reproduction

Run `bash replay.sh` using Python 3 with the standard library only. The script validates the exact manifest and compares all three independent exact rational-complex verifier outputs with the supplied bytes. The examples check the polynomial, residual, pair cluster, actual coordinate realization and finite-grid identities; they are not numerical probability simulations or asymptotic benchmarks.
