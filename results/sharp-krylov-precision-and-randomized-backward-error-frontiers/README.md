# Sharp Krylov precision and randomized backward-error frontiers

26 December 2026.

Two complementary open directions in numerical linear algebra are resolved in rigorous, separately specified models. They concern precision for the standard conjugate-gradient recurrence, and two-sided information complexity for general normwise backward error.

## 1. Actual round-to-nearest n-step conjugate gradient

For the standard real CG recurrence on a symmetric positive-definite system, with separate independent true-residual stopping tests and no residual refresh, the [upper proof](cg-precision-upper-and-error-models/README.md) gives sufficient significand precision

    p = O(n log(2κ) + log(n/ε)).

This improves the O(n³ log(2+nκ/ε)) actual-scalar-RN sufficient bound in [Sinha, 2609.08066v1, Theorem 4 and Corollary 2](https://arxiv.org/html/2609.08066v1). The same proof also gives sharp lower constructions in inexact/error-axiom models; these are explicitly distinguished from deterministic actual rounding.

The [actual RNE lower](cg-actual-rne-lower/README.md) constructs, for every n≥4 and p≥C n log(2n), a literally representable real SPD tridiagonal matrix and a one-coordinate right-hand side. With ε=δ², log(1/δ)=p/(n−1)+O(1), none of the first n iterates succeeds even under an exact true-residual normwise backward test. All computed divisors remain positive. The obstruction is not an allowed-but-nonactual adversarial relative error.

The [FMA/order companion](cg-fma-order-robustness/README.md) shows that the SAME input works for the usual nonfused, fused, arbitrarily reassociated summation and exact-accumulation-to-RN kernels with stored p-bit coefficients and the conventional HS recurrence. It obtains κ=Θ(n²/δ) by an explicit Rayleigh vector. Thus p=Ω(n log κ) even for polynomially conditioned systems at polynomially small tolerance. This matches the upper in the stated high-condition accuracy regime (e.g. ε comparable to κ^-2 up to polynomial n factors, and log(1/ε)=O(n log κ)); **it is not a matching joint lower in every κ,ε regime**. This gives a sharp actual-rounding dimension/condition frontier for [Simons workshop Problem 2.17](https://arxiv.org/html/2602.05394v3#S2.SS6), including FMA robustness beyond Sinha's two-dimensional nonfused obstruction. No claim for residual refresh, reorthogonalization, restart, arbitrary preconditioning or altered recurrence. Unbounded exponent range/no underflow or overflow is part of the actual model.

## 2. No dimension-free randomized general backward-error matvec rate

For a fixed nonzero b, general real invertible A, even with known singular values and arbitrary adaptive exact queries to both A and Aᵀ, every algorithm guaranteeing probability ≥2/3 of

    ||Ax-b|| / (||A|| ||x|| + ||b||) ≤ ε

needs Ω(min{√n, ε^-1 log(2+ε√n)}) worst-case queries (also worst-case expected query count) for small positive ε. In particular for n^-1/3≤ε≤1/128 this is Ω(ε^-1 log n), even with polynomial condition. The theorem is [proved directly](randomized-general-backward-error-lower/README.md) with one hidden small singular value, deterministic left spectral mass, two independent adaptive Gaussian innovation banks and a uniform Chebyshev extrapolation bound.

The bound matches the O(log(n)/ε) randomized two-sided matvec upper implied by [Dereziński–Nakatsukasa–Rebrova, 2604.16075v2, Theorem 21 and Corollary 25](https://arxiv.org/html/2604.16075v2), in that broad accuracy regime, and the general backward-error setting of [Dereziński–Mahoney–Meyer–Musco, 2611.18545v1](https://arxiv.org/html/2611.18545v1). The upper has the stronger matrix-only denominator. This answers negatively the question of an n-independent universal general randomized matvec rate stated in DNR Section 7; it does not close the whole high-accuracy joint frontier or imply an explicit-input arithmetic/bit lower. No dependence is asserted for shifted-inverse oracles. The prior symmetric/PSD randomized lower bounds and general deterministic results are credited rather than claimed anew.

The two results have distinct models; neither claims a new ordinary matrix multiplication exponent, a physical hardware benchmark or universal failure of all modified iterative algorithms.

## Exact reproducibility

Four independent proof parts and their standard-library Fraction/Python finite checks are linked above. Run:

    bash replay_all.sh

Each checker reproduces its exact JSON bytes. Exact tests supplement, not replace, the mathematical proof. Original checks and JSONs are preserved literally.
