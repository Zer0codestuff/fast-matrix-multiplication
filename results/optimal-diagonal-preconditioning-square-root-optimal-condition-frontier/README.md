# Optimal diagonal preconditioning at square-root optimal condition cost

For every real symmetric or complex Hermitian positive definite matrix K, define

    kappa_* = min_{D>0 diagonal} cond_2(D K D).

Here D is a positive diagonal congruence, not an arbitrary preconditioner. The optimum is attained. Two proofs give unconditional algorithms that return a positive diagonal D satisfying

    cond_2(D K D) <= (1+eps) kappa_*

with probability at least 1-delta, without knowing kappa_* in advance.

| Input model | Expected work and work with probability at least 1-delta |
| --- | --- |
| [Exact-real matrix-vector access and diagonal](real-arithmetic/README.md) | T_mv(K) sqrt(kappa_*) poly(1/eps, log(2n kappa_*/(eps delta))) |
| [Explicit sparse rational or Gaussian-rational input, ordinary bit arithmetic](finite-word/README.md) | Õ(nnz(K) [B + sqrt(kappa_*) poly(1/eps, log(2n kappa_*/(eps delta)))]) |

The assumptions are 0<eps<=1/2, 0<delta<1, and T_mv(K)>=n. In the second row, B bounds the bit lengths of given numerators and positive denominators; parse the explicit accuracy and confidence parameters as well. See the finite-word proof for the precise suppressed factors and a conservative schoolbook-arithmetic bound. Normalized intermediate words need not scale with the unscaled condition number.

**Prior gap.** Jambulapati, Li, Musco, Shiragur, Sidford and Tian, [Structured Semidefinite Programming for Recovering Structured Preconditioners](https://arxiv.org/pdf/2310.18265), NeurIPS 2023, obtained an unconditional outer-scaling algorithm with condition-factor exponent 3/2 and explicitly asked in §1.3 for exponent 1/2. Their Theorem 16 gave this bound conditional on a general mixed positive SDP solver. The two proofs here resolve the outer-scaling question directly, using a log-coordinate objective and certified approximate gradients, without that solver assumption. For fixed preconditioner accuracy, the preconditioning computation now has the same square-root optimal-condition dependence as the subsequent preconditioned CG iteration (up to polylogarithmic factors).

The proof uses dimension-independent curvature of a two-sided Schatten-log approximation to the spectral condition, accurate diagonal estimates of positive and inverse powers, a monotone bounded log-box optimization, a shift homotopy, and a final condition certificate valid even for bad optimum guesses. The companion implements the same steps on ordinary bounded binary grids, including the inverse-polynomial recurrence and the out-of-band spectral rejection test.

Relevant preceding work and precise distinctions are listed in the [arithmetic proof](real-arithmetic/README.md#0-direct-prior-and-significance). These include the general geodesic convexity result and practical low-dimensional SDP/column-generation methods. This is a general diagonal **outer** scaling result, not an inner-scaling, arbitrary two-sided scaling or general mixed-SDP solver theorem. It does not change ordinary matrix multiplication's exponent and is not a measured runtime or hardware result.

## Reproduction

Run `bash replay_all.sh` (Python 3 standard library). The two exact rational and Gaussian-rational fixtures reproduce byte-identical JSON, including literal noncommuting Hessian derivatives, physical diagonal-power and inverse-polynomial controls, condition-test witnesses, and actual rounded recurrence and normalization cells. The arithmetic proof has 9,761 exact controls and the finite-word proof has 59,734. The fixtures test the specified identities and finite precision guards; the asymptotic and probability statements are established in the proofs rather than inferred from experiments.
