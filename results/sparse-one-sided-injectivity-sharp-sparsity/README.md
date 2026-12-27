# Sharp sparsity for one-sided subspace injectivity

27 December 2026. **Classical numerical linear algebra.** Two independent lower-bound proofs for sparse oblivious subspace injection. The main theorem closes the complete logarithmic gap left by Beretta–Bombari–Glasgow–Meyer–Shin–Woodruff, [Optimal Injectivity of the SparseStack, arXiv:2611.12867v1](https://arxiv.org/html/2611.12867v1), Theorems 1.1 and 1.3, rather than only the gap for a particular hash distribution.

## Main result: the whole isotropic overlap class

At linear embedding dimension \(r\le k\le Kr\), fixed minimum squared singular value target \(\alpha\in(0,1)\), and the overlap assumption of the cited Theorem 1.3, the necessary and sufficient sparsity order is now

    Theta(sqrt(log r)),

where sufficiency uses their iid SparseStack upper bound at a sufficiently large constant embedding ratio. The prior lower was \(\Omega(\sqrt{\log r/\log\log r})\). This lower applies to arbitrary isotropic distributions, nonuniform real/complex entries, and all correlations subject to the given global overlap condition. In fact it permits smaller ambient dimension and weaker overlap: for row sparsity \(s\), it suffices to have \(n\ge C_{K,\alpha}r(s+1)^2\) and overlap parameter \(\eta(s+1)^2\le c_{K,\alpha}\), so the conclusion at the threshold holds for \(n\ge C' r\log r\), \(\eta\le c'/\log r\). The global overlap parameter means the number of row pairs sharing two or more support coordinates is at most \(\eta n^2/k\), with probability at least 9/10. The proof uses the earlier weighted star cancellation idea, C4-free preprocessing, virtual-support partition and averaging reduction; the new log-rank deficit integral and conditionally averaged exact physical residual remove the fixed-tree capture penalty. Different branches are even allowed to have colliding outer coordinates.

- [Full proof, exact scope and primary comparators](general-overlap/README.md).
- [Exact base and residual verifiers](general-overlap/verify.py), [residual verifier](general-overlap/verify_residual.py), [base evidence](general-overlap/verified.json), [residual evidence](general-overlap/residual.json).

## Additional result: iid SparseStack, precision and confidence

For the actual independent one-hot-per-block distribution (column sparsity \(s\), row-block width \(b\), sketch dimension \(k=sb\)), on any fixed coordinate \(r\)-subspace and \(n\ge r\), we prove the square-root-log constant threshold without the ambient and overlap assumption. We also obtain a precision/confidence lower: at \(r\le k\le Kr/\varepsilon^2\), \(r^{-a}\le\varepsilon\le1/8\) for fixed \(a<1/2\), and \(s\le A\sqrt{\log r}/\varepsilon\),

    Pr[sigma_min(S)^2 < 1-eps] >= c_K min(1, r exp(-C_K eps^2 s^2)).

In particular, failure tends to one if \(s\) is a sufficiently small multiple of \(\sqrt{\log r}/\varepsilon\); achieving polynomial confidence \(r^{-B}\le\delta\le1/20\) requires \(s\ge c\sqrt{\log(r/\delta)}/\varepsilon\). These are lower bounds only; a matching near-isometric upper, and the sharp threshold constant, remain open. The proof uses optimized partial cancellation and uniform conditional cleaning without subtracting a bad event from a rare root success. It credits the earlier full-cancellation star and Holden's September 2026 TR-08 uniform-support reservoir lower argument, whose support distribution differs from independent blocks. The general overlap proof above does not rely on this additional result.

- [Full iid proof, exact scope and prior](iid-sparsestack/README.md).
- [Exact iid verifier](iid-sparsestack/verify.py), [evidence](iid-sparsestack/verified.json).

Run `bash replay_all.sh` to verify every frozen file hash and reproduce the rational fixture streams byte for byte. The analytic proofs, not finite experimental extrapolation, establish the asymptotic claims. These results do not prove a lower bound for arbitrary sparse sketches without the overlap condition, do not improve the ordinary matrix multiplication exponent, and make no hardware benchmark claim.
