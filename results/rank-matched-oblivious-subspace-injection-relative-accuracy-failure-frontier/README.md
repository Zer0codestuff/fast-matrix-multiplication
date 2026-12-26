# Complete rank-matched oblivious-subspace-injection relative-accuracy frontier

26 December 2026.

Two exact-real theorems address the remaining small-failure questions after [Simons Workshop Problems 5.1 and 5.2, arXiv:2602.05394v3 §5.1](https://arxiv.org/html/2602.05394v3). They concern the original sketch-and-solve and randomized SVD/rangefinder algorithms, not an ordinary matrix multiplication exponent, a numerical-precision implementation, a sparse embedding construction, or a hardware speed claim.

**Positive result without an augmented injection hypothesis.** The [first proof](rank-matched-accuracy-and-svd-obstruction/README.md) shows that the original rank-r oblivious subspace injection (OSI), with injectivity 1−ε and failure δ, suffices for squared relative error 1+t with failure at most δ+C(ε+δ)/t for arbitrary multi-RHS least squares and for randomized rangefinding, including the best rank-r approximation within that sampled range. A dimension-free expected minimum-eigenvalue-deficiency lemma transfers the rank-r condition to an extra-dimensional compression by averaging fixed hyperplanes. No union on the tail rank, upper embedding assumption, or extra-dimensional injection assumption is required. With δ=O(ε), relative 1+O(ε) error is achieved at any specified constant success probability.

**Exact dimension-resolved LS tail.** The [second proof](dimension-resolved-sharp-least-squares-tail/README.md) strengthens this upper for both algorithms, and proves matching LS lower bounds at EVERY prescribed r, for δ≤ε and 0<t≤1. The sharp worst-case failure probability for squared relative error above 1+t is

    Θ(min(1, ε min(1/t, √(r/t)))).

The exact global-injection (δ=0) sketch lower uses a single RHS. Even a vanishingly small OSI failure therefore does not guarantee O(ε) output failure at 1+O(ε) error; at growing r the actual output failure can be bounded below by a positive constant. The rangefinder upper also improves as a function of r; no matching all-r SVD lower is claimed.

**Actual compressed SVD high-success obstruction.** The first proof independently constructs a rank-r OSI with arbitrarily small *positive* failure (even exp(−c/√ε)) for which the full, untruncated sampled range has relative error exceeding 1+Cε on probability Ω_C(√ε), for any fixed C, in explicit polynomial dimensions. The lower is not an artifact of rank-truncating the sampled output. Exactly zero OSI failure makes rangefinding exact, so zero and arbitrarily small positive failure have genuinely different behavior.

The latest [Townsend–Wang, arXiv:2604.10215v2](https://arxiv.org/html/2604.10215v2) already supplies original OSI counterexamples, including rank-one LS and SVD at constant failure, and positive Schur-complement estimates with augmented-space injection. We explicitly credit those results and the rank-one threshold consequence of their tunable example. The new contributions are the same-rank positive theorem, sharp dimension-dependent LS interpolation, and the compressed randomized-SVD high-success counterexample. None of these assert a barrier to modified algorithms that repeat, verify or aggregate sketches.

## Exact reproduction

Run bash replay_all.sh. Both independent rational fixtures and their outputs are preserved literally, including 9,927 and 5,292 finite algebraic controls. They exercise rational projected Rayleigh identities, exact Gram positivity/isotropy, actual normal-equation and rangefinder projector calculations, rank-dependent scalar probabilities, and literal Rademacher moments. They supplement the analytical theorems; finite fixtures are not estimates of asymptotic Haar tails or hardware performance.
