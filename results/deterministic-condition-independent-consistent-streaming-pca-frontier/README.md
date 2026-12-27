# Deterministic condition-independent consistent streaming PCA at near-optimal rank and accuracy recourse

Given an insertion-only row stream of an integer or Gaussian-integer n×d matrix with entries bounded in magnitude by M, 1≤k<d and 0<ε<1/2, maintain actual rank-k orthogonal projectors P_t such that every prefix has a (1+ε) relative squared Frobenius approximation to its best rank-k fit. The deterministic one-pass algorithms attain worst-case total squared projector movement

    Σ_{t=2}^n ||P_t−P_{t−1}||_F² = O((k/ε) log(2k) log(2ndM)),

with no online condition-number or spectral-gap condition. This holds for arbitrary row arrivals, including adaptive choices respecting the bound. The finite-bit algorithm outputs exact rational implicit physical projectors and does not compute exact algebraic eigenvectors.

| Model | Storage | Quality / recourse |
| --- | --- | --- |
| [Deterministic proximal FD](deterministic-real-word/README.md) | O(d min(d,k/ε)) real words | worst-case relative quality and total recourse as displayed |
| [Deterministic finite-bit compiler](deterministic-finite-bit/README.md) | Õ(dk/ε) total working **bits**, including transient arithmetic | same worst-case quality and total recourse; actual rank-k rational projector formulas; polynomial bit time |
| [Earlier randomized monotone FD](real-word/README.md) | O(d min(d,k/ε)) real words | relative quality for every offset, expected recourse O((k/ε) log(2k) log(2d) log(2ndM)), .99 by Markov |
| [Earlier randomized finite-bit compiler](finite-bit/README.md) | Õ(dk/ε) total working bits | relative quality and recourse jointly with probability ≥.99 for fixed streams; finite random bits and polynomial bit time |

**Prior gap.** Woodruff–Zhou, *Consistent Low-Rank Approximation*, ICLR 2026 ([2603.02148](https://arxiv.org/abs/2603.02148), Theorems 1.2–1.4) reports Õ(k^{3/2}/ε²) recourse on general integer-bounded input and Õ(k/ε²) under a polynomial online condition number, with a reported lower target Ω((k/ε) log(n/k)) for the stated real-stream parameter range. These results reach that reported inverse-accuracy, linear-rank target up to logs on arbitrary bounded integer streams, improve both polynomial dependencies, remove conditioning and randomness, and provide actual finite-bit implementation. We neither re-prove nor rely on the reported matching lower. Their previous bit-space and dyadic rank-deficit reset arguments and the original Frequent Directions algorithm are credited; no first Õ(dk/ε) bit storage claim.

The main deterministic mechanism is a tail-adaptive proximal covariance update, inherited relative overlap, and a signed captured-defect telescope under literal FD shrink. The finite-bit method explicitly avoids storing high-precision top-k vectors in early ranks by maintaining an exact physical row-span cross covariance and rounding only its small complement. A rational saddle-block metric, dyadically resolved complex resolvent quadrature and deterministic frame reprojection implement the proximal optimum to the requisite accuracy. Each prefix formula refers to the banks emitted with that prefix; write-only history is excluded from working storage. These are recourse, correctness and precision results, not native update-time, throughput or ordinary MM exponent claims.

The earlier randomized arguments are retained because the finite-bit representation and exterior-potential lemmas are used by the deterministic proofs. The deterministic algorithm does not rely on random bands, random sign extraction or any probabilistic guarantee.

## Reproduction

Run `bash replay_all.sh` with Python 3 and SymPy installed (set `PYTHON` to an interpreter containing SymPy if needed). The exact finite checkers test FD and projector algebra, noncommuting integrated spectral thresholds, integer cross covariances, small-rank physical rounding, proximal updates, rational saddle/resolvent formulas, interval quadrature and exact rational output witnesses. Worst-case arithmetic and recourse bounds are established in the proofs, not inferred from measurements.
