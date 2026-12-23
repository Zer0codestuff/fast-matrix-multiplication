# Addition lower bounds for exact matrix multiplication

The self-contained proof in PAPER.md has two different operation models. Part I permits arbitrary formal rational intermediate functions, multiplication and division free, and proves the finite all-field bound 4n²−10n+6 for ordinary dense matrix multiplication. It credits the known real additive-only exponent equivalence and logarithmic jet method; the finite paired-Hessian numerical lower and explicit all-field transfer are stated without a first-ever claim. Part II separately proves a stronger rank-dependent bound in homogeneous quadratic/bilinear circuits. Part III combines the unrestricted addition bound with cited multiplicative lower bounds. No new numerical matrix multiplication exponent claim is made. The recent 9/4 preprint is not an assumption.

## Reproduce the exact regression checks

The package requires only Python 3's standard library. Run:

    shasum -c SHA256SUMS
    sh replay.sh

The four deterministic verifiers reproduce the included JSON receipts:

- **Euler logarithmic Hessian:** 50 gate fixtures over F2, F4, F3, F5, F7; 3,884 accepted operations, 1,116 point-zero rejections; 22 square and 27 rectangular covariance/Koszul projection fixtures, 133,296 square and 25,496 rectangular ordered coefficient checks; 250 general bilinear-form mixed transfers, 3,000 coefficient checks. Zero-point rejections merely avoid undefined finite evaluations; the symbolic proof allows arbitrary poles.
- **Cycle cuts:** 159 actual homogeneous MM/polynomial/cyclic graph fixtures over F2/F3/F5, including nested Strassen, dependent product sources, shared mixed additions and quadratic mixed operands. The 9,555 nonzero boundary pairing coefficient visits cancel exactly; both cut maps have the expected ranks.
- **Monic quotient:** 427 monic quotient rings over F2/F3/F5, with 11,302 nonzero covectors in the claimed literal coordinate subspace, including repeated-root and noncyclic monic polynomials.
- **Taylor jets:** 144 unrestricted Taylor graph fixtures over F2/F3/F5, including nonhomogeneous high-degree cancellations, divisions regular at origin, constant-numerator reciprocals and divisions with poles at origin evaluated at a regular point. Quadratic sources and the corresponding first-jet identities are checked exactly.

All replays use deterministic finite-field arithmetic; they are regression checks, not independent mathematical proofs. The proof is characteristic-independent. No external files, services, dependencies or rank tapes are needed. SHA256SUMS pins exactly the manuscript, README, replay driver, four scripts and four receipts.
