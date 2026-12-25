# Faster entrywise inversion of general fixed-point directed diagonally dominant matrices

This result addresses the dense inversion direction explicitly raised in Section 7 of [Ghadiri, Nguyen and Yang, SODA 2026](https://arxiv.org/html/2504.19054v2). For an invertible, row-diagonally-dominant L-matrix (RDDL) given on an ordinary common fixed-point dyadic grid, a randomized algorithm computes all inverse entries with simultaneous relative accuracy, no numerical condition factor, and exact zero support. On the success event the output is entrywise downward: `(1-epsilon) A^-1 <= X <= A^-1`. On any completed run there are no false positives in true inverse zero locations. Failure and numerical aborts are explicitly part of the Monte Carlo guarantee.

For arbitrary fixed positive exponent slack, and polynomial factors in encoded ordinary word width and logarithms of accuracy/confidence:

| Admitted arithmetic basis | Dense bit-work exponent |
| --- | ---: |
| Previously published SODA 2026 dense algorithm | `omega + 1/2` (about `2.871339` on the 2025 square basis) |
| This algorithm, using only the published 2025 rectangular rank bounds | `2.527500 + slack` |
| This algorithm, conditional on the named late-2026 rectangular rank bound | `2.500000 + slack` |

The unconditional numerical argument uses the published rational-field matrix multiplication shapes from [Alman et al., SODA 2025, Table 1](https://arxiv.org/html/2404.16349v2). The further `2.5` exponent explicitly uses the independently stated late-2026 shape upper bound `omega_Q(1,p,1) <= 1+p+1/(4p)` for `1/2 <= p <= 1`; this is an admitted arithmetic premise, not a new matrix multiplication exponent. The comparison is for polylogarithmic input word widths and accuracy/confidence factors in exponent sense. For sparse input, the prior specialized sparse algorithm can remain preferable. No general arbitrary-exponent floating-point RDDL inversion or APSP improvement is asserted.

The new argument uses **short-support directed Wilson trace forests**, including a conditioned numerator forest for arbitrarily rare positive inverse entries. This permits positive low-ordinary-grid approximations of successive Schur graphs, not just individual inverse entries. A multilevel expansion keeps each product at its own local bit width. The proof does not simulate long random walks, extract exact long rational inverse rows, or use Smith form.

- [PROOF.md](PROOF.md): complete theorem, correctness, width and exponent ledger, direct primary attributions and scope.
- `verify.py` and `verified.json`: exact rational finite proof controls, unchanged from the audited source.
- `bash replay.sh`: checks SHA-256 manifest, reruns the verifier and compares exact output byte-for-byte.

These are a mathematical result and exact finite sanity checks, not a hardware benchmark, production implementation, new ordinary MM exponent, directed sparse near-input-size solver, or arbitrary-floating-range inversion result.
