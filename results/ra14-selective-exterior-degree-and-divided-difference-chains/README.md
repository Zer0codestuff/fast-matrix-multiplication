# Selective Exterior-Degree Lower Bounds and Divided-Difference Chains for RA-14

Partial results and exact structural separations for **OpenProblemsInNLA RA-14** (optimal matrix-vector query complexity of spectral rank-`k` low-rank approximation).

## Headline Results (`PROOF.md`)

Let `N = min(m, n)`, `1 <= k < N`, `0 < eps < 1/2`, `s = sqrt(eps)`, `X = N/k`, `L = log(e X)`, `y = X s`, `F = (k/s) log(1 + y)`, and `U = min(N, k L / s)`.

1. **Theorem 2 (Selective-Product Exterior-Degree Lower Bound):** Counting an innovation on a symmetric input whenever a query lies outside the span of prior queries and replies, for any `h >= 0` and `B = h + k`, if `q < e^{-1200} min{N / B, k L / s}` (with `e^{-1200}` improved to `10^{-6}` for `X >= e^{1000}, B <= X^{0.01}`), there is a symmetric input law on which `P(success and <= h innovations) <= 1/4`. The exterior-degree multilinearity lemma (`deg det(G_* P(z) Y_*^{-1}) <= q` rather than `k q`) saves a full factor of `k` in the exponent over single-vector degree tests, yielding `Omega(N/k)` in regimes where unrestricted `F` is `O(N log(kL) / (kL))` and prior degree-`q` innovation bounds are at most `O(N/k^2)`.
2. **Theorem 4 (One-Chain Divided-Difference Multiplexer on Finite Spectra):** Given a bound `D` on the number of distinct eigenvalues of the smaller normal matrix `M`, an exact-arithmetic algorithm achieves success probability `>= 0.99` in at most `min{N, 10^4 (D + k log(100 k))}` queries (and at most `10(D + k)` when sorted multiplicities are known or the largest singular value has multiplicity `>= k`), multiplexing `R_0` independent spectral probes into a single Krylov chain via scaled divided-difference perturbations `eta^i partial_{mu, i} p`.
3. **Theorem 5 (Same-Promise Factor-`k` Separation and Innovation Characterization):** On matrices with `N >= 2k`, `<= D` distinct squared singular values on the smaller side, and largest singular value of multiplicity `>= k`:
   - Optimal fully charged block cost is `Theta(min{U, k D})`.
   - For `s <= k / D`, unrestricted cost is `Theta(D + k)` (using at most `4k + 2` innovations on symmetric inputs). At `N = k^3, D = k^2, eps = k^{-4}`, this gives an exact factor-`k` separation (`Theta(k^2)` vs `Theta(k^3)`) on the exact same promise class.
   - For `X >= e^{1000}`, `1025 k <= X^{0.01}`, and `D <= N / (1025 k)`, optimal cost with at most `1024 k` innovations is `Theta(k + min{D, k L / s})` for every `s`.
4. **Theorems 1 and 3 (Streamlined Explicit Proofs of Prior Rates):** Self-contained explicit-constant proofs of the unrestricted `[max(k, e^{-1100} F), min(N, 10^5 U)]` bracket (crediting Holden v5) and the `Theta(U)` fully charged block rate (crediting Holden v6), introducing a polar-factorization Gaussian integration-by-parts proof of the Wishart posterior bound and an elementary least-singular-value lower bound.

## Verification and Replay

```sh
bash replay.sh
```

`replay.sh` checks `SHA256SUMS`, confirms `python3 -IBO verify.py` and `python3 -IBOO verify.py` both exit with code `2`, runs `python3 -IB verify.py` (10,576 deterministic pure-stdlib checks across 69 groups), and verifies byte-identical output against `verified.txt`.
