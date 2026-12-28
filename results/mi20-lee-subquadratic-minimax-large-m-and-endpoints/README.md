# Exact Limiting Behavior and Minimax Bounds for the Subquadratic Lee Constants (MI-20)

Exact limiting laws, minimax characterization, and strict all-parameter bounds for **OpenProblemsInNLA MI-20** (sharp subquadratic Lee constants `C_p(m)` for `m >= 2` and `1 < p < 2`).

## Headline Results (`PROOF.md`)

Let `e = p - 1`, `q = p / (2 - p)`, `u = 1 - 1/p`, `r = p(p - 1)/(2 - p)`.

1. **Theorem A (Exact Minimax Characterization):** For every fixed positive semidefinite tuple `(X_1, ..., X_m)` (not all zero),
   `max_{U_k unitary} || sum U_k X_k ||_p^2 = inf_{V_k > 0} || sum V_k ||_q * sum Tr(X_k^2 V_k^{-1})`,
   via Schatten duality and Sion's minimax theorem. Setting `V_k = X_k^{2-p}` yields `|| sum A_k ||_p^2 <= (sum Tr |A_k|^p) || sum |A_k|^{2-p} ||_{p/(2-p)}`.
2. **Theorem B and Corollary (Subquadratic Near-`p = 1` Bounds and Strict All-`(m, p)` Improvement):**
   - For `1 < p <= 31/25`: `C_p(m) <= exp( (1 + r/6) (sqrt(m) - 1) (p - 1)^2 / (2 - p) )`, and for `1 < p <= 6/5`: `C_p(m) <= exp( (5/8) (p - 1)^2 [ m^r (log m + 3)^2 + 1 ] )`.
   - For every `m >= 2` and every `1 < p < 2`: `C_p(m) <= ((1 + sqrt(m))/2)^{1 - 1/p} * exp( -2 b^2 u (1 - 2u) / (7 (log m + 3)^2) )` where `b = log((1 + sqrt(m))/2)`, strictly improving three-lines interpolation everywhere.
3. **Theorem C (Exact Large-`m` Asymptotic Constant):** Answers Open Problem 2 of Zenodo 24237738 (Nov 15, 2026) with explicit two-sided bounds for every `m >= 2` and `1 < p < 2`:
   `2^{-1/p} (m - 1)^{(p-1)/(2p)} <= C_p(m)` and `C_p(m)^p <= (1/2) m^{(p-1)/2} [ 1 + 2(1 + p) m^{-(p-1)^2 / (2(2p-1))} ]`,
   establishing `lim_{m -> infinity} C_p(m) / m^{(p-1)/(2p)} = 2^{-1/p}` and asymptotic optimality of rank-one summands.
4. **Theorem D (Exact Left Derivative at `p = 2-`):** For every `m >= 2`,
   `(d/dp) log C_p(m) |_{p = 2-} = (1/4) log(2 sqrt(m)(1 + sqrt(m))) - ((1 + sqrt(m)) / (4 sqrt(m))) log(1 + sqrt(m))`,
   matching Qiu's right derivative (so `p -> C_p(m)` is differentiable at `p = 2`), proved via exact `p = 2` equality structure and Raynaud's ultraproduct theorem in Haagerup `L_p` spaces.
5. **Theorem E (Exact Second-Order Quantum Fisher Information Law at `p = 1+`):** Proves zero first-order slope and
   `lim_{p -> 1+} (C_p(m) - 1) / (p - 1)^2 = kappa(m) = sup (1/8) sum_k F(X_k, log rho)`
   via uniform dimension-free `L_4` truncation of the optimal logarithmic derivative using strip Fourier-Schur multipliers on `S_4`, with `(1/2) max_{x > 1} (m - 1) x log^2(x) / (x + m - 1)^2 <= kappa(m) <= min(sqrt(m) - 1, (log m)^2/8 + (log m)/e + 4/e^2)` (so `kappa(m) ~ (log m)^2 / 8`), plus exact rational/interval certificates `kappa(2) > 0.22588 > 0.2200` (rank-1 bound) and `kappa(3) > 0.3824 > 0.3815` (rank-1 bound), proving rank-one summands are strictly suboptimal even at leading order near `p = 1`.

## Verification and Replay

```sh
bash replay.sh
```

`replay.sh` checks `SHA256SUMS`, confirms `python3 -IBO verify.py` and `python3 -IBOO verify.py` both exit with code `2`, runs `python3 -IB verify.py` (2,119 assertions combining exact rational and 160-bit outward-rounded interval arithmetic plus floating sanity tests), and verifies byte-identical output against `verified.txt`.
