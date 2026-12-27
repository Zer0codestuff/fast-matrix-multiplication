# Two-scale Krylov filters and adaptive obstructions for Schatten-to-spectral low-rank query complexity (RA-15)

27 December 2026. For OpenProblemsInNLA [RA-15](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/randomized-and-low-rank-approximation/RA-15/README.md) (exact two-sided matrix-vector query complexity $q_p(n, \varepsilon)$ to find a unit vector $v \in \mathbb{R}^n$ with $\|A(I - v v^T)\|_{\mathcal{S}_p} \le (1 + \varepsilon) \min_{\|u\|_2=1} \|A(I - u u^T)\|_{\mathcal{S}_p}$ with probability at least $99/100$ for every $A \in \mathbb{R}^{n \times n}$, simultaneously over all $n \ge 2$, $1 \le p \le \infty$, and $0 < \varepsilon < 1/2$), define $L = 1 + \log n$, $a = \max(1, (p\varepsilon)^{-1/3})$, $H = 1 + \log a$, $B = \min(\sqrt{p} a, \varepsilon^{-1/2})$, $F = B H^{2/3}$, and $D = \min(p, \sqrt{p L}, L/\sqrt{\varepsilon})$ (with $B = F = \varepsilon^{-1/2}$, $D = L/\sqrt{\varepsilon}$ at $p = \infty$).

## Main results

1. **Theorem A (Unrestricted adaptive query complexity, universal constants down to $p = 1$, 99% confidence across all $0 < \varepsilon < 1/2$):** With universal constants $c = e^{-300}$ and $C = 10^7$,
   $$c \max\{\min(n, B), \min(\sqrt{n}, D)\} \le q_p(n, \varepsilon) \le C \min\{n, \max(F, D)\}.$$
   - Resolves the uniform-constant gap below $p = 2$, the 99%-confidence requirement, and the full accuracy range $0 < \varepsilon < 1/2$ left open after Zhang et al. (arXiv:2609.35840v2), reducing the $1 \le p \le 2$ bounds uniformly to $\Omega(\min(n, \varepsilon^{-1/3})) \le q_p \le O(\min(n, \varepsilon^{-1/3}(1 + \log(1/\varepsilon))^{2/3}))$.
   - Gives an exact constant-factor characterization whenever $n \le B$ or $F \le D \le \sqrt{n}$, capturing the full logarithmic transition $p \to \sqrt{p L} \to L/\sqrt{\varepsilon}$ (and matching the exact $\Theta(L/\sqrt{\varepsilon})$ spectral endpoint whenever $n \varepsilon \ge L^2$).
2. **Theorem K (Complete constant-factor resolution for single-start Krylov algorithms):** For any single-start Krylov algorithm (returning a vector in the alternating Krylov span on symmetric inputs, even with omniscient linear combinations for the lower bound), the exact 99%-confidence complexity is
   $$q_p^{\text{1-start}}(n, \varepsilon) = \Theta\!\left(\min\left\{n, \max(F, D)\right\}\right)$$
   with universal constants across all $n \ge 2$, $1 \le p \le \infty$, and $0 < \varepsilon < 1/2$, proving that the extra $H^{2/3} = (1 + \frac{1}{3}\log^+(1/(p\varepsilon)))^{2/3}$ logarithmic factor is sharp in the single-start model.
3. **Techniques:** Combines a two-scale dyadic Chebyshev-Fejer-root filter (separating the dimension-dependent envelope $E$ of degree $O(\min(p, \sqrt{pL}))$ from the dimension-free polynomial cutoff $C_{m, t, h} V J_M^K$ of degree $O(F)$), an elementary finite-dimensional Wishart/Schur-complement adaptive lower bound at scale $\min(n, B)$ valid uniformly down to $p = 1$, and a weighted Chebyshev-node Lagrange interpolation test lifted to arbitrary adaptive algorithms via Haar-orthogonal coupling (`s = q + 1`) and to single-start Krylov (`s = 1`).

## Reproduction

- [Complete proof of Theorems A and K](PROOF.md)
- Exact checks: run `bash replay.sh` to verify `SHA256SUMS` and compare `python3 -IB verify.py` byte-for-byte against `verified.txt` (`39,529` deterministic stdlib checks across `37` groups covering rational Chebyshev/Fejer/interpolation identities, pinching and interlacing, envelope/filter degree and suppression bounds, adaptive Cholesky/isometry/transcript replays, Wishart edge-law and secular tests, and all regime transitions; refuses `-O` and `-OO`).

Scope and limits: this is a partial resolution of the unrestricted RA-15 oracle problem (and a complete constant-factor resolution in the single-start Krylov model). For unrestricted adaptive algorithms, a logarithmic gap of up to $H^{2/3}$ remains when $p \varepsilon < 1$ and $F > D$, and the exact unrestricted saturation threshold between $\sqrt{n}$ and $n$ when $B < n$ and $\sqrt{n} < D$ remains open.
