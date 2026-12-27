# Asymptotic monotonicity for all tensor formats and complete resolution of 2 x 2 x m for Draisma-Horobet Conjecture 1.3 (TR-16)

27 December 2026. For OpenProblemsInNLA [TR-16](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/tensors-and-multilinear-algebra/TR-16/README.md) (Draisma-Horobet Conjecture 1.3: for an $n_1 \times \dots \times n_{p-1} \times m$ real Gaussian tensor $G$ with i.i.d. $N(0,1)$ entries, $p \ge 3$, $n_i \ge 2$, and $d = \sum_{i < p} (n_i - 1)$, is the expected number $a(n_1, \dots, n_{p-1}, m)$ of real critical rank-one approximations monotonically nonincreasing in $m$ for $m - 1 > d$?), this package proves two main theorems:

## Main results

1. **Theorem A (All formats $n_1 \times \dots \times n_{p-1} \times m$, purely analytic):** For every $p \ge 3$ and every $n_1, \dots, n_{p-1} \ge 2$,
   $$a(n_1, \dots, n_{p-1}, m) = L + \frac{C}{m} + \frac{C_2}{m^2} + O(m^{-3}), \qquad L = c' \mathbb{E}|\det K|,$$
   with an explicit, visibly strictly positive leading coefficient
   $$C = \frac{c'}{16} \int_{\mathbb{R}P^{d-1}} d\xi \, \mathbb{E}\!\left[(\xi^T A_0 \xi)^4 (\det K|_{\xi^\perp})^2 \delta(K\xi)\right] > 0,$$
   where $K = H - \lambda I + A_0$ ($H \sim \mathrm{GOE}_d$, $\lambda \sim N(0,2)$, and cross-block Gaussian $A_0$ independent) and $c' = 2^{-d/2} \prod_{i<p} \sqrt{\pi}/\Gamma(n_i/2)$. Consequently $a(\dots, m-1) - a(\dots, m) = C/m^2 + O(m^{-3})$, so Conjecture 1.3 holds strictly for every tensor format for all sufficiently large $m \ge m_0(n_1, \dots, n_{p-1})$. Proved via an $L^1$ Wishart-to-GOE expansion, a distributional fold lemma on the critical incidence manifold, Wick calculus, a divergence-free rotation identity on $\mathbb{R}P^{d-1}$, and the universal third-order differential identity $\mathrm{Cub}(\det^2) = 0$. For $2 \times 2 \times m$, $C(2,2) = 0.134933829203\dots$.
2. **Theorem B (Complete resolution of $2 \times 2 \times m$ for every $m \ge 4$, computer-assisted):** For every integer $m \ge 4$,
   $$a(2, 2, m) < a(2, 2, m-1),$$
   resolving Conjecture 1.3 strictly across the entire $2 \times 2 \times m$ family (closing all finite values below the prior $m \ge 3 \cdot 10^{103} + 3$ threshold). Proved via an exact two-step difference formula $D(M) = a_M - a_{M+2} = K(M) I(M)$ derived by Wishart Laplace transforms, homogeneous distribution theory on the quadratic cone, Stein integration by parts, and kernel coordinates, reducing $a_M > a_{M+1}$ to $D(M) > D(M+1)$ for all integers $M \ge 2$, which is certified by outward-rounded IEEE-754 interval arithmetic on 10-point tensor Gauss-Legendre quadrature with Bernstein-ellipse analyticity bounds for $2 \le M < 100$ and a uniform $\varepsilon$-derivative bound on the regular rescaled integrand $F(\varepsilon; s, \tau)$ for all $M \ge 100$.

## Reproduction

- [Complete proof of Theorems A and B, Lemmas 2.1-7.2, and verification scope](PROOF.md)
- Exact checks: run `bash replay.sh` to verify `SHA256SUMS` and compare `python3 -IB verify.py` byte-for-byte against `verified.txt` (~50 s on 4 cores; exact rational algebra checks A1-A4 and B1-B7, 12-digit independent cross-checks D for $(2,2)$ and $(2,3)$, and outward-rounded interval certificates C1 for $2 \le M < 100$ and C2 for all $M \ge 100$; refuses `-O` and `-OO`).

Scope and limits: For formats other than $2 \times 2 \times m$, Theorem A gives no explicit $m_0$, so the finite range $d + 1 < m < m_0$ remains open; Conjecture 1.3 in full generality across all formats and all finite $m$ remains open.
