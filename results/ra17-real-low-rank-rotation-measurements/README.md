# One fewer real measurement for low-rank recovery via conjugate-linear rotation (RA-17)

27 December 2026. For OpenProblemsInNLA [RA-17](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/randomized-and-low-rank-approximation/RA-17/README.md) (exact minimum number $\mu_{\mathbb{R}}(d, r)$ of real linear measurements injective on $\mathcal{M}_{d, r}(\mathbb{R}) = \{X \in \mathbb{R}^{d \times d} : \operatorname{rank} X \le r\}$, where $m_0 = 4 r (d - r)$ is the complex generic count), this package resolves both headline open cases $\mu_{\mathbb{R}}(6, 1)$ and $\mu_{\mathbb{R}}(10, 1)$, beats $4 d - 4$ for every even $d \ge 4$, and establishes infinite rank-$1$ and higher-rank exact families:

## Main results

1. **Theorem A (All even rank-$1$ upper bound and infinite exact family):** For every even $d \ge 4$,
   $$\mu_{\mathbb{R}}(d, 1) \le 4 d - 5,$$
   with exact equality $\mu_{\mathbb{R}}(2^j + 2, 1) = 4(2^j + 2) - 5$ for every $j \ge 1$. In particular, this settles both open cases highlighted by Holden (13 Sept 2026):
   $$\mu_{\mathbb{R}}(6, 1) = 19, \qquad \mu_{\mathbb{R}}(10, 1) = 35.$$
2. **Explicit $6 \times 6$ integer certificate (§2):** Exhibits an explicit $17$-dimensional integer basis of real $6 \times 6$ matrices $X(z) = P z + Q \bar z$ on $\mathbb{C}^3$ with $P = H + i t I$ (traceless Hermitian $H$) and $Q = \operatorname{diag}(z) + s(I + \mathbf{1}\mathbf{1}^T) + (1 + i)[z]_\times$ (Frobenius Gram determinant $287079137280000$), with a self-contained elementary proof that every nonzero matrix in the span has real rank at least $3$.
3. **Rotation Lemma and deterministic rational formula (§3-§5):** Writing $X(z) = P z + Q \bar z$ with real-linear $P = A(x)$ of dimension $a = 2 c^2 + 1$ and complex-linear $Q = B(y)$ of complex dimension $b = c^2$ ($c = n - r$), scalar phase conjugation $e^{-i\theta} X(e^{i\theta} z) = P z + e^{-2i\theta} Q \bar z$ rotates $Q$ inside the complex-linear family $B$, eliminating one extra real parameter in every rank-$\le 2r$ incidence chart (parameter count $N - 1 < N$). Combined with anti-diagonal finite-difference pure seeds, complex Clifford lifts, and a base-$(L+1)$ rational-root-theorem perturbation, this yields a deterministic rational kernel of dimension $4 c^2 + 1$ (hence $\mu_{\mathbb{R}}(2n, r) \le m_0 - 1$).
4. **Theorem B (Infinite higher-rank exact family):** For integers $c \ge 1, u \ge 0$ ($u$ even if $c = 1$), $r = 1 + 2^{c^2} u$, $n = r + c$, $d = 2n$, and binary popcount $h = p(c)$,
   $$m_0 - 2 h + (h \bmod 2) \le \mu_{\mathbb{R}}(d, r) \le m_0 - 1.$$
   Whenever $c = 2^k$ is a power of two, equality holds at $\mu_{\mathbb{R}}(d, r) = m_0 - 1$ for arbitrarily large ranks $r$ (e.g. $\mu_{\mathbb{R}}(38, 17) = 1427$, minimum nonzero kernel rank $\ge 35$). Section 6 includes a self-contained derivation of the spin-c index / Hankel determinant / $2$-adic valuation obstruction matching Holden's archived follow-up.

## Reproduction

- [Complete proof of Theorems A and B, the $6 \times 6$ integer certificate, deterministic rational construction, and spin-c index derivation](PROOF.md)
- Exact checks: run `bash replay.sh` to verify `SHA256SUMS` and compare `python3 -IB verify.py` byte-for-byte against `verified.txt` (exact integer/rational polynomial checks of the $17$-dim $6 \times 6$ integer pencil, Gram determinant, common-line and skew Schur-complement identities, real and complex Clifford algebras, finite-difference moment filters and inverses, symbolic mixed-chart reconstructions, mod-$2$ Stiefel-Whitney classes, direct torus localization matching Hankel determinants and closed-form $2$-adic valuations across $2 \le n \le 20$ and $j \le 64$; refuses `-O` and `-OO`).

Scope and limits: does not classify $\mu_{\mathbb{R}}(d, r)$ for all $(d, r)$; odd-dimension rank-$1$ improvements, general $(d, r)$ outside Theorem B, and corank-one cases such as $(32, 15)$ and $(64, 31)$ remain open.
