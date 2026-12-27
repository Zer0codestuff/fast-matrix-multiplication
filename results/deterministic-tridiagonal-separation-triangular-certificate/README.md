# Deterministic diagonal separation for Hermitian tridiagonal matrices via a triangular two-particle certificate

27 December 2026. For every $n \ge 2$, every Hermitian tridiagonal matrix $A \in \mathbb{C}^{n \times n}$ with $\|A\|_2 \le 1$, and every $\delta > 0$, we give a deterministic algorithm returning a real dyadic diagonal matrix $E$ with $0 \le E \le \frac{1}{2} I$ such that

$$
\operatorname{gap}(A + \delta E) > \frac{\delta}{256 n^4}.
$$

This addresses [Simons Workshop 2026 Problem 3.2](https://arxiv.org/pdf/2602.05394#page=23) (deterministic Minami perturbation). [Zhu and Nie (November 2026, arXiv:2611.21055)](https://arxiv.org/abs/2611.21055) already resolved the original existence and algorithmic question using the same fixed diagonal ramp $X = \operatorname{diag}(1, \ldots, n)$ and convex weighted eigenvalue sum, obtaining a gap of $2^{-34} \delta^2 n^{-12}$ for $0 < \delta < 1/2$. Here we improve the quantitative guarantee to be **linear in $\delta$** and **$n^{-4}$** (an improvement of order $\delta^{-1} n^8$ and $2^{26}$ in constants, valid for all $\delta > 0$) and give explicit fixed-point implementations at logarithmic precision:

- **Two-particle triangular certificate (§1):** For $K_H Z = H Z - Z H^T$ and $F(H) = \|K_H\|_* = 2\sum_{j=1}^n (2j-n-1)\lambda_j(H)$, restricting the antisymmetric pair $W = u v^T - v u^T$ of two eigenvectors at distance $g$ to its strictly upper triangular part $z$ yields $\|z\|_F = 1$, $\langle z, K_X z\rangle \le -1$, and $\|K_H z\|_F \le g$ without any lower bound on off-diagonal entries or eigenvector weights (Lemma 1). Trace-norm pinching then gives the exact finite-difference lower bound $F(H+hX)+F(H-hX)-2F(H) \ge 2h - 4g$ (Lemma 2).
- **Near-linear fixed-point complexity (§2-§4):** With $L = 1 + \lceil\log_2(n\max(1, 1/\delta))\rceil$, a discrete slope search needs $O(\log n)$ evaluations of $F$. A short rounded Sturm oracle uses $O(n^2 L \log n)$ operations in $O(L)$-bit words; a balanced arrowhead divide-and-conquer oracle with dyadic fast Cauchy sums uses **$O(n L^5)$ bounded-word operations** and **$O(n L^7)$ bit operations** at **$O(L)$ bits per scalar** (no eigenvector stability assumed).
- **One-parameter tail bound (§5):** For arbitrary Hermitian tridiagonal $A$ (no norm bound) and a single scalar random variable $t \sim \mathrm{Unif}[0, \delta/n]$, $\Pr\{\operatorname{gap}(A + tX) \le \epsilon\} \le \min(1, 8 n^4 \epsilon / \delta)$.
- **Bandwidth-2 obstruction (§7):** An explicit $3 \times 3$ bandwidth-2 Hermitian matrix $H = v v^T$, $v = (1, 0, -1)^T / \sqrt{2}$, shows that the compression of $K_X$ to $\ker(K_H)$ vanishes identically, proving Lemma 1 cannot extend directly beyond bandwidth 1.

## Reproduction

- [Full proof, fixed-point error ledgers, one-parameter tail bound and bandwidth-2 counterexample](PROOF.md)
- Exact checks: run `bash replay.sh` to verify `SHA256SUMS` and compare `python3 -IB verify.py` byte-for-byte against `verified.txt` (`19` exact rational Sturm gap certificates across zero, 27-dimensional Wilkinson with initial gap $\le 1.41 \times 10^{-21}$, double well with initial gap $\le 4.01 \times 10^{-28}$, Toeplitz, $2^{-180}$ tiny edges, disconnected blocks, 48-dimensional clusters, midpoint collision, complex Hermitian, random, large $\delta = 177$, and $n = 2$, plus `10` far-expansion Cauchy kernel checks against exact rational sums; refuses `-O` and `-OO`).

Scope and limits: this does not extend to general banded or dense Hermitian matrices and does not resolve nonnormal deterministic pseudospectral shattering (Simons Problem 3.1). For unnormalized $A$, replace $\max(1,\delta)$ by $\max(\delta, R)$ for any upper bound $R \ge \|A\|_2$. Working precision counts start from normalized entry access; reading longer rational inputs costs extra.
