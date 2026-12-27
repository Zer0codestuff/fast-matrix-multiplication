# Dimension-free near-inclusion and spectral persistence for the Marcus-de Oliveira conjecture (MI-05)

27 December 2026. For OpenProblemsInNLA [MI-05](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-inequalities-and-norms/MI-05/README.md) (the Marcus-de Oliveira determinantal conjecture: for normal $A, B \in \mathbb{C}^{n \times n}$ with eigenvalues $a, b \in \mathbb{C}^n$, is $\det(A + B) \in H = \operatorname{conv}\{P_\sigma : \sigma \in S_n\}$ where $P_\sigma = \prod_{i=1}^n (a_{\sigma(i)} + b_i)$?), this package proves two unconditional all-order theorems valid for every $n \ge 1$:

## Main results

1. **Theorem 1 (Dimension-free near-inclusion for arbitrary Hadamard products and normal sums):** For every $n \ge 1$, every complex matrix $X \in \mathbb{C}^{n \times n}$, every unitary $U \in U(n)$, $D = \det(X \circ U)/\det U$, $P_\sigma = \prod_i X_{i, \sigma(i)}$, $R = \max_\sigma |P_\sigma|$, and $\Delta = \operatorname{diam}(H)$:
   - **(a)** $|D - P_{\sigma_0}| \le 5 \max_\sigma |P_\sigma - P_{\sigma_0}|$ for every $\sigma_0 \in S_n$.
   - **(b)** Whenever $P_{\sigma_0} \ne 0$ and $\delta = \max_\sigma |P_\sigma / P_{\sigma_0} - 1| \le 1/2$, for EVERY Birkhoff decomposition $(|U_{ij}|^2) = \sum_\sigma \lambda_\sigma \Pi_\sigma$,
     $$\left|D - \sum_\sigma \lambda_\sigma P_\sigma\right| \le \frac{25}{4} \delta^2 |P_{\sigma_0}|.$$
   - **(c)** Whenever $R > 0$, $\operatorname{dist}(D, H) \le 8 \Delta^2 / R$.
   Proved via a self-contained proof of Drury's 1994 modulus bound ($|D| \le R$), an exact cycle-induction principal logarithm branch lemma, and Cauchy estimates on the entire Hadamard-power function $F(\lambda) = \det((e^{\lambda l_{ij}}) \circ U)/\det U$. Section 1.4 constructs an explicit positive real $3 \times 3$ matrix $X = 1 + E/N$ and rational unitary $V$ where $H \subset \mathbb{R}_{>0}$ has diameter $O(1/N)$ while $\Im D = -(2/5) N^{-2} + O(N^{-3})$, proving that the quadratic order in (c) is sharp for general $X$ and that Hadamard-product arguments alone cannot prove MI-05.
2. **Theorem 2 (All-order spectral persistence off known loci):** For every $n \ge 3$, if MI-05 holds at a nonconstant spectrum $a_0 \in \mathbb{C}^n$ and all $b$ near a generic partner $b_0$ (satisfying condition (H)), then MI-05 persists on a nonempty open subset of $\mathbb{C}^n \times \mathbb{C}^n$ adjacent to $(a_0, b_0)$: a full open neighborhood when $a_0$ is simple, and an open cone of generic splitting directions $a_0 + t c'$ ($0 < t < r$) when $a_0$ has multiplicities. Proved via a two-scale Riemannian cascade lemma on $U(n)$, pluriharmonic nondegeneracy of the edge critical orbits $C_{pq}$, exact invariance of the perturbed edge submanifolds $Z$, and first-order splitting analysis along cycles and exchanges.
3. **Corollaries 2.1 and 2.2:**
   - **Corollary 2.1 (self-contained):** Starting from any $2$-distinct-eigenvalue spectrum $a_0$ in any order $n \ge 4$, gives explicit open sets of genuinely non-collinear, non-concyclic, $n$-distinct-eigenvalue pairs $(a, b)$ satisfying exact MI-05 without external preprints.
   - **Corollary 2.2:** Combined with Huang's December 2026 circle/line theorem (arXiv:2612.30246), answers the closing perturbation question of Huang's paper affirmatively for generic partners in every order $n$.

## Reproduction

- [Complete proof of Theorems 1 and 2, Lemmas 1-7, Corollaries 2.1-2.2, and numerical search summary](PROOF.md)
- Exact checks: run `bash replay.sh` to verify `SHA256SUMS` and compare `python3 -IB verify.py` byte-for-byte against `verified.txt` (`2,397` deterministic stdlib checks, predominantly exact Gaussian-rational arithmetic: Hadamard identity and squared-minor expansion, exact rational constant bounds `< 5` and `< 25/4`, Theorem 1 on 60 rational instances with exact Birkhoff decompositions, the sharp $3 \times 3$ nonreal example with $\Im F''(0) = -4/5$, exact power-series variations on $U(n)$ for $n = 3, 4, 5$, first-order splitting derivatives, two-eigenvalue convex identity, and exact verification of condition (H) and non-concyclicity at explicit $n = 4$ base points; refuses `-O` and `-OO`).

Scope and limits: MI-05 remains open for unrestricted normal pairs (especially $n \ge 5$). Theorem 1 gives dimension-free near-inclusion rather than exact inclusion; Theorem 2 is qualitative (no explicit radius) and requires generic partners satisfying (H).
