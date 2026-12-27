# Constant-factor improvement of the real PSD-rank lower bound for subset-intersection matrices and the sphere barrier (PF-01)

28 December 2026. For OpenProblemsInNLA [PF-01](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/nonnegative-and-positive-factorizations/PF-01/README.md) (exact real positive semidefinite rank $\operatorname{rank}_{\mathrm{psd}}(M^{(n)})$ of the subset-intersection matrix $M^{(n)}_{I,J} = |I \cap J|$ indexed by $\lfloor n/2 \rfloor$-subsets $I$ and $\lceil n/2 \rceil$-subsets $J$ of $[n]$), every prior general lower bound was asymptotic to $\sqrt{2n} \approx 1.4142\sqrt{n}$ (from $T(k) = k(k+1)/2 \ge n$, or $n+1$). This package proves the first general lower bound with leading asymptotic constant strictly greater than $\sqrt{2}$, together with an exact barrier showing why sphere-extendable upper constructions cannot improve on $\lceil 2\sqrt{n-2} \rceil$:

## Main results

Let $r = \lfloor n/2 \rfloor$, $T(k) = k(k+1)/2$, $m(c) = \max\{m \in \mathbb{Z}_{\ge 1} : m(m-1)/2 \le c\}$, and $N(M, n) = [z^M] (1-z)^{M+1}/(1-2z)^{n+1}$.

1. **Theorem A (Finite combinatorial-geometric obstruction):** If $n \ge 5$ and $M^{(n)}$ admits a real PSD factorization of size $k$, then $T(k) \ge n$ and with $c = \lfloor (T(k) - n)/2 \rfloor$, $m = m(c)$, and $M = k m - m(m-1)/2$,
   $$\binom{n}{r} \le N(M, n).$$
   Proved by combining Sylvester's rank inequality for the symmetrized matrix $D_{I,K} = r - |I \cap K|$, a new convex-geometric rank-reduction lemma (Lemma 1: preserving strict separation $\langle P_\ell, B' \rangle > 0$ under a $c$-dimensional orthogonality constraint forces minimal rank $\mu(\mu-1)/2 \le c$ via a face-chain argument on a polyhedral subcone of $\mathbb{S}_+^k$), an LQ triangular gauge passing to $n$ real quadratic forms on $\mathbb{R}^{M+1}$, and a Chern-class / logarithmic 1-form sign-pattern upper bound on $\mathbb{P}^M$ (Lemma 3: $c_M(\Omega^1_{\mathbb{P}^M}(\log Z)) = N(M, n)$).
2. **Theorem B (All-$n$ improved lower bounds and asymptotic constant $> \sqrt{2}$):** With $k = \operatorname{rank}_{\mathrm{psd}}(M^{(n)})$:
   - For every $k \ge 9$, $T(k) \ge n + 2$ (yielding the first concrete improvements $\operatorname{rank}_{\mathrm{psd}}(M^{(44)}) \ge 10$, $\operatorname{rank}_{\mathrm{psd}}(M^{(54)}) \ge 11$, $\operatorname{rank}_{\mathrm{psd}}(M^{(65)}) \ge 12$, etc.).
   - For every $n \ge 631$, $T(k) \ge \frac{51}{50} n$.
   - Asymptotically, $\liminf_{n \to \infty} T(k)/n \ge \frac{41}{40}$, hence
     $$\operatorname{rank}_{\mathrm{psd}}(M^{(n)}) \ge \bigl(\sqrt{2.05} - o(1)\bigr)\sqrt{n} \approx 1.4317\sqrt{n},$$
     strictly surpassing the $\sqrt{2}\sqrt{n}$ barrier.
3. **Theorem C (Exact sphere PSD-rank barrier):** For every $d \ge 1$, the least $k$ for which there exist (not necessarily continuous) maps $A, B : S^d \to \mathbb{S}_+^k$ satisfying $\operatorname{tr}(A(x) B(y)) = 1 - \langle x, y \rangle$ for all $x, y \in S^d$ is exactly $\lceil 2\sqrt{d} \rceil$. Proved via an explicit pole-completed stereographic factorization (upper bound) and a semialgebraic selection giving an injective semialgebraic map $S^d \to \bigsqcup_p \operatorname{Gr}(p, k)$ (lower bound). Because $D$ is a finite submatrix of the slack of $S^{n-2}$, no factorization beating $\lceil 2\sqrt{n-2} \rceil$ can extend to the full sphere.

## Reproduction

- [Complete proof of Theorems A, B, and C, Lemmas 1-3, and numerical search summary](PROOF.md)
- Exact checks: run `bash replay.sh` to verify `SHA256SUMS` and compare `python3 -IB verify.py` byte-for-byte against `verified.txt` (~8 s; `71,319` deterministic exact integer/rational checks covering setup identities and ranks for $n = 5..9$, exact $\mathbb{Q}(\rho)$ verification of the stereographic upper construction for $n = 5..9$, Lemma 1 dimension equivalences, two independent formulas for $N(M, n)$, all finite exclusions for $9 \le k \le 131$, exact integer logarithm/tail bounds for Theorem B, and Grassmannian dimension bounds for Theorem C; refuses `-O` and `-OO`).

Scope and limits: The exact values of $\operatorname{rank}_{\mathrm{psd}}(M^{(n)})$ for $n \ge 7$ (starting with $n = 7, 8, 9$) remain open, as does the asymptotic constant gap between $\sqrt{2.05}$ and $2$. The convexity, Chern-class, and semialgebraic-selection steps (Lemmas 1-3 and Theorem C) are proved in `PROOF.md` rather than machine-checked.
