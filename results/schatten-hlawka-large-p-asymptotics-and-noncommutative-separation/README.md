# Sharp large-p asymptotics and noncommutative lower bounds for Schatten-norm Hlawka constants (MI-25)

27 December 2026. For $1 \le p < \infty$, let $C_p \in [0, \infty]$ be the smallest constant such that for every matrix size $N \times M$ and all $X, Y, Z \in \mathbb{C}^{N \times M}$,
$$\|X\|_p + \|Y\|_p + \|Z\|_p - \|X + Y + Z\|_p \le C_p \bigl(D_p(X, Y) + D_p(X, Z) + D_p(Y, Z)\bigr),$$
where $D_p(U, V) = \|U\|_p + \|V\|_p - \|U + V\|_p$ and $\|\cdot\|_p$ is the Schatten $p$-norm, and let $K_p$ denote the corresponding diagonal constant. [OpenProblemsInNLA MI-25](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/matrix-inequalities-and-norms/MI-25/README.md) ([Audenaert and Kittaneh 2012, §8.2, Problem 7](https://arxiv.org/html/1201.5232)) asks to determine $C_p$. Prior work established $C_2 = 1$, $K_p = 1$ for $1 \le p \le 2$, $C_1 = \infty$ (Colbrook, September 2026; [Lee, November 2026, Thm. 2.1](https://arxiv.org/html/2611.30356v1)), finiteness $C_p < \infty$ for all $1 < p < \infty$ (Esa, September 2026; Lee, Thm. 2.3), and the exact diagonal constant $K_p$ (Esa, `github.com/savarin/hlawka-schatten`), leaving the asymptotics and noncommutative behavior of $C_p$ open.

This package proves three main theorems determining the exact large-$p$ leading behavior of $C_p$ for arbitrary complex matrices, bounding the blow-up rate as $p \to 1^+$, and proving strict noncommutative separation $C_p > K_p$ below an explicit threshold:

1. **Theorem A (Exact large-$p$ asymptotics for arbitrary noncommuting complex matrices):** Proves for every $p \ge 2$,
   $$C_p \le \frac{p}{3 \ln 2} + 34\sqrt{p},$$
   and for every $p \ge 8$,
   $$C_p \ge K_p \ge \frac{p}{3 \ln 2} - \frac{\ln p}{4} - 1.$$
   Consequently $\lim_{p \to \infty} C_p / p = \lim_{p \to \infty} K_p / p = 1/(3\ln 2) \approx 0.480898$ and $\lim_{p \to \infty} C_p / K_p = 1$: noncommutativity carries zero leading-order cost at infinity. The upper proof introduces a Hermitian-doubled norming-functional analysis combining Audenaert's trace inequality (arXiv:1109.3057, Cor. 1; self-contained proof included), a smooth spectral-cutoff decomposition controlling the opposite-sign block $H_-$ (Lemma 6), operator convexity of $u \mapsto u^q$ (Lemma 7), and a three-vertex harmonic-weight balance (Proposition 8), supplemented on $2 \le p \le 400$ by explicit comparison bounds (Proposition 9).
2. **Theorem B (Explicit blow-up bounds as $p \to 1^+$):** Writing $s = p - 1$, proves for every $0 < s \le 2/3$,
   $$\frac{2}{3 s (\ln(1/s) + 2)} \le C_p \le \frac{2p}{p - 1},$$
   narrowing the $p \to 1^+$ blow-up order to within a single logarithmic factor.
3. **Theorem C (Strict noncommutative separation below $p_c \approx 1.4134$):** With $p_c = \frac{2 \ln 2}{\ln(8/3)} \approx 1.41339$, proves for every $1 < p < p_c$,
   $$C_p \ge \frac{2}{6 - \sqrt{6}\, 2^{1/p}} > 1 = K_p,$$
   attained by an explicit threefold-symmetric rank-one complex $2 \times 2$ triple.

## Reproduction

- [Complete proof of Theorems A, B, C, Lemmas 2-7, and Propositions 8-9](PROOF.md)
- Exact checks: run `bash replay.sh` to verify `SHA256SUMS` and compare `python3 -IB verify.py` byte-for-byte against `verified.txt` (`3,433` exact rational checks of exponent identities, AM-GM certificates, and $\mathbb{Q}(\omega)$ algebra; `147` outward-rounded interval-arithmetic checks of every numerical constant in Sections 5-8 and $p_c$; and `2,544` floating-point matrix audit checks of Lemmas 3, 5, 6, 7, Proposition 8, and (11); refuses `-O` and `-OO`).

Scope and limits: this is a partial resolution of MI-25. Exact values of $C_p$ for $p \ne 2$ and closing the logarithmic gap between $\frac{2}{3 s \ln(1/s)}$ and $\frac{2}{s}$ as $p \to 1^+$ remain open.
