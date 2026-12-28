# Exact dimension-free Frobenius constant and all-exponent Schatten bounds for the arithmetic symmetric modulus (MI-09)

28 December 2026. For OpenProblemsInNLA [MI-09](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-inequalities-and-norms/MI-09/README.md) (sharp Schatten triangle constants for the arithmetic symmetric modulus $S(X) = (|X| + |X^*|)/2$: let $c_p(m, n)$ be the smallest constant $C$ such that $\|S(\sum_{j=1}^m A_j)\|_p \le C \|\sum_{j=1}^m S(A_j)\|_p$ for all $A_1, \dots, A_m \in M_n(\mathbb{C})$, and $c_p(\infty) = \sup_{m, n \ge 2} c_p(m, n)$), this package determines $c_2(\infty)$ exactly (collapsing the prior bracket $[1.04260, 1.0475]$ to a unique Bellman fixed-point root isolated to 42 digits) and proves new universal bounds and endpoint asymptotics for all $1 < p < \infty$:

## Main results

1. **Theorem A (Exact dimension-free Frobenius constant $c_2(\infty)$):** For $\lambda \in [1.0870251577, 1.0870251578]$, let $Z_\lambda : [0, 1] \to [0, 0.095]$ be the unique fixed point of the Bellman contraction
   $$Z(\xi) = \max_{0 \le \rho \le 1/\lambda} \frac{\rho^2 (1 - \lambda \rho)^2}{D(\xi \rho^2)}, \qquad D(s) = \lambda - 2 s + \lambda s^2 - s^2 Z(s).$$
   There is a unique $\lambda = \lambda^*$ in this interval satisfying $Z_\lambda(1) = \lambda - 1$, and for every $m \ge 2$,
   $$c_2(\infty)^2 = \sup_n c_2(m, n)^2 = \lambda^* = 1.087025157750600980408103297244641849564746\dots,$$
   $$c_2(\infty) = 1.04260498644050277744118739535322036849\dots.$$
   Moreover:
   - $\lambda^*$ equals the exact supremum over weighted shifts with commuting diagonal margins, reducing the noncommutative Frobenius problem to the scalar chain problem.
   - The supremum is strictly unattained in every finite dimension: $c_2(m, n) < \sqrt{\lambda^*}$ for all finite $m, n \ge 2$.
   - For every $m \ge 2$ and $n \ge 8$, an explicit two-summand rational witness gives $1.0426049864353 < c_2(m, n) < 1.0426049864406$.
   Proved by combining the block-cone reduction, a two-component vector certificate at $\lambda = \lambda^*$ certified via outward-rounded IEEE-754 interval arithmetic (`876,916` checks), exact 240-bit rational interval isolation of $\lambda^*$, and strictness via Lemma 3.
2. **Theorem B (Universal bounds for every Schatten exponent $1 < p < \infty$):** With $q = p/(p-1)$ and $x = 1/q = 1 - 1/p$, for all $m, n \ge 2$:
   - **(i)** $c_p(m, n) \le 2^{(p-1)/(2p)}$, strictly improving Zhang's $\min(2^{1-1/p}, \sqrt{2})$ for every $1 < p < \infty$ (and improving Petkov's Dec 2026 bounds at $p = 4, 5$ and for all non-integer $p > 3.63$ and near $p = 1$).
   - **(ii)** $c_p(m, n) \le \inf_{\delta > 0} \cosh(\delta/(2q)) \coth(\delta/2)^{1/q} \le \exp(x^2[\frac{1}{8} \log(1/x)^2 + 2p])$.
   Proved in Section 6 via a block-duality lemma and operator-monotone Loewner-Heinz constructions.
3. **Theorem C (Exact endpoint scaling as $p \to 1^+$ and $p \to \infty$):**
   - As $p \to 1^+$, the first-order slope is exactly $0$ and growth is quadratic up to a $\log^2$ factor: $\frac{(\log 2)^2}{4} \le \liminf \frac{c_p(\infty) - 1}{(p-1)^2}$ (already realized at $m = 2, n = 4$) and $c_p(\infty) - 1 \le (\frac{1}{8} + o(1))(p-1)^2 \log(1/(p-1))^2$.
   - For all $p \in (1, \infty)$, $2^{-3/(2p)}(1 + 2^{1-p})^{1/p} \le c_p(\infty)/\sqrt{2} \le 2^{-1/(2p)}$, showing $\sqrt{2} - c_p(\infty) = \Theta(1/p)$ with limit points of $p(1 - c_p(\infty)/\sqrt{2})$ in $[\frac{1}{2}\log 2, \frac{3}{2}\log 2]$.

## Reproduction

- [Complete proof of Theorems A, B, and C, Lemmas 1-5, Remark 0, and open questions](PROOF.md)
- Exact checks: run `bash replay.sh` to verify `SHA256SUMS` and compare `python3 -IB verify.py` byte-for-byte against `verified.txt` (~15 s; `876,916` deterministic checks using exact `Fraction` arithmetic for witnesses and 240-bit isolation of $\lambda^*$ and outward-rounded IEEE-754 interval arithmetic for Bellman invariance, contraction $< 1/5$, and conditions (C1)-(C2) of the two-component certificate at $\lambda^*$; refuses `-O` and `-OO`).

Scope and limits: Exact finite-dimension constants $c_2(m, n)$ for $n \ge 4$ and exact values of $c_p(m, n)$ for $p \ne 2$, $n \ge 3$ remain open.
