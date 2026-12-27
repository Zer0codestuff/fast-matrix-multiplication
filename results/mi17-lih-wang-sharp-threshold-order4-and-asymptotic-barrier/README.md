# Sharp order-four threshold and universal asymptotic barrier below t = 1/2 for the Lih-Wang permanent inequality (MI-17)

28 December 2026. For OpenProblemsInNLA [MI-17](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-inequalities-and-norms/MI-17/README.md) (Lih-Wang permanent convexity inequality toward the flat matrix: for doubly stochastic $A \in \mathbb{R}^{n \times n}$ and $J_n = \mathbf{1}\mathbf{1}^T/n$, $\operatorname{per}(t J_n + (1-t) A) \le t \operatorname{per}(J_n) + (1-t) \operatorname{per}(A)$ for $t \in [1/2, 1]$), let $t_n^*$ be the exact optimal threshold:
$$t_n^* = \inf\left\{u \in [0, 1] : \operatorname{per}(t J_n + (1-t) A) \le t \operatorname{per}(J_n) + (1-t) \operatorname{per}(A)\text{ for all } A \in \Omega_n,\ t \in [u, 1]\right\}.$$
While MI-17 asserts $t_n^* \le 1/2$ (for which public all-order Lean 4 and written proof claims appeared on 27 December 2026), this package determines how far below $1/2$ the inequality can extend, settling $t_4^*$ sharply and proving that $t_n^*$ remains bounded away from $0$ in every order and in the large-$n$ limit:

## Main results

1. **Theorem 1 (Exact sharp threshold and equality characterization at order $n = 4$):**
   $$t_4^* = \frac{1}{\varphi^2} = \frac{3 - \sqrt{5}}{2} = 0.381966\dots,$$
   where $\varphi = (1 + \sqrt{5})/2$ is the golden ratio. At $t = 1/\varphi^2$, equality holds if and only if $A = J_4$ or $A = \frac{1}{2} P(I + C) Q$ for permutation matrices $P, Q$ and a 4-cycle $C$. Proved by a Schur-inequality reduction to a single quartic $H(A) = a_2 + \varphi a_3 + 2 a_4$, interior-to-boundary concavity reduction, and face induction over all 33 symmetry classes of Birkhoff faces of $\Omega_4$ certified by 710 exact rational positive-definite Gram matrices checked at both rational endpoints $1.618 < \varphi < 1.6181$.
2. **Theorem 2 (Uniform lower bound for every order $n \ge 3$):** For every integer $n \ge 3$, there exists an explicit rational doubly stochastic matrix $A$ violating the Lih-Wang inequality for all $t \in (0, 1/9]$, so $t_n^* > 1/9$ for all $n \ge 3$. Proved using explicit chain matrices $\Theta(\alpha; q)$ certified by exact rational Bernstein positivity on $[8/9, 1]$ for $3 \le n \le 44$ and the one-hole criterion for all $n \ge 45$.
3. **Theorem 3 (Asymptotic barrier $\liminf_{n \to \infty} t_n^* \ge 1 - C_* > 0.265918$):** Let $G_* = \max_{0 < a < 1} (\ln(1-a) - a \ln a + a)$ and $C_* = e^{-G_*} \in (0.734081, 0.734082)$. For every $\varepsilon > 0$ and every $n \ge n_0(\varepsilon)$, there exists a single rational doubly stochastic layered matrix $A$ of order $n$ violating the Lih-Wang inequality for all $t \in (0, 1 - C_* - \varepsilon]$. Thus $t_n^*$ does not tend to $0$ as $n \to \infty$, refuting the $n$-cycle heuristic $(I + C_n)/2$ whose threshold tends to $0$.

## Reproduction

- [Complete proof of Theorems 1-3, Lemmas 1-4, Proposition 5, and literature status check](PROOF.md)
- Exact checks: run `bash replay.sh` to verify `SHA256SUMS` and compare `python3 -IB verify.py` byte-for-byte against `verified.txt` (~2 s; pure Python 3 stdlib, exact integer/rational arithmetic only with zero floating-point steps in any proof check: Part 1 order-4 quartic expansion, Schur identity, 33 Birkhoff face classes, 710 exact Bareiss-verified positive-definite Gram matrices; Part 2 chain matrices for $n = 3..44$ via Bernstein positivity and $n \ge 45$ induction; Part 3 layered-family exact permanents, rate bounds, and rational series enclosure $0.734081 < C_* < 0.734082$; Part 4 exact Sturm-sequence critical points for $(I + C_n)/2$, $3 \le n \le 12$; refuses `-O` and `-OO`).

Scope and limits: Does not prove or re-verify MI-17 ($t_n^* \le 1/2$) for $n \ge 5$; the exact values of $t_n^*$ for $n \ge 5$ and whether $\lim_{n \to \infty} t_n^* = 1 - C_*$ remain open.
