# Sharp Asymptotics, Disproof of $L^2$ Equioscillation, and Composition Overhead for Matrix-Multiplication-Optimal Polynomial Approximations of the Sign Function

**Target Problems:** Simons Workshop 2026 Open Problems 6.3, 6.4, and 6.5 (Section 6.3, *Matrix sign function*, in *Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*, arXiv:2602.05394v3, scribes Elias Jarlebring and Noah Amsel).

**Verification Artifact:** Every algebraic identity, exact rational construction, non-asymptotic inequality, finite-case interval covering, and Krawczyk existence proof in this document is independently certified in pure Python 3 standard library arithmetic (exact `fractions.Fraction` and directed-rounding integer interval arithmetic) by `verify.py`.

---

## Executive Summary

Let $I = [-1, -\delta] \cup [\delta, 1]$ with $\delta \in (0, 1)$ (condition number $\kappa = 1/\delta$). Let $\Pi_{2^m}^*$ denote the semi-algebraic set of univariate real (or complex) polynomials computable with at most $m$ matrix-matrix multiplications and arbitrary matrix additions and scalar multiplications (Jarlebring and Lorentzon, arXiv:2504.01500), and let $\Pi_{2^{2T}}^{\mathrm{comp}} \subset \Pi_{2^{2T}}^*$ denote the class of compositions $p_T \circ \cdots \circ p_1$ of $T$ odd cubics $p_t(x) = a_t x + b_t x^3$. Define
$$
\epsilon_m^*(\delta) := \inf_{p \in \Pi_{2^m}^*} \max_{x \in I} |p(x) - \operatorname{sign}(x)|, \qquad
\epsilon_{2T}^{\mathrm{comp}}(\delta) := \min_{p \in \Pi_{2^{2T}}^{\mathrm{comp}}} \max_{x \in I} |p(x) - \operatorname{sign}(x)|,
$$
and let $m^*(\delta, \epsilon) := \min\{m \ge 1 : \epsilon_m^*(\delta) \le \epsilon\}$, $m_{\mathrm{comp}}(\delta, \epsilon) := \min\{2T : \epsilon_{2T}^{\mathrm{comp}}(\delta) \le \epsilon\}$, and $T^*(m, \delta) := \min\{T \ge 1 : \epsilon_{2T}^{\mathrm{comp}}(\delta) \le \epsilon_m^*(\delta)\}$.

Note on infimum vs. minimum: Because $\Pi_{2^m}^*$ is not closed for $m \ge 3$ (Theorem 1.1), the infimum in $\epsilon_m^*(\delta)$ equals the minimum over the Euclidean closure $\overline{\Pi_{2^m}^*}$ and is strictly unattained in $\Pi_{2^3}^*$ for every $\delta \in (0, 1)$ (Theorem 2.3).

### Summary of Main Results

1. **Complete Resolution of Problem 6.4 (Disproof of $L^2/\ell^2$ Equioscillation, Section 2):**
   The answer to Problem 6.4 is **NO** for every $m \ge 1$ and every $\delta \in (0, 1)$.
   - **Universal Virial Obstruction (Theorem 2.1):** Because $\overline{\Pi_{2^m}^*}$ is invariant under input translations $x \mapsto x + h$ and dilations $x \mapsto t x$, every local $L^2(I)$ minimizer $p^* \in \overline{\Pi_{2^m}^*}$ satisfies two exact boundary-integral identities for $e(x) = p^*(x) - \operatorname{sign}(x)$:
     $$
     e(1)^2 - e(-1)^2 = e(\delta)^2 - e(-\delta)^2, \qquad
     \big(e(1)^2 + e(-1)^2\big) - \delta\big(e(\delta)^2 + e(-\delta)^2\big) = \int_I e(x)^2 \, dx > 0.
     $$
     Writing $E = \max_{x \in I} |e(x)|$, strict non-constancy of $p^*$ yields $\int_I e^2 < 2(1-\delta) E^2$, and therefore
     $$
     e(1)^2 + e(-1)^2 < 2 E^2.
     $$
     Hence at least one outer endpoint $\pm 1$ fails to attain $E$ (both fail whenever $p^*$ is odd). Consequently, $|e(x)| = E$ is attained at most $\deg(p^*) + 2$ times on $I$, strictly ruling out classical Chebyshev equioscillation for every $(m, \delta)$ with $m \ge 1$, $\delta \in (0, 1)$.
   - **Exact Rational Counterexamples for $m = 1, 2$ and Discrete $\ell^2$ (Theorem 2.2):** Since $\Pi_{2^1}^* = \Pi_2$ and $\Pi_{2^2}^* = \Pi_4$ exactly, we derive closed-form rational formulas showing $|e(\delta)| > |e(1)|$ for all $\delta \in (0, 1)$ at both $m = 1$ (ratio $(2+\delta)/(1+2\delta) > 1$) and $m = 2$, and prove the same failure at $m = 1$ for every symmetric discrete $\ell^2$ grid on $I$ with at least $2$ positive nodes.
   - **Non-Existence in $\Pi_{2^3}^*$ (Theorem 2.3):** No degree-$7$ polynomial belongs to $\Pi_{2^3}^*(\mathbb{C})$, whereas $\overline{\Pi_{2^3}^*(\mathbb{R})} = \Pi_8(\mathbb{R})$ and the unique best $L^2(I)$ and $L^\infty(I)$ approximations in $\Pi_8$ have exact degree $7$ for every $\delta \in (0, 1)$. Thus unclosed $\Pi_{2^3}^*$ admits no minimizer at all in either norm.

2. **Sharp Two-Regime Asymptotics for Problem 6.3 (Sections 4 and 5):**
   For every $\delta \in (0, 1/2]$ and $\epsilon \in (0, 1/2]$, we establish two-sided complexity bounds improving exponentially over the Paterson-Stockmeyer baseline $O(\sqrt{\kappa}\log(1/\epsilon))$:
   $$
   \log_2\frac{1}{\delta} + \log_2\log\frac{1}{\epsilon} - O(1)
   \;\le\; m^*(\delta, \epsilon)
   \;\le\; A_{\mathrm{ub}} \log_2\frac{1}{\delta} + B_{\mathrm{ub}} \log_2\log\frac{1}{\epsilon} + O(1),
   $$
   with **two** pairs of rigorous upper-bound constants (obtained by breaking odd symmetry):
   - **Purely hand-verifiable closed-form rational constructions (Proposition 5.1 and Theorem 5.2):**
     $A_{\mathrm{ub}} = \frac{1}{\log_2((2-a_2)^2)} < 1.3383$ (Rubensson quadratic folding, $m = 1$) and $B_{\mathrm{ub}} = \frac{6}{\log_2 20} < 1.3883$ (exact rational degree-$8$ asymmetric Hermite iteration $P_{5,4}, P_{4,5} \in \Pi_{2^3}^*(\mathbb{Q})$, order $20$ per $6$ matmuls, efficiency index $20^{1/6} \approx 1.64755$).
   - **Krawczyk-certified sharp constructions (Theorems 5.3 and 5.4):**
     $A_{\mathrm{ub}} = \frac{3}{\log_2 \lambda_8} < 1.09072$ (within $9.1\%$ of the universal lower bound $1$, via an $m = 3$ asymmetric degree-$8$ burn-in family with $\lambda_8 \in [6.72946280, 6.72946281]$) and $B_{\mathrm{ub}} = \frac{8}{\log_2 56} < 1.37757$ (via an $m = 4$ asymmetric order-$(8, 7)$ polynomial in $\Pi_{2^4}^*(\mathbb{R})$, order $56$ per $8$ matmuls, efficiency index $56^{1/8} \approx 1.65395$).
   Equivalently, for every fixed $\delta \in (0, 1)$ and $m \to \infty$:
   $$
   \Omega_\delta\!\left(56^{m/8}\right) \;\le\; \log\frac{1}{\epsilon_m^*(\delta)} \;\le\; \left(\frac{1}{2}\log\frac{1+\delta}{1-\delta}\right) 2^m + \frac{m}{2}\log 2 + O(1).
   $$

3. **Exact Characterization of $\epsilon_{2T}^{\mathrm{comp}}$ and Resolution of Problem 6.5 (Sections 3 and 6):**
   - **Exact Cubic Composition Asymptotics (Theorems 3.1 and 3.2):**
     We prove the exact closed-form recursion $e_0 = \frac{1-\delta}{1+\delta}$, $e_{t+1} = g(e_t)^2$, giving the sharp non-asymptotic bound $\epsilon_{2T}^{\mathrm{comp}}(\delta) < \left(\frac{1-\delta}{1+\delta}\right)^{2^T}$ for all $T \ge 1, \delta \in (0, 1)$ (exponentially sharper in $\delta$ than Polar Express Theorem 3.3), exact Bottcher asymptotics $\epsilon_{2T}^{\mathrm{comp}}(\delta) = \frac{4}{3} \exp(-C_3(\delta) 2^T)(1 + O(\epsilon_{2T}^{\mathrm{comp}}))$ with $C_3(\delta) = \Theta(\delta^{\beta_3})$ ($\beta_3 = \frac{\log 2}{\log(3\sqrt{3}/2)} \approx 0.725982$), and exact complexity
     $$
     m_{\mathrm{comp}}(\delta, \epsilon) = \frac{2}{\log_2(3\sqrt{3}/2)} \log_2\frac{1}{\delta} + 2 \log_2\log\frac{1}{\epsilon} + O(1) \approx 1.451965 \log_2\frac{1}{\delta} + 2 \log_2\log\frac{1}{\epsilon} + O(1).
     $$
   - **Doubly-Exponential Separation at Equal Budget $m = 2T$ (Theorem 6.2):** For every fixed $\delta \in (0, 1)$,
     $$
     \frac{\log(1/\epsilon_{2T}^*(\delta))}{\log(1/\epsilon_{2T}^{\mathrm{comp}}(\delta))} \;\ge\; c(\delta) \left(\frac{56^{1/4}}{2}\right)^T \ge c(\delta) (1.36778)^T \longrightarrow \infty.
     $$
   - **Exact Linear Scaling and Unconditional Universal Bound on $T^*(m, \delta)$ (Theorems 6.3 and 6.4):**
     For **every** integer $m \ge 1$ and **every** real $\delta \in (0, 1)$ unconditionally,
     $$
     \epsilon_{2m}^{\mathrm{comp}}(\delta) < \epsilon_m^*(\delta) \quad \Longrightarrow \quad T^*(m, \delta) \le m.
     $$
     Together with our constructive lower bounds on $T^*(m, \delta)$, this pins $T^*(m, \delta) = \Theta(m)$ tightly in both regimes:
     - Fixed $\delta \in (0, 1)$, $m \to \infty$: $\; 0.725919 \le \liminf_{m \to \infty} \frac{T^*(m, \delta)}{m} \le \limsup_{m \to \infty} \frac{T^*(m, \delta)}{m} \le 1$ (cubic composition uses between $45.18\%$ and $100\%$ more matmuls than $\Pi_{2^m}^*$).
     - Burn-in regime ($\delta \to 0^+$, $m \asymp \log_2(1/\delta)$, fixed $\epsilon \in (0, 1/2)$): $\; 0.66560 \le \frac{T^*}{m} \le 0.72599$ (between $33.12\%$ and $45.20\%$ more matmuls).

| Method Class | Burn-in coeff. $A$ of $\log_2(1/\delta)$ | High-acc. coeff. $B$ of $\log_2\log(1/\epsilon)$ | Per-matmul burn-in mult. | Per-matmul conv. order $\gamma$ |
| :--- | :---: | :---: | :---: | :---: |
| Paterson-Stockmeyer (baseline) | $\infty$ ($O(\sqrt{\kappa}\log(1/\epsilon))$) | $\infty$ | $1$ | $1$ |
| Cubic composition $\Pi_{2^{2T}}^{\mathrm{comp}}$ (exact) | $\frac{2}{\log_2(3\sqrt{3}/2)} \approx 1.45196$ | $2.00000$ | $(27/4)^{1/4} \approx 1.61186$ | $\sqrt{2} \approx 1.41421$ |
| Quintic composition ($d=5$, $3$ matmuls) | $\approx 1.4357$ | $\frac{3}{\log_2 3} \approx 1.89279$ | $M_5^{1/3} \approx 1.6207$ | $3^{1/3} \approx 1.44225$ |
| Pure closed-form $\Pi_{2^m}^*(\mathbb{Q})$ (Sec. 5.1) | $1.3383$ (quad. fold) | $\frac{6}{\log_2 20} \approx 1.38827$ ($P_{5,4}$) | $1.67857$ | $20^{1/6} \approx 1.64755$ |
| Krawczyk-certified $\Pi_{2^m}^*(\mathbb{R})$ (Sec. 5.2) | $\frac{3}{\log_2 \lambda_8} < 1.09072$ | $\frac{8}{\log_2 56} < 1.37757$ | $\lambda_8^{1/3} \approx 1.88796$ | $56^{1/8} \approx 1.65395$ |
| Universal degree-$2^m$ lower bound (Sec. 4) | $1.00000$ | $1.00000$ | $2.00000$ | $2.00000$ |

---

## 1. Exact Definitions and Algebraic Structure of $\Pi_{2^m}^*$

Following Jarlebring and Lorentzon (2025, Section 2.1), let $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. A univariate polynomial $p \in \mathbb{K}[x]$ belongs to $\Pi_{2^m}^*(\mathbb{K})$ if there exist matrices $A, B \in \mathbb{K}^{m \times (m+1)}$ (with $a_{k,j} = b_{k,j} = 0$ for $j > k+1$) and a vector $c \in \mathbb{K}^{m+2}$ such that the recursion
$$
Q_1(x) = 1, \qquad Q_2(x) = x, \qquad
Q_{k+2}(x) = \left(\sum_{j=1}^{k+1} a_{k,j} Q_j(x)\right)\left(\sum_{j=1}^{k+1} b_{k,j} Q_j(x)\right) \quad (k = 1, \dots, m),
$$
produces $p(x) = \sum_{j=1}^{m+2} c_j Q_j(x)$. Unless specified otherwise, $\Pi_{2^m}^* = \Pi_{2^m}^*(\mathbb{R})$; all lower bounds in Sections 2 and 4 hold over $\mathbb{C}$ as well (noting that for real-valued $\operatorname{sign}(x)$ on $I$, $|p(x) - \operatorname{sign}(x)| \ge |\operatorname{Re} p(x) - \operatorname{sign}(x)|$ and $\deg(\operatorname{Re} p) \le \deg(p) \le 2^m$).

We denote by $\Pi_d(\mathbb{K})$ the linear space of polynomials of degree at most $d$, by $\mathbb{P}_d^{\mathrm{odd}}$ the subspace of odd polynomials of degree at most $d$, and by
$$
E_d(\operatorname{sign}; I) := \min_{p \in \Pi_d(\mathbb{R})} \max_{x \in I} |p(x) - \operatorname{sign}(x)|.
$$
By odd symmetrization $\tilde{p}(x) = \frac{1}{2}(p(x) - p(-x))$, $E_{2n+2}(\operatorname{sign}; I) = E_{2n+1}(\operatorname{sign}; I) = \min_{p \in \mathbb{P}_{2n+1}^{\mathrm{odd}}} \max_{x \in [\delta, 1]} |1 - p(x)|$.

### Theorem 1.1 (Exact Characterization of $\Pi_{2^m}^*$ for $m = 1, 2, 3$)

1. **($m = 1$ and $m = 2$):** $\Pi_{2^1}^*(\mathbb{R}) = \Pi_2(\mathbb{R})$ and $\Pi_{2^2}^*(\mathbb{R}) = \Pi_4(\mathbb{R})$ identically (no closure needed).
2. **(Zero-Square-Root Rational Degree-$8$ Scheme in $\Pi_{2^3}^*(\mathbb{R})$):** Every polynomial $p(x) = \sum_{k=0}^8 a_k x^k \in \mathbb{R}[x]$ with $a_8 \neq 0$ lies strictly in $\Pi_{2^3}^*(\mathbb{R})$, with evaluation parameters rational functions of $(a_0, \dots, a_8)$ over $\mathbb{Q}$. Consequently, $\overline{\Pi_{2^3}^*(\mathbb{R})} = \Pi_8(\mathbb{R})$.
3. **(Absence of Degree-$7$ Polynomials in $\Pi_{2^3}^*(\mathbb{C})$):** No polynomial $p \in \Pi_{2^3}^*(\mathbb{C})$ has $\deg(p) = 7$.

**Proof.**
(1) For $m = 1$, $Q_3 = x^2$ gives $c_1 + c_2 x + c_3 x^2$, exhausting $\Pi_2(\mathbb{R})$. For $m = 2$, given $p(x) = \sum_{k=0}^4 a_k x^k \in \Pi_4(\mathbb{R})$: if $a_4 = 0$, take $Q_3 = x^2$ and $Q_4 = x \cdot Q_3 = x^3$; if $a_4 \neq 0$, set $u = a_3 / (2 a_4)$, $Q_3 = x^2$, and $Q_4 = (Q_3 + u x)(Q_3 + u x) = x^4 + 2 u x^3 + u^2 x^2$, whence
$$
p(x) = a_4 Q_4 + (a_2 - a_4 u^2) Q_3 + a_1 x + a_0 \in \Pi_{2^2}^*(\mathbb{R}).
$$

(2) Let $p(x) = \sum_{k=0}^8 a_k x^k$ with $\varepsilon := a_8 \neq 0$, and normalize $\tilde{a}_k := a_k / \varepsilon$ ($0 \le k \le 7$) so $p(x)/\varepsilon = x^8 + \sum_{k=0}^7 \tilde{a}_k x^k$. Define the 3-multiplication scheme
$$
Q_3 = x^2, \qquad Q_4 = (Q_3 + s x) Q_3 = x^4 + s x^3, \qquad Q_5 = (Q_4 + u_1 Q_3 + u_2 x)(Q_4 + v_1 Q_3 + v_2 x),
$$
and output $p(x) = \varepsilon (Q_5 + k_4 Q_4 + k_3 Q_3 + k_2 x + k_1)$. Writing $S_1 = u_1 + v_1$, $D_1 = u_1 - v_1$, $S_2 = u_2 + v_2$, and $D_2 = u_2 - v_2$, we have $u_1 v_1 = (S_1^2 - D_1^2)/4$ and $u_1 v_2 + u_2 v_1 = (S_1 S_2 - D_1 D_2)/2$. Equating coefficients of $x^7, x^6, x^5, x^4$ determines sequentially:
$$
s = \frac{\tilde{a}_7}{2}, \qquad S_1 = \tilde{a}_6 - s^2, \qquad S_2 = \tilde{a}_5 - s S_1, \qquad k_4 = \tilde{a}_4 - \frac{S_1^2 - D_1^2}{4} - s S_2.
$$
Substituting $k_4$ into the coefficient of $x^3$, namely $u_1 v_2 + u_2 v_1 + s k_4 = \tilde{a}_3$, gives
$$
\frac{s}{4} D_1^2 - \frac{1}{2} D_1 D_2 = \tilde{a}_3 - \frac{1}{2} S_1 S_2 - s\left(\tilde{a}_4 - \frac{1}{4} S_1^2 - s S_2\right).
$$
Fixing $D_1 = 1$ makes this linear in $D_2$, giving a unique rational solution $D_2 \in \mathbb{Q}(\tilde{a}_0, \dots, \tilde{a}_7)$, hence rational $u_1 = (S_1+1)/2$, $v_1 = (S_1-1)/2$, $u_2 = (S_2+D_2)/2$, $v_2 = (S_2-D_2)/2$, and rational $k_4$, $k_3 = \tilde{a}_2 - u_2 v_2$, $k_2 = \tilde{a}_1$, $k_1 = \tilde{a}_0$. Since every $q \in \Pi_8(\mathbb{R})$ with $a_8 = 0$ is the limit of $q(x) + \varepsilon x^8 \in \Pi_{2^3}^*(\mathbb{R})$ as $\varepsilon \to 0$, we obtain $\overline{\Pi_{2^3}^*(\mathbb{R})} = \Pi_8(\mathbb{R})$.

(3) Let $p \in \Pi_{2^3}^*(\mathbb{C})$ be produced by $Q_1 = 1, Q_2 = x, Q_3, Q_4, Q_5$. We have $\deg(Q_3) \le 2$, so $\operatorname{span}\{Q_1, Q_2, Q_3\} \subseteq \Pi_2(\mathbb{C})$ and $\deg(Q_4) \le 4$.
- If $\deg(Q_4) \le 3$, then every linear combination of $Q_1, Q_2, Q_3, Q_4$ has degree at most $3$, so $\deg(Q_5) \le 3 + 3 = 6$ and $\deg(p) \le 6 < 7$.
- If $\deg(Q_4) = 4$, then every linear combination $\alpha Q_4 + w$ ($w \in \operatorname{span}\{Q_1, Q_2, Q_3\} \subseteq \Pi_2(\mathbb{C})$) has degree $4$ if $\alpha \neq 0$ and degree at most $2$ if $\alpha = 0$. Therefore each factor of $Q_5$ has degree in $\{0, 1, 2, 4\}$, so $\deg(Q_5) \in \{0, 1, 2, 3, 4, 5, 6, 8\}$. Since $c_1 Q_1 + \cdots + c_4 Q_4$ has degree at most $4$, adding it to $c_5 Q_5$ cannot produce degree $7$. $\blacksquare$

---

## 2. Complete Resolution of Problem 6.4 ($L^2 / \ell^2$ Equioscillation)

Problem 6.4 asks whether a minimizer $p^*$ of the $\ell^2$ (or $L^2(I)$) analogue of (21) over $\Pi_{2^m}^*$ satisfies the equioscillation property (attaining its maximum absolute error $E = \max_{x \in I} |p^*(x) - \operatorname{sign}(x)|$ with alternating signs at the Chebyshev number of points: $2n$ in the problem statement, or $n + 3$ for best $L^\infty(I)$ approximation of $\operatorname{sign}$ by odd degree $n$ polynomials on $I$). We resolve Problem 6.4 completely in the negative.

### Theorem 2.1 (Universal Affine Virial Obstruction for All $m \ge 1$ and All $\delta \in (0, 1)$)

Let $m \ge 1$ and $\delta \in (0, 1)$. Let $p^* \in \overline{\Pi_{2^m}^*(\mathbb{R})}$ be **any** local minimizer of $F(p) := \int_I (p(x) - \operatorname{sign}(x))^2 \, dx$ over $\overline{\Pi_{2^m}^*(\mathbb{R})}$ (or indeed over any closed subset $\mathcal{F} \subseteq C^1(I)$ that contains $\Pi_1$ and is invariant under translations $p(x) \mapsto p(x + h)$ and dilations $p(x) \mapsto p(t x)$ for $(t, h)$ near $(1, 0)$). Set $e(x) := p^*(x) - \operatorname{sign}(x)$ and $E := \max_{x \in I} |e(x)|$. Then:
1. **(Exact Virial Identities):**
   $$
   e(1)^2 - e(-1)^2 = e(\delta)^2 - e(-\delta)^2,
   \qquad
   \big(e(1)^2 + e(-1)^2\big) - \delta\big(e(\delta)^2 + e(-\delta)^2\big) = \int_I e(x)^2 \, dx > 0.
   $$
2. **(Exact Signed Bias):** $\int_I \operatorname{sign}(x) e(x) \, dx = -\int_I e(x)^2 \, dx < 0$.
3. **(Strict Non-Attainment at the Outer Endpoints):**
   $$
   e(1)^2 + e(-1)^2 < 2 E^2.
   $$
   In particular, $\min(|e(-1)|, |e(1)|) < E$; if $p^*$ is odd, then $|e(-1)| = |e(1)| < E$ strictly.
4. **(Universal Failure of Chebyshev Equioscillation):** Writing $n = \deg(p^*) \ge 1$, the set $\{x \in I : |e(x)| = E\}$ has cardinality at most $n + 2$ (and at most $n + 1$ if $p^*$ is odd). Hence $p^*$ can never satisfy the $L^\infty$ equioscillation characterization on $I$ (which requires $n + 3$ points for odd degree $n$ and $2n$ points in the workshop statement for $n \ge 3$).

**Proof.**
First, $\Pi_{2^m}^*(\mathbb{R})$ is invariant under affine input maps $x \mapsto t x + h$: since $Q_1 = 1$ and $Q_2 = x$, replacing $Q_2$ by $h Q_1 + t Q_2$ inside every linear combination of $(A, B, c)$ computes $p(t x + h)$ with the exact same $m$ multiplications. By continuity in $\Pi_{2^m}(\mathbb{R})$, $\overline{\Pi_{2^m}^*(\mathbb{R})}$ is likewise invariant under $(t, h) \mapsto p(t \cdot + h)$, as well as under $(\alpha, \beta, \gamma) \mapsto \alpha p + \beta x + \gamma$.

Second, $p^*$ cannot be constant: if $p^*(x) \equiv c$, then $p^*(x) + \tau x \in \overline{\Pi_{2^m}^*}$ satisfies $\left.\frac{d}{d\tau}\right|_{\tau=0} F(c + \tau x) = 2 \int_I x(c - \operatorname{sign}(x)) \, dx = -2(1 - \delta^2) < 0$, contradicting local minimality. Thus $n = \deg(p^*) \ge 1$, and $e(x)$ is not identically zero (since $\operatorname{sign}$ is not a polynomial on $I$), so $\int_I e(x)^2 \, dx > 0$ and $E > 0$.

Now consider $g(t, h) := F(p^*(t \cdot + h))$. Since $(1, 0)$ is a local minimum of the smooth function $g$, its first partial derivatives vanish at $(1, 0)$. On $I$, $\operatorname{sign}(x)$ is locally constant so $e'(x) = p^{*\prime}(x)$:
- Setting $\frac{1}{2} \partial_h g(1, 0) = 0$ yields
  $$
  0 = \int_I e'(x) e(x) \, dx = \frac{1}{2}\int_I \frac{d}{dx}\big(e(x)^2\big) \, dx = \frac{1}{2}\Big[\big(e(-\delta)^2 - e(-1)^2\big) + \big(e(1)^2 - e(\delta)^2\big)\Big],
  $$
  proving the first identity in (1).
- Setting $\frac{1}{2} \partial_t g(1, 0) = 0$ yields
  $$
  0 = \int_I x e'(x) e(x) \, dx = \frac{1}{2}\int_I \left[\frac{d}{dx}\big(x e(x)^2\big) - e(x)^2\right] dx
  = \frac{1}{2}\Big[(-\delta)e(-\delta)^2 - (-1)e(-1)^2 + e(1)^2 - \delta e(\delta)^2 - \int_I e(x)^2 \, dx\Big],
  $$
  proving the second identity in (1).
- Setting $\left.\frac{d}{d\alpha}\right|_{\alpha=1} F(\alpha p^*) = 0$ gives $0 = \int_I p^*(x) e(x) \, dx = \int_I (\operatorname{sign}(x) + e(x)) e(x) \, dx$, proving (2).

For (3), because $p^*$ is a non-constant polynomial, the equation $|e(x)| = E$ reduces to $p^*(x) \in \{\pm 1 \pm E\}$ and has at most $4n$ roots. Thus $e(x)^2 \le E^2$ on $I$ with strict inequality on a dense open subset, whence
$$
\int_I e(x)^2 \, dx < \int_I E^2 \, dx = 2(1 - \delta) E^2.
$$
Substituting this strict inequality and $e(-\delta)^2, e(\delta)^2 \le E^2$ into the second identity of (1) gives
$$
e(1)^2 + e(-1)^2 = \delta\big(e(\delta)^2 + e(-\delta)^2\big) + \int_I e(x)^2 \, dx < 2\delta E^2 + 2(1 - \delta) E^2 = 2 E^2.
$$

For (4), any interior point $x \in (-1, -\delta) \cup (\delta, 1)$ attaining $|e(x)| = E$ is a stationary point of $p^*$, i.e., a root of $p^{*\prime}(x) = 0$; there are at most $n - 1$ such points. By (3), at most $3$ of the $4$ boundary points $\{-1, -\delta, \delta, 1\}$ attain $|e(x)| = E$ (and at most $2$ if $p^*$ is odd). Thus $|\{x \in I : |e(x)| = E\}| \le (n - 1) + 3 = n + 2$ (and $\le n + 1$ if $p^*$ is odd). $\blacksquare$

### Theorem 2.2 (Exact Closed-Form Counterexamples for $m = 1, 2$ and All Symmetric Discrete $\ell^2$ Norms)

1. **($m = 1$, General Symmetric Positive Measures / Discrete $\ell^2$ Grids):** Let $\mu$ be any even positive finite Borel measure on $I$ whose restriction $\mu_+$ to $[\delta, 1]$ is symmetric about the midpoint $\bar{x} = \frac{1+\delta}{2}$ and non-degenerate ($\sigma^2 := \mathrm{Var}_{\mu_+}(X) > 0$). This covers continuous $L^2(I)$ as well as every uniform, Chebyshev, or Gauss-Legendre discrete $\ell^2$ grid with at least $2$ points in $[\delta, 1]$. The unique $L^2_\mu(I)$ minimizer over $\Pi_{2^1}^*(\mathbb{R}) = \Pi_2(\mathbb{R})$ is $p^*(x) = c_1 x$ with
   $$
   c_1 = \frac{\int_\delta^1 x \, d\mu_+(x)}{\int_\delta^1 x^2 \, d\mu_+(x)} = \frac{\bar{x}}{\bar{x}^2 + \sigma^2} < \frac{1}{\bar{x}} = \frac{2}{1+\delta}.
   $$
   Consequently, $e(x) = c_1 x - 1$ satisfies $|e(\delta)| = 1 - c_1 \delta > c_1 - 1 = |e(1)|$ strictly (equivalently $e(\delta) + e(1) = c_1(1+\delta) - 2 < 0$). For Lebesgue measure $L^2(I)$,
   $$
   c_1 = \frac{3(1+\delta)}{2(1+\delta+\delta^2)}, \qquad
   e(\delta) = -\frac{(1-\delta)(2+\delta)}{2(1+\delta+\delta^2)}, \qquad
   e(1) = +\frac{(1-\delta)(1+2\delta)}{2(1+\delta+\delta^2)}, \qquad
   \frac{|e(\delta)|}{|e(1)|} = \frac{2+\delta}{1+2\delta} > 1.
   $$
   Thus $|e(x)|$ attains its global maximum on $I$ at only $2$ points $\{-\delta, +\delta\}$.

2. **($m = 2$, Exact Rational Proof for All $\delta \in (0, 1)$):** Over $\Pi_{2^2}^*(\mathbb{R}) = \Pi_4(\mathbb{R})$, the unique $L^2(I)$ minimizer is the odd cubic $p^*(x) = a x + b x^3$ solving the $2 \times 2$ Gram system on $[\delta, 1]$. Factoring $(1 - \delta)$ exactly gives $D_2(\delta) := 4 + 16\delta + 40\delta^2 + 55\delta^3 + 40\delta^4 + 16\delta^5 + 4\delta^6 > 0$ and
   $$
   e(1) = -\frac{(1-\delta)^2(6 + 36\delta + 66\delta^2 + 51\delta^3 + 16\delta^4)}{4 D_2(\delta)} < 0, \qquad
   e(\delta) = -\frac{(1-\delta)^2(16 + 51\delta + 66\delta^2 + 36\delta^3 + 6\delta^4)}{4 D_2(\delta)} < 0,
   $$
   with exact strictly positive difference for all $\delta \in (0, 1)$:
   $$
   |e(\delta)| - |e(1)| = \frac{5(1-\delta)^3 (1+\delta)(2 + 3\delta + 2\delta^2)}{4 D_2(\delta)} > 0.
   $$

**Proof.**
For (1), since $\mu$ is even and $\operatorname{sign}$ is odd, the even subspace $\operatorname{span}\{1, x^2\}$ is orthogonal in $L^2_\mu(I)$ to both $\operatorname{sign}$ and $x$, forcing $p^*(x) = c_1 x$ with $c_1 = \mathbb{E}_{\mu_+}[X] / \mathbb{E}_{\mu_+}[X^2] = \bar{x}/(\bar{x}^2 + \sigma^2) < 1/\bar{x} = 2/(1+\delta)$. Since $c_1 > 0$, $e(x) = c_1 x - 1$ is strictly increasing on $[\delta, 1]$, and $|e(\delta)| - |e(1)|$ is strictly positive because $e(\delta) < 0$ (as $c_1 \delta < \frac{2\delta}{1+\delta} < 1$) and $e(\delta) + e(1) = c_1(1+\delta) - 2 < 0$, so $-e(\delta) > |e(1)|$. Specializing to Lebesgue measure gives $\bar{x} = (1+\delta)/2$ and $\bar{x}^2 + \sigma^2 = (1+\delta+\delta^2)/3$, yielding the stated rational expressions.

For (2), orthogonality of even polynomials gives $p^*(x) = a x + b x^3$ solving $\int_\delta^1 x^{2k+1}(a x + b x^3 - 1) \, dx = 0$ for $k = 0, 1$. Dividing both rows by $1 - \delta$ and solving by Cramer's rule in $\mathbb{Q}[\delta]$, $(1 - \delta)^2$ factors out of the determinant and $(1 - \delta)^4$ factors out of both numerators of $e(1)$ and $e(\delta)$, producing the exact polynomials above (independently verified identically in $\mathbb{Q}[\delta]$ in `verify.py` Check 2). Since every coefficient in $D_2$, $-e(1)$, $-e(\delta)$, and $|e(\delta)| - |e(1)|$ is strictly positive on $(0, 1)$, $|e(\delta)| > |e(1)|$ holds unconditionally for all $\delta \in (0, 1)$. $\blacksquare$

### Theorem 2.3 (Non-Existence of Minimizers in Unclosed $\Pi_{2^3}^*$ for Both $L^2(I)$ and $L^\infty(I)$)

For every $\delta \in (0, 1)$, neither the $L^\infty(I)$ problem (21) nor its $L^2(I)$ analogue attains its infimum over $\Pi_{2^3}^*(\mathbb{R})$ (or $\Pi_{2^3}^*(\mathbb{C})$).

**Proof.**
By Theorem 1.1(2), $\overline{\Pi_{2^3}^*(\mathbb{R})} = \Pi_8(\mathbb{R})$. In both $L^2(I)$ and $L^\infty(I)$, the best approximation $p^*$ to $\operatorname{sign}$ in $\Pi_8(\mathbb{R})$ is unique (by strict convexity of $L^2(I)$, and by the Haar condition on $\mathbb{P}_7^{\mathrm{odd}}$ plus odd symmetrization for $L^\infty(I)$) and is therefore odd, so $\deg(p^*) \in \{1, 3, 5, 7\}$.
- In $L^2(I)$: let $\phi_3 \in \mathbb{P}_7^{\mathrm{odd}}$ be the nonzero polynomial orthogonal on $[\delta, 1]$ to $\{x, x^3, x^5\}$. We claim $\int_\delta^1 \phi_3(x) \, dx \neq 0$. Indeed, if $\int_\delta^1 \phi_3(x) \, dx = 0$, then $\phi_3$ would be orthogonal on $[\delta, 1]$ to the $4$-dimensional Chebyshev system $\{1, x, x^3, x^5\}$ (which has at most $3$ positive roots by Descartes' rule of signs), forcing $\phi_3$ to have at least $4$ sign changes in $(\delta, 1)$. This is impossible because $\phi_3(x) = x(c_0 + c_1 x^2 + c_2 x^4 + c_3 x^6)$ has at most $3$ positive roots. Hence the $x^7$ coefficient of $p^*$ is strictly nonzero, so $\deg(p^*) = 7$.
- In $L^\infty(I)$: the unique best approximation $q^* \in \mathbb{P}_5^{\mathrm{odd}}$ has at most $2$ interior stationary points in $(\delta, 1)$, hence at most $4$ equioscillation points in $[\delta, 1]$, whereas $p^* \in \mathbb{P}_7^{\mathrm{odd}}$ requires $5$ equioscillation points (Polar Express Lemma C.1). Thus $p^* \neq q^*$, so $\deg(p^*) = 7$.

In both norms, the unique best approximation in $\overline{\Pi_{2^3}^*}$ has exact degree $7$, which by Theorem 1.1(3) does not belong to $\Pi_{2^3}^*(\mathbb{C})$. Hence the infimum over $\Pi_{2^3}^*$ is unattained. $\blacksquare$

### Remark 2.4 (Reconciling Empirical Observations and $m = 4$ Symmetry Breaking)

Theorem 2.1 explains why empirical least-squares experiments can *appear* to equioscillate while failing strict Chebyshev equioscillation: orthogonality of $e = p^* - \operatorname{sign}$ to tangent directions forces *weak sign-oscillation* (alternating signs of local extrema), and for interior extrema the amplitudes are visually comparable while spiking at $\pm \delta$ (a Gibbs/Legendre boundary phenomenon). At $m = 4$ (the first $m$ with $\dim(\Pi_{2^m}^*) = m^2 = 16 < 17 = \dim(\Pi_{16})$), numerical $L^2(I)$ minimization at $\delta = 0.2$ finds an **asymmetric** (non-odd) polynomial of degree $16$ with $8$ alternating extrema on $[\delta, 1]$ (ranging from $-7.20 \times 10^{-2}$ at $\delta$ to $-1.30 \times 10^{-2}$ in the interior, a $> 5.5\times$ ratio) and $7$ on $[-1, -\delta]$ (ranging from $+6.71 \times 10^{-2}$ to $+8.98 \times 10^{-3}$, a $> 7.4\times$ ratio).

---

## 3. Exact Asymptotics of Cubic Composition $\epsilon_{2T}^{\mathrm{comp}}(\delta)$

We first derive the exact closed-form dynamics and sharp two-regime asymptotics of the benchmark class $\Pi_{2^{2T}}^{\mathrm{comp}}$ from Problem 6.5.

### Theorem 3.1 (Exact Recursion and Algebraic Factorizations for $\epsilon_{2T}^{\mathrm{comp}}(\delta)$)

For every $T \ge 1$ and $\delta \in (0, 1)$, define $r_1 := \delta$ and $r_{t+1} := F(r_t)$ for $t \ge 1$, where
$$
F(r) := \frac{3\sqrt{3}\, r(1 + r)}{2(1 + r + r^2)^{3/2}}.
$$
Equivalently, set $e_0 := \frac{1-\delta}{1+\delta}$ and $e_{t+1} := g(e_t)^2$ for $t \ge 0$, where
$$
g(e) := \frac{e(9 - e^2)}{(3 + e^2)^{3/2} + 3\sqrt{3}(1 - e^2)}.
$$
Then:
1. **(Exact Minimax Error):** $\epsilon_{2T}^{\mathrm{comp}}(\delta) = \frac{1 - r_{T+1}}{1 + r_{T+1}} = e_T$.
2. **(Exact Algebraic Factorizations):** For all $r, e \in (0, 1)$,
   $$
   1 - F(r)^2 = \frac{(1 - r)^2 (2 + r)^2 (1 + 2r)^2}{4(1 + r + r^2)^3}, \qquad
   F'(r) = \frac{3\sqrt{3}(1 - r)(2 + r)(1 + 2r)}{4(1 + r + r^2)^{5/2}} > 0,
   $$
   $$
   r_{t+1} = \frac{3\sqrt{3}(1 - e_t^2)}{(3 + e_t^2)^{3/2}}, \qquad
   \sqrt{1 - r_{t+1}^2} = \frac{e_t(9 - e_t^2)}{(3 + e_t^2)^{3/2}}.
   $$

**Proof.**
By Polar Express Theorem 3.1 (Amsel et al., arXiv:2505.16932, Theorem 3.1; greedy optimality of odd polynomial composition), $\epsilon_{2T}^{\mathrm{comp}}(\delta)$ is achieved by greedily choosing at each step $t$ the unique odd cubic $p_t(x) = a_t x + b_t x^3$ minimizing $\max_{x \in [\ell_t, u_t]} |1 - p_t(x)|$, where $[\ell_1, u_1] = [\delta, 1]$ and $[\ell_{t+1}, u_{t+1}] = [1 - \varepsilon_t, 1 + \varepsilon_t]$ with $\varepsilon_t = \max_{[\ell_t, u_t]} |1 - p_t|$.

For a single interval $[\ell, u] \subset (0, \infty)$ with ratio $r = \ell / u \in (0, 1)$, by Chebyshev equioscillation for $\mathbb{P}_3^{\mathrm{odd}}$ (Polar Express Lemmas C.1 and C.2), the unique minimax odd cubic $p(x) = c x (\alpha - x^2)$ ($c > 0$) attains its minimum $1 - \varepsilon$ at both endpoints $\ell, u$ and its maximum $1 + \varepsilon$ at its unique positive critical point $x_* = \sqrt{\alpha / 3} \in (\ell, u)$. From $p(\ell) = p(u)$ we get $\alpha = \ell^2 + \ell u + u^2$, whence $p(\ell) = c \ell u (\ell + u)$ and $p(x_*) = \frac{2 c}{3\sqrt{3}}(\ell^2 + \ell u + u^2)^{3/2}$. The new interval ratio $r' = \frac{1-\varepsilon}{1+\varepsilon} = \frac{p(\ell)}{p(x_*)}$ is therefore
$$
r' = \frac{3\sqrt{3}\, \ell u(\ell + u)}{2(\ell^2 + \ell u + u^2)^{3/2}} = \frac{3\sqrt{3}\, r(1 + r)}{2(1 + r + r^2)^{3/2}} = F(r),
$$
and the error is $\varepsilon = \frac{1 - r'}{1 + r'}$. Inducting on $t$ gives $\epsilon_{2T}^{\mathrm{comp}}(\delta) = \frac{1 - r_{T+1}}{1 + r_{T+1}}$.

Substituting $r = \frac{1 - e}{1 + e}$ yields $1 + r = \frac{2}{1+e}$, $r(1+r) = \frac{2(1-e)}{(1+e)^2}$, and $1 + r + r^2 = \frac{3 + e^2}{(1+e)^2}$, whence $F(r) = \frac{3\sqrt{3}(1 - e^2)}{(3 + e^2)^{3/2}}$. Direct polynomial expansion (verified identically in $\mathbb{Q}[r]$ and $\mathbb{Q}[e]$ in `verify.py` Check 3) gives
$$
4(1 + r + r^2)^3 - 27 r^2(1 + r)^2 = (1 - r)^2 (2 + r)^2 (1 + 2r)^2, \qquad
(3 + e^2)^3 - 27(1 - e^2)^2 = e^2(9 - e^2)^2,
$$
and differentiating $F(r)$ yields the stated formula for $F'(r) > 0$. Finally,
$$
e_{t+1} = \frac{1 - r_{t+1}}{1 + r_{t+1}} = \frac{1 - r_{t+1}^2}{(1 + r_{t+1})^2} = \left(\frac{\sqrt{1 - r_{t+1}^2}}{1 + r_{t+1}}\right)^2 = g(e_t)^2. \quad \blacksquare
$$

### Theorem 3.2 (Sharpened Non-Asymptotic Bound, Exact Bottcher Asymptotics, and Exact Complexity of $\Pi_{2^{2T}}^{\mathrm{comp}}$)

1. **(Strict Non-Asymptotic Upper Bound):** For every $e \in (0, 1)$, $g(e) < e$, and hence for every $T \ge 1$ and $\delta \in (0, 1)$,
   $$
   \epsilon_{2T}^{\mathrm{comp}}(\delta) < \left(\frac{1 - \delta}{1 + \delta}\right)^{2^T}.
   $$
2. **(Exact Bottcher Asymptotics):** There exists a unique continuous, strictly increasing function $C_3 : (0, 1) \to (0, \infty)$ satisfying the exact functional equation $C_3(F(\delta)) = 2 C_3(\delta)$ such that, for every fixed $\delta \in (0, 1)$ as $T \to \infty$,
   $$
   \epsilon_{2T}^{\mathrm{comp}}(\delta) = \frac{4}{3} \exp\!\Big(- C_3(\delta) \cdot 2^T\Big) \cdot \Big(1 + O\big(\exp(-C_3(\delta) \cdot 2^T)\big)\Big).
   $$
   Moreover, $C_3(\delta) \sim \log\frac{8}{3(1-\delta)}$ as $\delta \to 1^-$, and as $\delta \to 0^+$, $C_3(\delta) \delta^{-\beta_3}$ is strictly positive, bounded above and below by absolute constants, and multiplicatively periodic in $\log \delta$ of period $\log(3\sqrt{3}/2)$, where
   $$
   \beta_3 := \frac{\log 2}{\log(3\sqrt{3}/2)} \approx 0.725982458.
   $$
3. **(Exact Burn-in and Complexity Inversion):** For all $\delta \in (0, 1/2]$ and $\epsilon \in (0, 1/2]$,
   $$
   m_{\mathrm{comp}}(\delta, \epsilon) = 2 T_{\mathrm{comp}}(\delta, \epsilon) = \frac{2}{\log_2(3\sqrt{3}/2)} \log_2\frac{1}{\delta} + 2 \log_2\log\frac{1}{\epsilon} + O(1).
   $$

**Proof.**
(1) Set $u = e^2 \in (0, 1)$. Then $g(e) < e \iff f(u) := (3 + u)^{3/2} + 3\sqrt{3}(1 - u) - (9 - u) > 0$. We have $f(0) = 6\sqrt{3} - 9 > 0$, $f(1) = 8 + 0 - 8 = 0$, $f''(u) = \frac{3}{4}(3 + u)^{-1/2} > 0$ (strict convexity), and $f'(1) = 3 - 3\sqrt{3} + 1 = 4 - 3\sqrt{3} < 0$. A strictly convex function on $[0, 1]$ with $f'(1) < 0$ is strictly decreasing on $[0, 1]$, so $f(u) > f(1) = 0$ for all $u \in [0, 1)$. Thus $e_{t+1} = g(e_t)^2 < e_t^2$ for all $t \ge 0$, and induction gives $e_T < e_0^{2^T}$.

(2) Write $u = e^2 \in (0, 1)$ and $h(u) := g(e)/e = \frac{9 - u}{(3+u)^{3/2} + 3\sqrt{3}(1-u)}$. First, $h(u) > \frac{\sqrt{3}}{2}$ on $(0, 1)$ because
$$
2(9 - u) - \sqrt{3}\big((3+u)^{3/2} + 3\sqrt{3}(1-u)\big) = (9 + 7u) - \sqrt{3}(3+u)^{3/2} > 0,
$$
which follows from the exact polynomial identity $(9 + 7u)^2 - 3(3 + u)^3 = u(45 + 22u - 3u^2) > 0$ on $(0, 1]$. Second, $h'(u) > 0$ on $[0, 1]$ because its numerator equals $24\sqrt{3} - \frac{33 - u}{2}\sqrt{3 + u}$, and $(33 - u)^2(3 + u)$ is strictly increasing on $[0, 1]$ (its derivative is $3(33-u)(9-u) > 0$) with maximum $32^2 \cdot 4 = 4096 < 6912 = (48\sqrt{3})^2$. As $e \to 0^+$, expanding $(3 + e^2)^{3/2} = 3\sqrt{3}(1 + \frac{1}{2}e^2 + O(e^4))$ gives $h(e^2) = \frac{\sqrt{3}}{2}(1 + \frac{5}{36} e^2 + O(e^4))$. Setting $w_t := \frac{3}{4} e_t$, we have $w_{t+1}/w_t^2 = \frac{4}{3} h(e_t^2)^2 \in (1, \frac{4}{3})$ and $w_{t+1}/w_t^2 = 1 + O(w_t^2)$. Since $e_t(\delta) \le e_0(a)^{2^t}$ uniformly on every compact $[a, b] \subset (0, 1)$ by (1), the telescoping series
$$
\log w_t(\delta) = 2^t \left(\log w_0(\delta) + \sum_{k=0}^{t-1} 2^{-(k+1)} \log\frac{w_{k+1}(\delta)}{w_k(\delta)^2}\right)
$$
converges uniformly on $[a, b]$ to $-C_3(\delta) 2^t + O(w_t)$, where $C_3(\delta) := -\lim_{t \to \infty} 2^{-t} \log(\frac{3}{4} e_t(\delta)) > 0$ is continuous on $(0, 1)$. Moreover, for $0 < \delta_1 < \delta_2 < 1$ we have $e_0(\delta_1) > e_0(\delta_2)$, and because $h$ is strictly increasing, $w_{t+1}(\delta_1)/w_{t+1}(\delta_2) > (w_t(\delta_1)/w_t(\delta_2))^2$ for all $t \ge 0$, whence $C_3(\delta_2) - C_3(\delta_1) \ge \log(e_0(\delta_1)/e_0(\delta_2)) > 0$, proving strict monotonicity of $C_3$. Shifting the index by $1$ gives $C_3(F(\delta)) = 2 C_3(\delta)$. As $\delta \to 1^-$, $e_0 = \frac{1-\delta}{1+\delta} \sim \frac{1-\delta}{2}$, so $w_0 \sim \frac{3}{8}(1-\delta)$ and $C_3(\delta) = -\log w_0 + O(w_0^2) \sim \log\frac{8}{3(1-\delta)}$.

For $\delta \to 0^+$, since $F(r) = \alpha r (1 - \frac{1}{2}r + O(r^2))$ with $\alpha = \frac{3\sqrt{3}}{2}$ and $F(r) \le \alpha r$ for all $r \in (0, 1)$ (as $(1+r)^2 \le (1+r+r^2)^3$), the unique integer $k(\delta) \ge 0$ with $F^{k(\delta)}(\delta) \in [r_0, F(r_0))$ (for any fixed $r_0 \in (0, 1/2)$) satisfies $k(\delta) = \frac{\log(1/\delta)}{\log \alpha} + O(1)$. Hence
$$
C_3(\delta) = 2^{-k(\delta)} C_3\!\big(F^{k(\delta)}(\delta)\big) = \Theta\!\left(2^{-\log(1/\delta)/\log \alpha}\right) = \Theta\!\left(\delta^{\beta_3}\right),
$$
and the Koenigs linearization $\Psi_0(r) = \lim_{n \to \infty} \alpha^n F^{-n}(r)$ shows $C_3(\delta)\delta^{-\beta_3}$ is asymptotically multiplicatively periodic in $\log \delta$ of period $\log \alpha$.

(3) Solving $\epsilon_{2T}^{\mathrm{comp}}(\delta) = \frac{4}{3} \exp(-C_3(\delta) 2^T)(1 + O(\epsilon)) \le \epsilon$ for $\epsilon \in (0, 1/2]$ gives $2^T = \frac{\log(1/\epsilon)}{C_3(\delta)} (1 + O(1/\log(2/\epsilon)))$, hence
$$
T = \log_2\frac{1}{C_3(\delta)} + \log_2\log\frac{1}{\epsilon} + O(1) = \beta_3 \log_2\frac{1}{\delta} + \log_2\log\frac{1}{\epsilon} + O(1).
$$
Multiplying by $2$ and noting $2\beta_3 = \frac{2}{\log_2(3\sqrt{3}/2)}$ yields (3). $\blacksquare$

---

## 4. Elementary Non-Asymptotic Lower Bounds on $\epsilon_m^*(\delta)$

We now prove completely self-contained, non-asymptotic lower bounds on $E_{2n+1}(\operatorname{sign}; I)$ valid for **all** $n \ge 0$ and **all** $\delta \in (0, 1)$, with zero reliance on external asymptotic theorems.

### Theorem 4.1 (Uniform Elementary Lower Bounds on $E_{2n+1}(\operatorname{sign}; I)$)

For every integer $n \ge 0$ and every $\delta \in (0, 1)$, let $b_k := \binom{2k}{k} / 4^k$. Then:
1. **(Bernstein Burn-in Bound $\mathrm{LB}_1$):** Whenever $(2n + 1)\arcsin\delta < 1$,
   $$
   E_{2n+1}(\operatorname{sign}; I) \;\ge\; \mathrm{LB}_1(n, \delta) := \frac{1 - (2n + 1)\arcsin\delta}{1 + (2n + 1)\arcsin\delta}.
   $$
2. **(Chebyshev-Orthogonality High-Accuracy Bound $\mathrm{LB}_2$):** For all $n \ge 0$ and all $\delta \in (0, 1)$,
   $$
   E_{2n+1}(\operatorname{sign}; I) \;\ge\; \mathrm{LB}_2(n, \delta) := b_{n+1} \left(\frac{1 - \delta}{1 + \delta}\right)^{n+1} \;>\; \frac{1}{\sqrt{\pi(n + 3/2)}} \left(\frac{1 - \delta}{1 + \delta}\right)^{n+1}.
   $$

**Proof.**
Let $p^* \in \mathbb{P}_{2n+1}^{\mathrm{odd}}$ be the unique minimax odd polynomial approximating $1$ on $[\delta, 1]$ with error $E = E_{2n+1}(\operatorname{sign}; I)$.

(1) By Polar Express Lemma C.2, $p^*$ has all $n$ positive stationary points strictly inside $(\delta, 1)$, $p^*(0) = 0$, $p^*(\delta) = 1 - E$, and $p^*$ is strictly increasing on $[0, \delta]$. Hence $|p^*(x)| \le 1 + E$ on all of $[-1, 1]$. By Bernstein's inequality on $[-1, 1]$, $|p^{*\prime}(x)| \le \frac{(2n+1)(1+E)}{\sqrt{1-x^2}}$ for all $x \in (-1, 1)$. Integrating over $[0, \delta]$ gives
$$
1 - E = p^*(\delta) = \int_0^\delta p^{*\prime}(x) \, dx \le (2n+1)(1+E)\arcsin\delta,
$$
which rearranges immediately to $E \ge \frac{1 - (2n+1)\arcsin\delta}{1 + (2n+1)\arcsin\delta}$.

(2) Write $p^*(x) = x q(x^2)$ with $\deg(q) \le n$, and let $r := \frac{1-\delta}{1+\delta} \in (0, 1)$. For $\theta \in [0, \pi]$, map $y(\theta) := \frac{1+\delta^2}{2} + \frac{1-\delta^2}{2}\cos\theta \in [\delta^2, 1]$. Note the exact factorization
$$
y(\theta) = \frac{(1 + \delta)^2}{4}\big(1 + r e^{i\theta}\big)\big(1 + r e^{-i\theta}\big),
$$
verified by expanding $(1 + r e^{i\theta})(1 + r e^{-i\theta}) = 1 + r^2 + 2r \cos\theta = \frac{2(1+\delta^2) + 2(1-\delta^2)\cos\theta}{(1+\delta)^2}$. Since $0 < r < 1$, the binomial series $(1 + z)^{-1/2} = \sum_{k=0}^\infty (-1)^k b_k z^k$ converges absolutely and uniformly on $|z| = r$, yielding
$$
y(\theta)^{-1/2} = \frac{2}{1 + \delta} \sum_{j=0}^\infty \sum_{k=0}^\infty (-1)^{j+k} b_j b_k r^{j+k} e^{i(j-k)\theta}.
$$
Integrating against $\frac{1}{\pi}\cos(m\theta)$ over $[0, \pi]$ extracts the exact cosine coefficients:
$$
\frac{1}{\pi}\int_0^\pi \frac{d\theta}{\sqrt{y(\theta)}} = \frac{2}{1+\delta}\sum_{k=0}^\infty b_k^2 r^{2k}, \qquad
\left|\frac{1}{\pi}\int_0^\pi \frac{\cos((n+1)\theta)}{\sqrt{y(\theta)}} \, d\theta\right| = \frac{2}{1+\delta} r^{n+1} \sum_{k=0}^\infty b_k b_{k+n+1} r^{2k},
$$
where every term in the second sum has identical sign $(-1)^{n+1}$. Now observe that $b_{j+1}/b_j = \frac{2j+1}{2j+2} = 1 - \frac{1}{2j+2}$ is strictly increasing in $j \ge 0$, so for every $k \ge 0$,
$$
\frac{b_{k+n+1}}{b_k} = \prod_{j=k}^{k+n} \frac{2j+1}{2j+2} \;\ge\; \prod_{j=0}^{n} \frac{2j+1}{2j+2} = b_{n+1}.
$$
Multiplying by $b_k^2 r^{2k}$ and summing over $k \ge 0$ yields the exact lower bound
$$
\left|\frac{1}{\pi}\int_0^\pi \frac{\cos((n+1)\theta)}{\sqrt{y(\theta)}} \, d\theta\right|
\;\ge\; b_{n+1} r^{n+1} \left(\frac{1}{\pi}\int_0^\pi \frac{d\theta}{\sqrt{y(\theta)}}\right).
$$
On the other hand, $q(y(\theta))$ is a cosine polynomial of degree at most $n$, so $\int_0^\pi q(y(\theta)) \cos((n+1)\theta) \, d\theta = 0$. Since $|1 - \sqrt{y(\theta)} q(y(\theta))| \le E$ implies $|y(\theta)^{-1/2} - q(y(\theta))| \le E \, y(\theta)^{-1/2}$, we obtain
$$
\left|\frac{1}{\pi}\int_0^\pi \frac{\cos((n+1)\theta)}{\sqrt{y(\theta)}} \, d\theta\right|
= \left|\frac{1}{\pi}\int_0^\pi \big(y(\theta)^{-1/2} - q(y(\theta))\big)\cos((n+1)\theta) \, d\theta\right|
\le E \left(\frac{1}{\pi}\int_0^\pi \frac{d\theta}{\sqrt{y(\theta)}}\right).
$$
Canceling the strictly positive integral $\frac{1}{\pi}\int_0^\pi y(\theta)^{-1/2} \, d\theta$ gives $E \ge b_{n+1} r^{n+1}$.

Finally, for $k \ge 1$, the sequence $a_k := \sqrt{k + 1/2} \, b_k$ satisfies
$$
\frac{a_{k+1}^2}{a_k^2} = \frac{k + 3/2}{k + 1/2} \left(\frac{2k + 1}{2k + 2}\right)^2 = \frac{(2k + 3)(2k + 1)}{(2k + 2)^2} = \frac{(2k + 2)^2 - 1}{(2k + 2)^2} < 1,
$$
so $a_k$ is strictly decreasing toward its Wallis limit $1/\sqrt{\pi}$. Thus $b_k > 1/\sqrt{\pi(k + 1/2)}$ for all $k \ge 1$. Setting $k = n + 1$ completes the proof. $\blacksquare$

### Corollary 4.2 (Universal Lower Bounds for Problem 6.3 over Both $\mathbb{R}$ and $\mathbb{C}$)

Since every $p \in \Pi_{2^m}^*(\mathbb{C})$ has $\deg(p) \le 2^m$, setting $n = 2^{m-1} - 1$ (so $E_{2^m} = E_{2^m - 1} = E_{2n+1}$) in Theorem 4.1 gives, for every $m \ge 1$ and $\delta \in (0, 1)$,
$$
\epsilon_m^*(\delta) \;\ge\; E_{2^m - 1}(\operatorname{sign}; I) \;\ge\; \max\!\left\{\frac{1 - (2^m - 1)\arcsin\delta}{1 + (2^m - 1)\arcsin\delta},\; \frac{\binom{2^m}{2^{m-1}}}{4^{2^{m-1}}}\left(\frac{1-\delta}{1+\delta}\right)^{2^{m-1}}\right\}.
$$
In particular:
1. For fixed $\delta \in (0, 1)$ and all $m \ge 1$,
   $$
   \log\frac{1}{\epsilon_m^*(\delta)} \;\le\; \left(\frac{1}{2}\log\frac{1+\delta}{1-\delta}\right) 2^m + \frac{m}{2}\log 2 + \frac{1}{2}\log\pi.
   $$
2. For all $\delta \in (0, 1/2]$ and $\epsilon \in (0, 1/2]$, achieving $\epsilon_m^*(\delta) \le \epsilon$ requires
   $$
   m^*(\delta, \epsilon) \;\ge\; \log_2\frac{1}{\delta} + \log_2\log\frac{1}{\epsilon} - O(1).
   $$
   (Indeed, for $\epsilon \le 1/2$, $\mathrm{LB}_1 \le 1/2$ forces $(2^m - 1)\arcsin\delta \ge 1/3$, so $2^m \delta = \Omega(1)$; and $\mathrm{LB}_2 \le \epsilon$ forces $2^{m-1}\log\frac{1+\delta}{1-\delta} + O(m) \ge \log(1/\epsilon)$, which for $\delta \le 1/2$ gives $2^m \delta \gtrsim \log(1/\epsilon)$, hence $m \ge \log_2(1/\delta) + \log_2\log(1/\epsilon) - O(1)$.)

---

## 5. Constructive Upper Bounds on $\epsilon_m^*(\delta)$ by Breaking Odd Symmetry

A central insight of our work is that **restricting to odd polynomials is strictly suboptimal in $\Pi_{2^m}^*$** in both the burn-in ($\delta \to 0^+$) and high-accuracy ($m \to \infty$) regimes. Working with symmetric matrices allows arbitrary non-odd polynomials in $\Pi_{2^m}^*$ (equivalently, approximating the Heaviside step function on $[0, \frac{1-\delta}{2}] \cup [\frac{1+\delta}{2}, 1]$ via the free affine map $y = \frac{1+x}{2}$).

Our general pipeline decomposes into four stages:
- **Stage 0 (Affine Alignment, $0$ matmuls):** Map $I = [-1, -\delta] \cup [\delta, 1]$ into $[0, a_* - g_1/2] \cup [a_* + g_1/2, 1]$ with $g_1 = c_0 \delta$.
- **Stage 1 (Micro-Gap Burn-in, $g \in (0, g_0]$):** Repeatedly apply a fixed-cost asymmetric folding polynomial (and its reflection $1 - Q(1 - y)$) to expand the gap $g$ exponentially per matmul until $g \ge g_0$.
- **Stage 2 (Macro-Gap Bridge, $O(1)$ matmuls):** Apply explicit quadratic folding steps to map $[0, a_* - g_0/2] \cup [a_* + g_0/2, 1]$ into $[0, \frac{\eta_0}{2}] \cup [1 - \frac{\eta_0}{2}, 1]$, which maps by $x = 2y - 1$ ($0$ matmuls) into $[-1, -1+\eta_0] \cup [1-\eta_0, 1]$.
- **Stage 3 (Super-Exponential Asymmetric Hermite Polish):** Alternate an asymmetric polynomial $P$ of vanishing orders $(r_+, r_-)$ at $(+1, -1)$ with its reflection $-P(-x)$ of orders $(r_-, r_+)$, achieving order $r_+ r_-$ every $2k$ matmuls.

We present **both** a 100% hand-verifiable closed-form rational instantiation (Section 5.1) and a Krawczyk-certified sharper instantiation (Section 5.2).

### 5.1 Purely Hand-Verifiable Closed-Form Rational Constructions

#### Proposition 5.1 (Quadratic Folding Burn-in, $m = 1$ per step, Rubensson 2011)

Let $a_2 \in (0, 1)$ be the unique real root of $a^3 - 4a^2 + 8a - 4 = 0$ ($a_2 \in [0.704402, 0.704403]$), and set $\lambda_2 := (2 - a_2)^2 > 1.67857$. Using $1$ matmul per step via $q_a(y) = \left(\frac{y - a/2}{1 - a/2}\right)^2$ (and its reflection $1 - q_{1-b}(1 - y)$), the intervals $[0, \frac{1-\delta}{2}] \cup [\frac{1+\delta}{2}, 1]$ are mapped into $[0, \frac{1}{20}] \cup [\frac{19}{20}, 1]$ in at most
$$
\frac{1}{\log_2 \lambda_2} \log_2\frac{1}{\delta} + O(1) < 1.3383 \log_2\frac{1}{\delta} + O(1)
$$
matrix multiplications, already beating cubic composition's burn-in constant $1.45196$.

**Proof.**
Since $\frac{d}{da}(a^3 - 4a^2 + 8a - 4) = 3(a - 4/3)^2 + 8/3 > 0$, $a_2$ is the unique real root and satisfies $1 - a_2 = \frac{a_2^2}{(2 - a_2)^2}$. For $a = a_2 - g/2$ and $b = a_2 + g/2$, $q_a$ maps $[0, a]$ onto $[0, \frac{a^2}{(2-a)^2}]$ and $[b, 1]$ onto $[\frac{(2b - a)^2}{(2-a)^2}, 1]$. The new gap is
$$
\frac{(2b - a)^2 - a^2}{(2 - a)^2} = \frac{4 b (b - a)}{(2 - a)^2} = \frac{4(a_2 + g/2)}{(2 - a_2 + g/2)^2} g.
$$
By the exact polynomial identity $(2 - a)^4 - 4a = (a - 4)(a^3 - 4a^2 + 8a - 4)$, we have $\frac{4 a_2}{(2 - a_2)^2} = (2 - a_2)^2 = \lambda_2 > 1.67857 > (27/4)^{1/4} \approx 1.61186$. After flipping $y \mapsto 1 - y$ and $0$-matmul affine recentering to $a_2$ (which loses only a $1 - O(g)$ factor), the gap multiplies by $\lambda_2(1 - O(g))$ at every $1$-matmul step while $g$ is small, and reaches $[0, 1/20] \cup [19/20, 1]$ in $O(1)$ additional steps once $g$ is bounded away from $0$. $\blacksquare$

#### Theorem 5.2 (Exact Rational Asymmetric Hermite Iteration $P_{5,4} \in \Pi_{2^3}^*(\mathbb{Q})$, Order $20$ in $6$ Matmuls)

Define the degree-$8$ rational polynomial $P_{5,4} \in \mathbb{Q}[x]$ by
$$
P_{5,4}'(x) = \frac{35}{16}(1 - x)^4 (1 + x)^3, \qquad P_{5,4}(-1) = -1,
$$
and its reflection $P_{4,5}(x) := -P_{5,4}(-x)$. Then:
1. $P_{5,4}(1) = 1$, $P_{5,4}$ is strictly increasing on $[-1, 1]$ (mapping $[-1, 1]$ onto $[-1, 1]$ with zero overshoot), and its leading coefficient is $a_8 = \frac{35}{128} \neq 0$.
2. By Theorem 1.1(2), both $P_{5,4}$ and $P_{4,5}$ lie **exactly** in $\Pi_{2^3}^*(\mathbb{Q})$ (3 matmuls each, no closure needed).
3. For all $\eta \in [0, 1]$,
   $$
   0 \le 1 - P_{5,4}(1 - \eta) \le \frac{7}{2}\eta^5, \qquad 0 \le P_{5,4}(-1 + \eta) + 1 \le \frac{35}{4}\eta^4.
   $$
4. Consequently, the $6$-matmul composition $R_6 := P_{4,5} \circ P_{5,4} \in \Pi_{2^6}^*(\mathbb{Q})$ maps $[-1, -1+\eta] \cup [1-\eta, 1]$ into $[-1, -1+\eta'] \cup [1-\eta', 1]$ with
   $$
   \eta' \;\le\; \frac{367653125}{2048} \eta^{20} \;<\; (1.9 \, \eta)^{20} \qquad \forall \eta \in [0, 1/10].
   $$
   Iterating $R_6$ for $K$ rounds ($6K$ matmuls) starting from $\eta \le 1/10$ achieves error at most $(1.9 \cdot 0.1)^{20^K} = (0.19)^{20^K}$, giving per-matmul convergence order $20^{1/6} \approx 1.647549$ and Stage 3 cost at most $\frac{6}{\log_2 20} \log_2\log(1/\epsilon) + O(1) < 1.38827 \log_2\log(1/\epsilon) + O(1)$.

**Proof.**
Since $\int_{-1}^1 (1 - t)^4 (1 + t)^3 \, dt = 2^8 \mathrm{B}(5, 4) = 256 \cdot \frac{4! 3!}{8!} = \frac{32}{35}$, we have $P_{5,4}(1) = -1 + \frac{35}{16} \cdot \frac{32}{35} = 1$. Since $P_{5,4}'(x) \ge 0$ on $[-1, 1]$, $P_{5,4}$ is strictly increasing on $[-1, 1]$. Expanding $P_{5,4}'(x) = \frac{35}{16}(x^7 + \cdots)$ gives $a_8 = \frac{35}{128} \neq 0$, so $P_{5,4}, P_{4,5} \in \Pi_{2^3}^*(\mathbb{Q})$ by Theorem 1.1(2) (verified identically in `verify.py` Check 1 and Check 5a).

For $\eta \in [0, 1]$, substituting $s = 1 - t$ and $s = 1 + t$ respectively yields
$$
1 - P_{5,4}(1 - \eta) = \frac{35}{16}\int_0^\eta s^4 (2 - s)^3 \, ds \le \frac{35}{16} \cdot 8 \cdot \frac{\eta^5}{5} = \frac{7}{2}\eta^5,
$$
$$
P_{5,4}(-1 + \eta) + 1 = \frac{35}{16}\int_0^\eta (2 - s)^4 s^3 \, ds \le \frac{35}{16} \cdot 16 \cdot \frac{\eta^4}{4} = \frac{35}{4}\eta^4.
$$
Applying $P_{4,5}(y) = -P_{5,4}(-y)$ swaps the two bounds:
- Near $+1$: $1 - R_6(1 - \eta) = P_{5,4}(-1 + \eta_1) + 1 \le \frac{35}{4}(\frac{7}{2}\eta^5)^4 = \frac{84035}{64}\eta^{20}$.
- Near $-1$: $R_6(-1 + \eta) + 1 = 1 - P_{5,4}(1 - \eta_1) \le \frac{7}{2}(\frac{35}{4}\eta^4)^5 = \frac{367653125}{2048}\eta^{20}$.

Since $\frac{84035}{64} < \frac{367653125}{2048} \approx 179518.13 < (1.9)^{20} \approx 375899.73$, setting $C_0 = 1.9$ gives $C_0 \eta' \le (C_0 \eta)^{20}$ for all $\eta \in [0, 1/10]$, and induction over $K$ rounds yields $\eta_K \le C_0^{-1} (C_0 \eta_0)^{20^K} \le (0.19)^{20^K}$. $\blacksquare$

*(Note: The same construction at $m = 2$ uses the quartic $P_{3,2}'(x) = \frac{3}{2}(1-x)^2(1+x)$ in $\Pi_{2^2}^*(\mathbb{Q}) = \Pi_4(\mathbb{Q})$, giving order $6$ in $4$ matmuls and efficiency index $6^{1/4} \approx 1.56508$, already surpassing both cubic composition $2^{1/2}$ and quintic composition $3^{1/3}$.)*

### 5.2 Krawczyk-Certified Sharp Constants

We now sharpen both the burn-in constant $A_{\mathrm{ub}}$ (from $1.3383$ to $1.09072$) and the high-accuracy constant $B_{\mathrm{ub}}$ (from $1.38827$ to $1.37757$) using rigorous directed-rounding integer-interval Krawczyk certifications (fully verified in `verify.py` Checks 5b and 5c).

#### Theorem 5.3 (Krawczyk-Certified Degree-$8$ Asymmetric Burn-in in $\Pi_{2^3}^*(\mathbb{R})$)

There exists a real degree-$8$ polynomial $Q_0^*(u) = \sum_{k=0}^8 c_k^* T_k(u)$ ($u = 2y - 1 \in [-1, 1]$), a threshold $a_* = (1 + u_a^*)/2 \in [0.5748983406, 0.5748983407]$, and a degree-$8$ perturbation polynomial $R^*(u)$ such that:
1. $Q_0^*$ attains the exact $(4, 3)$-equioscillating fixed point on $[-1, u_a^*] \cup [u_a^*, 1]$ with $7$ distinct simple critical points $-1 < u_{x1}^* < \cdots < u_{x4}^* < u_a^* < u_{y1}^* < u_{y2}^* < u_{y3}^* < 1$, leading Chebyshev coefficient $c_8^* < -0.26 < 0$, and certified gap slope
   $$
   \lambda_8 := 2 Q_0^{*\prime}(u_a^*) \in [6.72946280, \; 6.72946281], \qquad \lambda_8^{1/3} > 1.8879628.
   $$
2. Setting $g_0 := 10^{-6}$, for every $g \in (0, g_0]$ the linear perturbation $Q_g^*(u) := Q_0^*(u) + g R^*(u)$ has strictly negative leading coefficient (hence $Q_g^* \in \Pi_{2^3}^*(\mathbb{R})$ by Theorem 1.1(2)) and, composed with a $0$-matmul affine flip and recentering, maps $[0, a_* - g/2] \cup [a_* + g/2, 1]$ into $[0, a_* - g'/2] \cup [a_* + g'/2, 1]$ with
   $$
   g' \;\ge\; \lambda_8 \, g \, (1 - C_{\mathrm{eff}} \, g), \qquad C_{\mathrm{eff}} = 3.2, \qquad C_{\mathrm{eff}} g_0 < 10^{-5}.
   $$
3. From $[0, a_* - g_0/2] \cup [a_* + g_0/2, 1]$, an explicit $32$-matmul sequence of quadratic folding steps maps the intervals into $[0, 1/200] \cup [199/200, 1]$ (i.e., $[-1, -1 + 1/100] \cup [1 - 1/100, 1]$ after $x = 2y - 1$).
4. Consequently, for every $\delta \in (0, 1/2]$, reaching $[-1, -1 + 1/100] \cup [1 - 1/100, 1]$ requires at most
   $$
   \frac{3}{\log_2 \lambda_8} \log_2\frac{1}{\delta} + O(1) < 1.090715 \log_2\frac{1}{\delta} + O(1)
   $$
   matrix multiplications.

**Proof.**
(1) The $17$ unknowns $z = (c_0, \dots, c_8, u_a, u_{x1}, \dots, u_{x4}, u_{y1}, u_{y2}, u_{y3})$ satisfy the $17 \times 17$ polynomial system $F_{d8}(z) = 0$ imposing $Q_0(-1) = Q_0(u_{x2}) = Q_0(u_{x4}) = 0$, $Q_0(u_{x1}) = Q_0(u_{x3}) = Q_0(u_a) = Q_0(u_{y2}) = Q_0(1) = (1 - u_a)/2$, $Q_0(u_{y1}) = Q_0(u_{y3}) = 1$, and $Q_0'(u_i) = 0$ at all $7$ interior critical points. In `verify.py` (Check 5b), exact directed-rounding integer-interval evaluation of the Krawczyk operator on a box $B = z_0 + [-10^{-20}, 10^{-20}]^{17}$ verifies $\|Y F_{d8}(z_0)\|_\infty < 4 \times 10^{-41}$ and $\|I - Y \, DF_{d8}(B)\|_\infty < 2 \times 10^{-17}$, certifying a unique exact real root $z^* \in B$ with strict ordering of all nodes, $c_8^* < -0.26$, and $\lambda_8 \in [6.72946280, 6.72946281]$.

(2) Define $(R^*, \rho) \in \Pi_8 \times \mathbb{R}$ as the unique solution to the $10 \times 10$ linear system $R^*(-1) = R^*(u_{x2}^*) = R^*(u_{x4}^*) = R^*(u_{y1}^*) = R^*(u_{y3}^*) = 0$, $R^*(u_{x1}^*) = R^*(u_{x3}^*) = \rho - \lambda_8/2$, $R^*(u_a^*) = \rho$, and $R^*(u_{y2}^*) = R^*(1) = \rho + \lambda_8/2$ (invertibility and tight enclosure certified in Check 5b with contraction $< 10^{-2}$). Fix neighborhood half-width $\eta_u = 1/500$. We partition $[-1, 1]$ into $10$ disjoint closed neighborhoods ($N_k = [u_k^* - \eta_u, u_k^* + \eta_u]$ around the $7$ critical points, $N_{-1} = [-1, -1 + \eta_u]$, $N_{u_a} = [u_a^* - \eta_u, u_a^* + \eta_u]$, $N_1 = [1 - \eta_u, 1]$) and the $9$ complementary gaps:
- On each critical neighborhood $N_k$, $Q_0^{*\prime\prime}$ has certified constant sign with $|Q_0^{*\prime\prime}| \ge m_k > 0$ (Check 5b). By Taylor's theorem and completing the square, for a local maximum $u_k^*$ (where $Q_0^{*\prime\prime} \le -m_k$),
  $$
  Q_g^*(u) \le Q_0^*(u_k^*) - \frac{m_k}{2}(u - u_k^*)^2 + g R^*(u_k^*) + g \|R^{*\prime}\|_{N_k} |u - u_k^*|
  \le Q_0^*(u_k^*) + g R^*(u_k^*) + \frac{\|R^{*\prime}\|_{N_k}^2}{2 m_k} g^2,
  $$
  and symmetrically for each local minimum, with certified uniform constant $C_{\mathrm{quad}} \le 2.4$.
- On $N_{-1}$, $N_{u_a}$, and $N_1$, $Q_0^{*\prime}$ is certified strictly bounded away from $0$, and for $g \le g_0 = 10^{-6}$ we have $g \|R^{*\prime}\|_\infty < \min |Q_0^{*\prime}|$, so $Q_g^*$ is strictly monotone there. Its extrema on $[-1, -1+\eta_u]$, $[u_a^* - \eta_u, u_a^* - g]$, $[u_a^* + g, u_a^* + \eta_u]$, and $[1 - \eta_u, 1]$ are therefore attained at the endpoints $-1$, $u_a^* - g$, $u_a^* + g$, and $1$. At $u_a^* \pm g$, Taylor's theorem gives $Q_g^*(u_a^* \pm g) = (1 - a_*) + (\rho \pm \frac{\lambda_8}{2}) g + \Delta_\pm$ with $|\Delta_\pm| \le C_{\mathrm{gap}} g^2$, where $C_{\mathrm{gap}} := \frac{1}{2}\|Q_0^{*\prime\prime}\|_{N_{u_a}} + \|R^{*\prime}\|_{N_{u_a}} \le 7.6$.
- Because $\deg(Q_0^{*\prime}) = 7$ and $Q_0^{*\prime}$ vanishes at the $7$ distinct certified critical points, $Q_0^*$ has no other critical points in $\mathbb{R}$ and is strictly monotone on each of the $9$ complementary open gaps. Evaluating $Q_0^*$ at the $18$ endpoints of these gaps certifies a uniform strict margin from $\{0, 1 - a_*, 1\}$ exceeding $2 g_0(\|R^*\|_\infty + \lambda_8 + |\rho|)$.

Setting $C_1 := \max(C_{\mathrm{quad}}, C_{\mathrm{gap}}) \le 7.6$, we obtain for all $g \in (0, g_0]$:
$$
Q_g^*([-1, u_a^* - g]) \subset \big[-C_1 g^2, \; (1 - a_*) + (\rho - \tfrac{\lambda_8}{2}) g + C_1 g^2\big],
$$
$$
Q_g^*([u_a^* + g, 1]) \subset \big[(1 - a_*) + (\rho + \tfrac{\lambda_8}{2}) g - C_1 g^2, \; 1 + C_1 g^2\big].
$$
Applying the $0$-matmul affine flip-and-rescale $z \mapsto \frac{1 + C_1 g^2 - z}{1 + 2 C_1 g^2}$ yields gap $\frac{\lambda_8 g - 2 C_1 g^2}{1 + 2 C_1 g^2}$ and midpoint $m_{\mathrm{new}} = \frac{a_* - \rho g + C_1 g^2}{1 + 2 C_1 g^2}$ with $|m_{\mathrm{new}} - a_*| \le (|\rho| + C_1 g_0) g$. Recentering $m_{\mathrm{new}}$ to $a_*$ via a $0$-matmul map preserving $[0, 1]$ multiplies the gap by $\ge 1 - |m_{\mathrm{new}} - a_*|/\min(a_*, 1 - a_*) \ge 1 - 3(|\rho| + C_1 g_0) g$, giving $g' \ge \lambda_8 g (1 - C_{\mathrm{eff}} g)$ with certified $C_{\mathrm{eff}} \le 3.2$.

(3) and (4) Stage 0 maps $[0, \frac{1-\delta}{2}] \cup [\frac{1+\delta}{2}, 1]$ into $[0, a_* - g_1/2] \cup [a_* + g_1/2, 1]$ with $g_1 = 2(1 - a_*)\delta$ via $y \mapsto \frac{y + c}{1 + c}$, $c = \frac{a_* - 1/2}{1 - a_*}$ ($0$ matmuls). Iterating Stage 1 for $k$ steps while $g_j \le g_0$ satisfies $g_j \ge 6.72 g_{j-1}$ at every step, so $\sum_{j=1}^k g_j \le \frac{g_0}{1 - 1/6.72} < 2 g_0$, and hence
$$
\frac{g_{k+1}}{g_1} \ge \lambda_8^k \prod_{j=1}^k (1 - C_{\mathrm{eff}} g_j) \ge \lambda_8^k \exp(-2 C_{\mathrm{eff}} \sum g_j) \ge \frac{1}{2} \lambda_8^k.
$$
Thus $g_{k+1} \ge g_0$ after at most $k \le \lceil \frac{\log(2 g_0 / g_1)}{\log \lambda_8} \rceil$ steps ($3k$ matmuls). Once $g \ge g_0$, monotonicity of interval inclusion guarantees that the certified $32$-matmul quadratic bridge for $g_0$ (Check 5b) maps $[0, a_* - g/2] \cup [a_* + g/2, 1]$ into $[0, 1/200] \cup [199/200, 1]$. $\blacksquare$

#### Theorem 5.4 (Krawczyk-Certified Order-$(8, 7)$ Polish Scheme in $\Pi_{2^4}^*(\mathbb{R})$, Order $56$ in $8$ Matmuls)

There exists an explicit real polynomial $p_{8,7} \in \Pi_{2^4}^*(\mathbb{R})$ (using the normalized $4$-matmul scheme with exact fixed parameters $a_{32} = \frac{6393}{1000}$, $b_{44} = \frac{10174}{1000}$) such that:
1. $p_{8,7}(x) - 1 = O((x - 1)^8)$ as $x \to 1$ and $p_{8,7}(x) + 1 = O((x + 1)^7)$ as $x \to -1$.
2. For all $|t| \le \eta_0 := \frac{1}{100}$,
   $$
   |p_{8,7}(1 + t) - 1| \le 20 |t|^8, \qquad |p_{8,7}(-1 + t) + 1| \le 200 |t|^7.
   $$
3. Consequently, the $8$-matmul round $R_8(x) := -p_{8,7}(-p_{8,7}(x)) \in \Pi_{2^8}^*(\mathbb{R})$ maps $[-1-\eta, -1+\eta] \cup [1-\eta, 1+\eta]$ into itself for all $\eta \in (0, 1/100]$ with
   $$
   \eta' \;\le\; 10^{20} \eta^{56}, \qquad \text{and after } K \text{ rounds ($8K$ matmuls): } \eta_K \le 10^{-20/55} \big(10^{20/55} \cdot 10^{-2}\big)^{56^K} < (0.03)^{56^K}.
   $$
   This yields per-matmul convergence order $56^{1/8} \approx 1.653954$ and Stage 3 cost at most $\frac{8}{\log_2 56} \log_2\log(1/\epsilon) + O(1) < 1.377564 \log_2\log(1/\epsilon) + O(1)$.

**Proof.**
In the normalized constant-free $4$-matmul scheme of Jarlebring and Lorentzon (2025, Section 3.3), $Q_3 = x^2$, $Q_4 = (a_{22} x + x^2) x^2$, $Q_5 = (a_{32} x + a_{33} x^2 + Q_4)(b_{32} x + b_{33} x^2 + Q_4)$, $Q_6 = (a_{42} x + a_{43} x^2 + a_{44} Q_4 + Q_5)(b_{42} x + b_{43} x^2 + b_{44} Q_4 + Q_5)$, and $p = c_1 + c_2 x + c_3 x^2 + c_4 Q_4 + c_5 Q_5 + c_6 Q_6$. Fixing $a_{32} = 6393/1000$ and $b_{44} = 10174/1000$ leaves $15$ real parameters $w \in \mathbb{R}^{15}$ subject to the $15$ polynomial equations $\binom{d}{k}$-weighted $p(1) = 1$, $p^{(k)}(1) = 0$ ($1 \le k \le 7$), $p(-1) = -1$, $p^{(k)}(-1) = 0$ ($1 \le k \le 6$).

In `verify.py` (Check 5c), exact forward-mode automatic differentiation in directed-rounding integer interval arithmetic evaluates the Krawczyk operator on $B = w_0 + [-10^{-20}, 10^{-20}]^{15}$, certifying $\|Y F(w_0)\|_\infty < 2 \times 10^{-40}$ and $\|I - Y \, DF(B)\|_\infty < 2 \times 10^{-13}$. Thus a unique exact real root $w^* \in B$ exists, giving $p_{8,7} \in \Pi_{2^4}^*(\mathbb{R})$. Evaluating the interval Taylor sums $M_+ = \sum_{k=8}^{16} |c_k^+| \eta_0^{k-8}$ and $M_- = \sum_{k=7}^{16} |c_k^-| \eta_0^{k-7}$ over $B$ certifies $M_+ \le 10.41 < 20$ and $M_- \le 104.66 < 200$. For $|t| \le \eta_0 = 10^{-2}$, both $20 \eta_0^8 < 10^{-3} \eta_0$ and $200 \eta_0^7 < 10^{-3} \eta_0$ stay inside $[-\eta_0, \eta_0]$, so one round $R_8$ yields $\eta' \le \max(200 \cdot 20^7, 20 \cdot 200^8) \eta^{56} = 20 \cdot 200^8 \eta^{56} < 10^{20} \eta^{56}$, and induction gives (3). $\blacksquare$

### Theorem 5.5 (Joint Two-Sided Asymptotics for Problem 6.3)

Combining Corollary 4.2, Theorem 5.3, and Theorem 5.4:
1. For all $\delta \in (0, 1/2]$ and $\epsilon \in (0, 1/2]$,
   $$
   \log_2\frac{1}{\delta} + \log_2\log\frac{1}{\epsilon} - O(1)
   \;\le\; m^*(\delta, \epsilon)
   \;\le\; \frac{3}{\log_2 \lambda_8} \log_2\frac{1}{\delta} + \frac{8}{\log_2 56} \log_2\log\frac{1}{\epsilon} + O(1),
   $$
   with $\frac{3}{\log_2 \lambda_8} < 1.090715$ and $\frac{8}{\log_2 56} < 1.377564$ (and purely hand-verifiable constants $1.33827$ and $1.38827$ via Proposition 5.1 and Theorem 5.2).
2. For every fixed $\delta \in (0, 1)$ as $m \to \infty$, there exist explicit constants $c_1(\delta), c_2(\delta) > 0$ such that
   $$
   \exp\!\left(-\left(\frac{1}{2}\log\frac{1+\delta}{1-\delta}\right) 2^m - \frac{m}{2}\log 2 - \frac{1}{2}\log\pi\right)
   \;\le\; \epsilon_m^*(\delta)
   \;\le\; \exp\!\Big(-c_1(\delta) \cdot 56^{m/8}\Big),
   $$
   where $c_1(\delta) = \Omega\!\left(\delta^{\frac{\log 56}{8 \log(\lambda_8^{1/3})}}\right) = \Omega\!\left(\delta^{0.79178}\right)$ as $\delta \to 0^+$.

---

## 6. Complete Comparison of $\epsilon_{2T}^{\mathrm{comp}}$ vs. $\epsilon_m^*$ (Resolution of Problem 6.5)

### Theorem 6.1 (Small-$m$ Exact Comparison)

For every $\delta \in (0, 1)$:
1. ($m = 2$, $T = 1$): $\epsilon_2^*(\delta) = \epsilon_2^{\mathrm{comp}}(\delta) = E_3(\operatorname{sign}; I)$, so $T^*(2, \delta) = 1$.
2. ($m = 3$): $\epsilon_3^*(\delta) = E_7(\operatorname{sign}; I) < \epsilon_2^{\mathrm{comp}}(\delta)$.
3. ($m = 4$, $T = 2$): $\epsilon_4^*(\delta) \le E_{11}(\operatorname{sign}; I) < E_9(\operatorname{sign}; I) \le \epsilon_4^{\mathrm{comp}}(\delta)$, strictly for every $\delta \in (0, 1)$, so $T^*(4, \delta) \ge 3$. Moreover, as $\delta \to 1^-$, $\epsilon_4^*(\delta) = O((1 - \delta)^7)$ (by Theorem 5.4, or already $O((1-\delta)^6)$ via $E_{11}$) whereas $\epsilon_4^{\mathrm{comp}}(\delta) = \Theta((1 - \delta)^4)$.

**Proof.**
(1) By Theorem 1.1(1), $\Pi_{2^2}^*(\mathbb{R}) = \Pi_4(\mathbb{R})$, and by odd symmetry $E_4(\operatorname{sign}; I) = E_3(\operatorname{sign}; I) = \epsilon_2^{\mathrm{comp}}(\delta)$.
(2) By Theorem 1.1(2), $\overline{\Pi_{2^3}^*(\mathbb{R})} = \Pi_8(\mathbb{R})$, so $\epsilon_3^*(\delta) = E_8(\operatorname{sign}; I) = E_7(\operatorname{sign}; I) < E_3(\operatorname{sign}; I) = \epsilon_2^{\mathrm{comp}}(\delta)$.
(3) By Jarlebring and Lorentzon (2025, Section 5.1), $\Pi_{12}(\mathbb{R}) \subset \overline{\Pi_{2^4}^*(\mathbb{R})}$ via a purely rational evaluation scheme, so $\epsilon_4^*(\delta) \le E_{12}(\operatorname{sign}; I) = E_{11}(\operatorname{sign}; I)$. Since $\Pi_{2^4}^{\mathrm{comp}} \subset \mathbb{P}_9^{\mathrm{odd}}$, $E_9(\operatorname{sign}; I) \le \epsilon_4^{\mathrm{comp}}(\delta)$, and $E_{11}(\operatorname{sign}; I) < E_9(\operatorname{sign}; I)$ strictly because the unique minimax polynomial in $\mathbb{P}_9^{\mathrm{odd}}$ has at most $6$ equioscillation points in $[\delta, 1]$, fewer than the $7$ required for $\mathbb{P}_{11}^{\mathrm{odd}}$. Finally, Theorem 5.4 directly gives $p_{8,7} \in \Pi_{2^4}^*(\mathbb{R})$ with $|p_{8,7}(x) - \operatorname{sign}(x)| = O((1-\delta)^7)$ on $I$ as $\delta \to 1^-$, whereas Theorem 3.1 gives $\epsilon_4^{\mathrm{comp}}(\delta) = \Theta((1 - \delta)^4)$. $\blacksquare$

### Theorem 6.2 (Doubly-Exponential Separation at Equal Budget $m = 2T$)

For every fixed $\delta \in (0, 1)$, there exists $c(\delta) > 0$ such that for all $T \ge 1$,
$$
\frac{\log(1 / \epsilon_{2T}^*(\delta))}{\log(1 / \epsilon_{2T}^{\mathrm{comp}}(\delta))} \;\ge\; c(\delta) \left(\frac{56^{1/4}}{2}\right)^T > c(\delta) \cdot (1.36778)^T \longrightarrow \infty
$$
(and with the purely hand-verifiable $P_{5,4}$ scheme of Theorem 5.2, $\ge c'(\delta)(20^{1/3}/2)^T > c'(\delta)(1.35720)^T \to \infty$). Equivalently, at the same matrix-multiplication budget $2T$, $\epsilon_{2T}^*(\delta) \le \big(\epsilon_{2T}^{\mathrm{comp}}(\delta)\big)^{\Omega(1.36778^T)}$.

**Proof.**
Immediate from Theorem 3.2(2) ($\log(1/\epsilon_{2T}^{\mathrm{comp}}(\delta)) = C_3(\delta) 2^T + O(1)$) and Theorem 5.5(2) ($\log(1/\epsilon_{2T}^*(\delta)) \ge c_1(\delta) 56^{T/4}$), since $56^{1/4} / 2 > 1.36778 > 1$. $\blacksquare$

### Theorem 6.3 (Unconditional Universal Upper Bound: $T^*(m, \delta) \le m$ for All $m \ge 1$ and All $\delta \in (0, 1)$)

For **every** integer $m \ge 1$ and **every** $\delta \in (0, 1)$,
$$
\epsilon_{2m}^{\mathrm{comp}}(\delta) \;<\; \epsilon_m^*(\delta).
$$
In particular, $T^*(m, \delta) \le m$ unconditionally for all $m \ge 1$ and all $\delta \in (0, 1)$ (cubic composition never requires more than twice as many matrix multiplications as the optimal circuit in $\Pi_{2^m}^*$).

**Proof.**
For $m = 1$, Theorem 3.2(1) gives $\epsilon_2^{\mathrm{comp}}(\delta) = e_1 < e_0^2 < e_0 = E_1(\operatorname{sign}; I) = \epsilon_1^*(\delta)$. For $m = 2$, $\epsilon_4^{\mathrm{comp}}(\delta) = e_2 < e_1 = \epsilon_2^{\mathrm{comp}}(\delta) = \epsilon_2^*(\delta)$ by Theorem 6.1(1).

Now fix $m \ge 3$, set $n := 2^{m-1} \ge 4$, $e_0 := \frac{1-\delta}{1+\delta}$, and $b_n := \binom{2n}{n}/4^n > 1/\sqrt{\pi(n + 1/2)}$. By Corollary 4.2, $\epsilon_m^*(\delta) \ge \max(\mathrm{LB}_1(n-1, \delta), \mathrm{LB}_2(n-1, \delta))$ where $\mathrm{LB}_1 = \frac{1 - (2n-1)\arcsin\delta}{1 + (2n-1)\arcsin\delta}$ and $\mathrm{LB}_2 = b_n e_0^n$. We split into three exhaustive cases:

- **Case A ($e_0^n \le b_n$):** By Theorem 3.2(1),
  $$
  \epsilon_{2m}^{\mathrm{comp}}(\delta) = e_m < e_0^{2n} = e_0^n \cdot e_0^n \le b_n e_0^n = \mathrm{LB}_2 \le \epsilon_m^*(\delta).
  $$

- **Case B1 ($e_0^n > b_n$ and $(2n - 1)\arcsin\delta \le \frac{1}{4}$):** Since $\log\frac{1+\delta}{1-\delta} = 2(\delta + \delta^3/3 + \cdots) > 2\delta$, we have $e^{-2 n \delta} > e_0^n > b_n > 1/\sqrt{\pi(n + 1/2)}$, so $2^m \delta < \frac{1}{2}\log(\pi(2^{m-1} + 1/2))$. For $m \ge 3$, the right-hand side divided by $2^m$ is maximized at $m = 3$, giving $\delta < \frac{\log(4.5 \pi)}{16} < 0.17$, whence $\frac{\arcsin\delta}{\delta} < 1.005$. On $(0, 1/4]$, $F(r)/r = \frac{3\sqrt{3}(1+r)}{2(1+r+r^2)^{3/2}}$ is strictly decreasing and satisfies $F(1/4)/(1/4) = \frac{40}{7\sqrt{7}} > 2.15 > 2 \cdot 1.005$ (verified in Check 3). Therefore either $r_{m+1} \ge 1/4 \ge (2n-1)\arcsin\delta$, or $r_t < 1/4$ for all $1 \le t \le m$ and hence $r_{m+1} > (2.15)^m \delta > (2^m - 1) \cdot 1.005\delta > (2n-1)\arcsin\delta$. In either case,
  $$
  \epsilon_{2m}^{\mathrm{comp}}(\delta) = \frac{1 - r_{m+1}}{1 + r_{m+1}} < \frac{1 - (2n-1)\arcsin\delta}{1 + (2n-1)\arcsin\delta} = \mathrm{LB}_1 \le \epsilon_m^*(\delta).
  $$

- **Case B2 ($e_0^n > b_n$ and $(2n - 1)\arcsin\delta > \frac{1}{4}$):** From Case B1, $\delta < 0.17$ and $\arcsin\delta < 1.005\delta$, so $2^m \delta > 1/4.02 > 1/5$, i.e., $\delta > \frac{1}{5 \cdot 2^m}$. Moreover, since $e_0^n > b_n$,
  $$
  \mathrm{LB}_2 = b_n e_0^n > b_n^2 > \frac{1}{\pi(2^{m-1} + 1/2)} > \frac{1}{2^{m+1}} \qquad (\forall m \ge 3, \text{ as } \tfrac{\pi}{2} + \tfrac{\pi}{16} < 2).
  $$
  We now sub-split on $m \ge 22$ vs. $3 \le m \le 21$:
  * **Analytic proof for all $m \ge 22$:** On $(0, 1/20]$, $F(r)/r \ge F(1/20)/(1/20) > 63/25 = 2.52$ (certified in Check 3), and $(63/25)^3 = 250047/15625 > 16 = 2^4$, so $\frac{\log 2}{\log(63/25)} < \frac{3}{4}$. Since $\frac{1/20}{\delta} < \frac{5 \cdot 2^m}{20} = 2^{m-2}$, the iterate $r_t$ reaches $r_{t_1+1} \ge 1/20$ within $t_1 \le \lceil \frac{3(m-2)}{4} \rceil \le \frac{3m - 3}{4}$ steps. Three further steps satisfy $F^3(1/20) > 3/5$ (certified in Check 3), giving $e_{t_1+3} < \frac{1 - 3/5}{1 + 3/5} = \frac{1}{4}$. Setting $s := m - t_1 - 3$, Theorem 3.2(1) yields
    $$
    \epsilon_{2m}^{\mathrm{comp}}(\delta) = e_m < \left(\frac{1}{4}\right)^{2^s} = 2^{-2^{s+1}}.
    $$
    For $m \in \{22, 23, 24\}$, $t_1 \le 15, 16, 17$ gives $s = 4$ and $2^{s+1} = 32 \ge m + 1$. For all $m \ge 25$, $s + 1 \ge \frac{m - 5}{4}$ and $2^{(m-5)/4} \ge m + 1$ (since equality fails upward at $m = 25$: $32 > 26$, and $\frac{d}{dm}(2^{(m-5)/4} - m - 1) > 0$ for $m \ge 25$). Hence $\epsilon_{2m}^{\mathrm{comp}}(\delta) < 2^{-(m+1)} < \mathrm{LB}_2 \le \epsilon_m^*(\delta)$ for every $m \ge 22$.
  * **Certified monotone covering for $3 \le m \le 21$:** Both $\epsilon_{2m}^{\mathrm{comp}}(\delta)$ and $\max(\mathrm{LB}_1, \mathrm{LB}_2)$ are strictly decreasing in $\delta$. For each $m \in \{3, \dots, 21\}$, `verify.py` (Check 4) covers the entire compact transition interval $[\delta_{\min}(m), \delta_{\max}(m)]$ (with $(2n-1)\arcsin\delta_{\min} \le 1/4$ and $e_0(\delta_{\max})^n < b_n$) by $60$ total subintervals $[\alpha, \beta]$ and certifies $\epsilon_{2m}^{\mathrm{comp}}(\alpha) < \max(\mathrm{LB}_1(\beta), \mathrm{LB}_2(\beta))$ in exact directed-rounding integer interval arithmetic. $\blacksquare$

### Theorem 6.4 (Sharp Linear Scaling of $T^*(m, \delta)$ in Both Regimes)

1. **(High-Accuracy Regime: Fixed $\delta \in (0, 1)$, $m \to \infty$):**
   $$
   \frac{\log_2 56}{8} \;\le\; \liminf_{m \to \infty} \frac{T^*(m, \delta)}{m} \;\le\; \limsup_{m \to \infty} \frac{T^*(m, \delta)}{m} \;\le\; 1,
   $$
   where $\frac{\log_2 56}{8} \approx 0.725919$ (and $\frac{\log_2 20}{6} \approx 0.720321$ purely hand-verifiable via Theorem 5.2). Thus cubic composition incurs a multiplicative overhead $2 T^*(m, \delta) / m \in [1.4518, \, 2.0000]$ in matrix multiplications.
2. **(Burn-in Regime: $\delta \to 0^+$, Fixed Target Error $\epsilon \in (0, 1/2)$):**
   Comparing $m_{\mathrm{comp}}(\delta, \epsilon)$ (Theorem 3.2(3)) and $m^*(\delta, \epsilon)$ (Theorem 5.5(1)) as $\delta \to 0^+$ yields
   $$
   \frac{\log_2 \lambda_8}{3 \log_2(3\sqrt{3}/2)} \;\le\; \frac{T^*(m^*(\delta, \epsilon), \delta)}{m^*(\delta, \epsilon)} \;\le\; \frac{1}{\log_2(3\sqrt{3}/2)} + o(1),
   $$
   numerically $[0.66560, \, 0.72599]$ (multiplicative overhead $2 T^* / m \in [1.3312, \, 1.4520]$ in matrix multiplications).

**Proof.**
For (1), the upper bound $T^*(m, \delta) \le m$ is Theorem 6.3. For the lower bound, $\epsilon_{2T}^{\mathrm{comp}}(\delta) \le \epsilon_m^*(\delta)$ implies, by Theorem 3.2(2) and Theorem 5.5(2), $C_3(\delta) 2^T + O(1) \ge c_1(\delta) 56^{m/8}$, so $T \ge \frac{\log_2 56}{8} m - O_\delta(1)$.

For (2), with fixed $\epsilon \in (0, 1/2)$ and $\delta \to 0^+$, we have $m^* = m^*(\delta, \epsilon) \in [(1 - o(1))\log_2(1/\delta), \, (\frac{3}{\log_2 \lambda_8} + o(1))\log_2(1/\delta)]$ by Theorem 5.5(1), while $T_{\mathrm{comp}}(\delta, \epsilon) = (\frac{1}{\log_2(3\sqrt{3}/2)} + o(1))\log_2(1/\delta)$ by Theorem 3.2(3). Taking the ratio yields (2). $\blacksquare$

---

## 7. Remaining Open Frontier and Independent Certification Summary

### Exact Status of All Three Open Problems

- **Problem 6.4 (Completely Resolved):** Disproved unconditionally for all $m \ge 1$ and all $\delta \in (0, 1)$ via the universal affine Virial identity (Theorem 2.1), exact rational closed-form counterexamples for $m = 1, 2$ and all symmetric discrete $\ell^2$ grids (Theorem 2.2), and non-existence of minimizers in unclosed $\Pi_{2^3}^*$ (Theorem 2.3).
- **Problem 6.3 (Sharp Scaling and Tight Constants Resolved; Narrow Exact-Constant Gap Remaining):** We establish the exact doubly-exponential / log-log scaling $m^*(\delta, \epsilon) = \Theta(\log(1/\delta) + \log\log(1/\epsilon))$, prove sharp universal lower bounds $A^* \ge 1$ and $B^* \ge 1$, and prove constructive upper bounds $A^* \le \frac{3}{\log_2 \lambda_8} < 1.09072$ and $B^* \le \frac{8}{\log_2 56} < 1.37757$. Determining the exact limiting constants $A^* \in [1, 1.09072]$ and $B^* \in [1, 1.37757]$ (and in particular deciding whether any non-composite circuit in $\Pi_{2^m}^*$ achieves $A^* = 1$ or $B^* = 1$, i.e., $\log(1/\epsilon_m^*) = \Omega_\delta(2^m)$) remains open. Note that proving any lower bound $B^* > 1$ or $A^* > 1$ would require establishing a nonscalar multiplicative complexity lower bound $(1 + c)\log_2 D$ for an explicit low-height univariate approximation problem, a deep barrier closely aligned with open lower-bound questions in algebraic complexity theory.
- **Problem 6.5 (Completely Resolved in Scaling and Universal Bounds; Narrow Constant Gap Inherited from Problem 6.3):** We prove the doubly-exponential separation $\epsilon_{2T}^* \le (\epsilon_{2T}^{\mathrm{comp}})^{\Omega(1.36778^T)}$, the exact small-$m$ relations ($m = 2, 3, 4$), the unconditional global bound $T^*(m, \delta) \le m$ for all $m \ge 1, \delta \in (0, 1)$, and the tight linear bounds $T^*(m, \delta)/m \in [0.7259, 1]$ (high accuracy) and $[0.6656, 0.7260]$ (burn-in).

### Mapping to `verify.py` Certification Suites

Running `python3 verify.py` (which enforces `__debug__` and uses pure Python 3 stdlib with zero floating-point trust in certifications) executes $7$ deterministic suites:
- **Check 1:** Exact `Fraction` verification of Theorem 1.1 ($\Pi_{2^1}^* = \Pi_2$, $\Pi_{2^2}^* = \Pi_4$, zero-sqrt degree-$8$ evaluation in $\Pi_{2^3}^*(\mathbb{Q})$ on $P_{5,4}, P_{4,5}, H_4 + 10^{-3} x^8$, and absence of degree $7$ from $\Pi_{2^3}^*(\mathbb{C})$).
- **Check 2:** Exact `Fraction` polynomial identity proofs for Theorem 2.2 ($m = 1, 2$ continuous $L^2$ and discrete $\ell^2$) and exact `Fraction` verification of the Virial and signed-bias identities of Theorem 2.1 for degrees $1, 3, 5, 7$.
- **Check 3:** Exact `Fraction` polynomial factorizations of Theorem 3.1, exact interval bounds on $F(1/20)$, $F^3(1/20)$, $F(1/4)$, $(63/25)^3 > 16$, and $55$-digit verification of the Bottcher equation $C_3(F(\delta)) = 2 C_3(\delta)$.
- **Check 4:** Exact Wallis monotonicity check, analytic Case B2 verification for $m \ge 22$, and $60$-subinterval directed-rounding integer-interval covering certifying Theorem 6.3 for all $m \in \{3, \dots, 21\}$.
- **Check 5a:** Exact `Fraction` certification of Rubensson's quadratic fixed point (Proposition 5.1) and $P_{5,4}, P_{4,5}$ Taylor/contraction constants (Theorem 5.2).
- **Check 5b:** Directed-rounding integer-interval Krawczyk certification of $Q_0^*$, $R^*$, $C_1 \le 7.6$, $C_{\mathrm{eff}} \le 3.2$, and the $32$-matmul quadratic bridge (Theorem 5.3).
- **Check 5c:** Directed-rounding integer-interval Krawczyk certification of the $m = 4$ order-$(8, 7)$ scheme $p_{8,7} \in \Pi_{2^4}^*(\mathbb{R})$ and explicit contraction bounds $M_+ < 20$, $M_- < 200$ (Theorem 5.4).
