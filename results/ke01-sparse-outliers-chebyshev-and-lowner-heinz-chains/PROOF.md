# Breaking the $O(Nk)$ Barrier and Closing Uniformly Sparse Regimes for KE-01 (Simons 2026 Problem 2.5)

## Executive Summary and Honest Scope

We study OpenProblemsInNLA **KE-01** (Simons Institute Workshop 2026, Problem 2.5, Amsel et al. [1]): given a nonsingular sparse matrix $A \in \mathbb{R}^{n \times n}$ with $N = \operatorname{nnz}(A)$ nonzero entries (direct entry access allowed), $b \in \mathbb{R}^n \setminus \{0\}$, $\varepsilon \in (0, 1/2)$, $k \in \{0, \dots, n-1\}$, $\kappa \ge 1$ satisfying the singular-tail-ratio promise
$$\frac{\sigma_{k+1}(A)}{\sigma_n(A)} \le \kappa,$$
and any fixed attained square matrix-multiplication exponent $\omega_0 > 2$, compute $\hat{x} \in \mathbb{R}^n$ satisfying $\|A\hat{x} - b\|_2 \le \varepsilon \|b\|_2$ with probability at least $0.99$ in exact arithmetic (Real-RAM). The canonical KE-01 target bound is
$$C\bigl(k^{\omega_0} + N \kappa\bigr)\bigl[1 + \log(n \kappa_2(A)/\varepsilon)\bigr]^q$$
for universal constants $C, q$ independent of the input.

**Honest status statement.** Universal KE-01 for all arbitrary sparse matrices, all $\kappa \ge 1$, and all $\omega_0 > 2$ remains open. However, this paper establishes four strict, publication-grade advances over the entire known frontier (Holden 2026-09-12 [2], Derezi\'nski-Sidford SODA 2026 [3], and Liu-Nguyen-Peng-Yang 2026 [4]):

1. **Unconditional sub-$O(Nk)$ solver for all arbitrary sparse non-flat matrices (Theorem 1).** Using a sparse primal-dual preconditioning chain with a super-exponential sketch-dimension schedule, we achieve
   $$\widetilde{O}\!\left(k^{\omega_0} + \kappa \sqrt{n}\, N^{3/4} + \kappa \sqrt{n}\, k^{3/2}\right)$$
   exact arithmetic operations for *every* nonsingular sparse matrix $A \in \mathbb{R}^{n \times n}$, with *no* row-sparsity assumption, *no* flat-tail assumption, *no* $n^{o(1)}$ overhead, arbitrary $\kappa \ge 1$, and arbitrary $\kappa_2(A)$. Throughout, $\widetilde{O}(\cdot)$ hides only a fixed power of $1 + \log(n \kappa_2(A)/\varepsilon)$. This unconditionally beats the deterministic $O(N(k + \kappa))$ Krylov/Holden baseline whenever $k \gg \kappa \sqrt{n} N^{-1/4}$ (for $N = \Theta(n)$ and $\kappa = O(1)$, for all $k \gg n^{1/4}$ up to $n$).

2. **Doubly-exponential fixed-operator Chebyshev ridge chain (Theorem 2).** Replacing inexact recursive PAGD on an $O(\sqrt{\log n})$-level schedule by a fixed SPD rational Chebyshev operator chain along a doubly-exponential subsequence of a power-of-4 geometric ridge grid (depth $O(\log \log n)$), with static-index query-lazy active vectors, zero-floor Rademacher JL ridge-score estimation, Markov $K$-draw sampling, and sparser-orientation selection ($A^\top A$ vs. $A A^\top$), we achieve
   $$\widetilde{O}\!\left(k^{\omega_0} + N\kappa + \kappa \sqrt{\frac{n}{k}}\bigl(\min(W_k(A), W_k(A^\top)) + k^2\bigr)\right)$$
   exact arithmetic operations, where $W_k(A)$ is the sum of the $k$ largest row supports of $A$. This simultaneously eliminates all four structural restrictions of Liu-Nguyen-Peng-Yang [4]: it removes the $n^{o(1)}$ factor in favor of a fixed polylogarithm, generalizes from $\kappa = O(1)$ to arbitrary $\kappa \ge 1$, removes the polynomial-conditioning restriction $\kappa_2(A) \le \operatorname{poly}(n)$, replaces $\omega + \eta$ by exact $\omega_0$, and replaces $ns$ by $N$ plus the orientation-minimized top-$k$ support sum. In particular, for classical matrix multiplication ($\omega_0 = 3$) and $\kappa = O(1)$, Theorem 2 **completely attains the exact KE-01 target** $\widetilde{O}(k^3 + N)$ for all matrices with $\min(W_k(A), W_k(A^\top)) \le N \sqrt{k/n}$ (which includes all uniform row- or column-sparse matrices and Holden's Gram-fill family).

3. **L\"owner-Heinz powered ridge preconditioning with exact rational quadrature (Theorem 3).** To break the $\sqrt{n/k}\cdot k^2$ endpoint barrier for $\omega_0 < 3$, we introduce an implicit $p$-th power ridge endpoint for any fixed integer $p \ge 2$. Without ever forming $H^p = (A^\top A)^p$ explicitly, we estimate ridge leverage scores of $C_p$ ($C_p^\top C_p = H^p$) at ridge $\alpha_p = \Theta(n \kappa^{2p}/k)$ via implicit matrix-vector products, sample $\widetilde{O}(k)$ rows of $C_p$ into a sparse endpoint matrix $B^{(p)}$ whose nonzeros and extraction cost are bounded by a $p$-hop sparsity vector $v^{(p)}$, apply L\"owner-Heinz operator monotonicity ($t \mapsto t^{1/p}$) to obtain $((B^{(p)})^\top B^{(p)} + \alpha_p I)^{1/p} \approx H + \alpha_p^{1/p} I$ at the compressed ridge $\nu_L = \alpha_p^{1/p} = \Theta(\kappa^2 (n/k)^{1/p})$, and implement the inverse $p$-th root in pure exact rational arithmetic via a Poisson-summation trapezoidal quadrature $R_p(x) = c_p \sum_{j=-J_-}^{J_+} r^{(p-1)j}/(x + r^{pj})$ with $r = 1 + 1/p$. This reduces the endpoint call count from $\kappa (n/k)^{1/2}$ to $\kappa (n/k)^{1/(2p)}$ and yields
   $$\widetilde{O}\!\left(k^{\omega_0} + N\kappa + \kappa \left(\frac{n}{k}\right)^{\frac{1}{2p}}\!\left(W_k(A) + \min\!\left(W_k^{(p)}(A) + \frac{k}{n} S^{(p)}(A),\, kN\right) + k^2\right)\right).$$

4. **Complete KE-01 closure across bounded-degree and uniformly sparse regimes (Theorem 4 and Corollaries 4.1-4.3).** Combining CGLS, dense elimination, and Theorems 1-3 yields:
   - **Full KE-01 closure $\widetilde{O}(k^{\omega_0} + N)$** for *every* attained $\omega_0 > 2$ (even $\omega_0 \to 2^+$) on all bounded-degree matrices ($d = \operatorname{polylog}(n)$, arbitrary non-flat tail with $\kappa = O(1)$, arbitrary $\kappa_2(A)$).
   - **Full KE-01 closure $\widetilde{O}(k^{\omega_0} + N)$** for *every* $\omega_0 \ge 2.4$ (including Strassen $\omega_0 = \log_2 7 \approx 2.807$ and classical $\omega_0 = 3$) across **100% of the entire uniform-sparsity exponent plane** $d = n^x, k = n^y$ ($0 \le x, y \le 1$, $N = \Theta(nd)$) with $\kappa = O(1)$.
   - At the current asymptotic world-record exponent $\omega_0 = 2.371339$ [5], the exact worst-case exponent excess over KE-01 across the entire $(x, y) \in [0,1]^2$ plane drops by **14.8x**, from $\frac{3 - \omega_0}{2\omega_0} \approx 0.13255$ (Liu-Nguyen-Peng-Yang [4]) down to $\frac{12 - 5\omega_0}{8\omega_0 - 3} \approx 0.00897$ (localized strictly near $x_* \approx 0.3363, y_* \approx 0.5635$).

| Method | Matrix class | Tail $\kappa$ | Overhead | Exact arithmetic bound |
| :--- | :--- | :--- | :--- | :--- |
| CGLS / Holden [2, Thm 2.1] | General sparse | Any $\kappa \ge 1$ | $\log(2/\varepsilon)$ | $O(N \min\{n, k + 1 + \kappa \log(2/\varepsilon)\})$ |
| Holden [2, Thm 4.1] | Explicit SPD, exact flat tail | $\kappa = 1$ (exact) | $\operatorname{polylog}$ | $\widetilde{O}(k^{\omega_0} + N)$ |
| Derezi\'nski-Sidford [3, Thm 29] | General (dense-oriented) | Any $\kappa \ge 1$ | $\operatorname{polylog}$ | $\widetilde{O}(k^{\omega_0} + n^2 \kappa)$ |
| Liu-Nguyen-Peng-Yang [4, Thm 1.1] | Row-sparse $s$, $\kappa_2 \le \operatorname{poly}(n)$ | $\kappa = O(1)$ | $n^{o(1)} \operatorname{polylog}$ | $n^{o(1)}\widetilde{O}(k^{\omega+\eta} + ns + \sqrt{n/k}\,k^2)$ (bits) |
| **Theorem 1 (this work)** | **General arbitrary sparse** | **Any $\kappa \ge 1$** | **Fixed $\operatorname{polylog}$** | $\widetilde{O}(k^{\omega_0} + \kappa \sqrt{n}\,N^{3/4} + \kappa \sqrt{n}\,k^{3/2})$ |
| **Theorem 2 (this work, $p=1$)** | **General sparse ($W_k = \min(W_k(A), W_k(A^\top))$)** | **Any $\kappa \ge 1$** | **Fixed $\operatorname{polylog}$** | $\widetilde{O}(k^{\omega_0} + N\kappa + \kappa \sqrt{n/k}(W_k + k^2))$ |
| **Theorem 3 (this work, $p \ge 2$)** | **General sparse (uniform $d$ shown)** | **Any $\kappa \ge 1$** | **Fixed $\operatorname{polylog}$** | $\widetilde{O}(k^{\omega_0} + N\kappa + \kappa(n/k)^{1/(2p)}(k \min(d^p, n) + k^2))$ |

---

## 1. Problem Model, Notation, and External Primitives

Let $A \in \mathbb{R}^{n \times n}$ be nonsingular with singular values $\sigma_1 \ge \cdots \ge \sigma_n > 0$, condition number $\kappa_2(A) = \sigma_1/\sigma_n$, and $N = \operatorname{nnz}(A) \ge n$. Put $H = A^\top A$ with eigenvalues $\lambda_i = \sigma_i^2$. For $M \in \mathbb{S}_{++}^{q \times q}$ (symmetric positive definite), write $\|v\|_M = (v^\top M v)^{1/2}$, $X \preceq Y$ for the Loewner order ($Y - X$ PSD), and $X \approx_c Y$ for $c^{-1} Y \preceq X \preceq c Y$. Write
$$\Sigma_r(A) := \frac{1}{r} \sum_{i = r+1}^n \sigma_i(A)^2 \qquad (1 \le r < n).$$
Under the KE-01 promise $\sigma_{k+1}/\sigma_n \le \kappa$, for every $r \ge k$ we have
$$\Sigma_r(A) \le \frac{n - r}{r} \sigma_{k+1}^2 \le \frac{n \kappa^2}{r} \sigma_n^2.$$

We count exact field operations ($+, -, \times, /$), order comparisons, array indexing, and independent uniform Rademacher/integer coin draws in the Real-RAM model. Every algorithm below is completely free of square roots, transcendental functions, and Gaussian samplers: all scalar weights, Chebyshev coefficients, ridge shifts, and quadrature nodes are exact rational functions of the inputs and integer powers. Let $\omega_0 > 2$ denote a fixed attained exponent of an exact square matrix-multiplication algorithm. Write
$$L_{\mathrm{in}} := 1 + \log\!\left(\frac{n \kappa_2(A)}{\varepsilon}\right).$$
Throughout, $\widetilde{O}(f)$ denotes $O(f \cdot L_{\mathrm{in}}^q)$ for an input-independent constant $q$ (depending at most on fixed $\omega_0$ and fixed integer $p$).

We rely on three standard, primary-source algorithmic/probabilistic primitives:
- **(P1) Sparse Oblivious Subspace Embeddings (Nelson-Nguyen [6, Thm 9]; Cohen [7, Thm 4.2]).** For $\epsilon, \delta \in (0, 1/2)$ and $r \ge 1$, a sparse embedding matrix $S \in \mathbb{R}^{s \times n}$ with $s = O((r + \log(1/(\delta\epsilon)))/\epsilon^2)$ rows and $b = O(\log^2(r/(\delta\epsilon))/\epsilon + \log^3(r/(\delta\epsilon)))$ random $\pm 1/\sqrt{b}$ entries per column (placed without replacement) has $(\epsilon, \delta, r, 16\log(r/(\delta\epsilon)))$-OSE moments: for every $U \in \mathbb{R}^{n \times r}$ with orthonormal columns, $\mathbb{E}\|U^\top S^\top S U - I_r\|_2^\ell < \epsilon^\ell \delta$. As in Derezi\'nski-Sidford [3, Lemma 12], $(\epsilon, \delta, 2r, \ell)$-OSE moments imply that with probability at least $1 - \delta$, $A^\top S^\top S A + \nu I \approx_{1 + 6\epsilon} A^\top A + \nu I$ for all $\nu \ge \Sigma_r(A)$ (for $\epsilon \le 0.1$). To avoid $\sqrt{b}$, we store the unnormalized $\pm 1$ matrix $\widetilde{S} = \sqrt{b}\, S$ and fold the integer factor $b$ into the ridge shift $\nu \mapsto b\nu$.
- **(P2) Matrix Bernstein Ridge Leverage Sampling (Tropp [8, Thm 1.6]; Cohen-Musco-Musco [9, Thm 1]).** Let $C \in \mathbb{R}^{n \times n}$, $\alpha > 0$, $M_\alpha = C^\top C + \alpha I$, and $\tau_r(\alpha) = c_r^\top M_\alpha^{-1} c_r$ where $c_r^\top$ is row $r$ of $C$. Let $u_r \ge \tau_r(\alpha)$ for all $r \in [n]$, set $p_r = \min\{1, C_s u_r \log(2n/\delta)\}$ for a universal constant $C_s$, and round each $p_r$ up to the nearest inverse power of $4$:
  $$p_r' := 4^{-\lfloor \log_4(1/p_r) \rfloor} \in [p_r, \min\{1, 4 p_r\}].$$
  Independently include row $r$ with probability $p_r'$ and scale it by $1/\sqrt{p_r'} = 2^{\lfloor \log_4(1/p_r) \rfloor}$ (an exact integer power of $2$) to form $B$. Then with probability at least $1 - \delta$,
  $$\|M_\alpha^{-1/2}(B^\top B - C^\top C) M_\alpha^{-1/2}\|_2 \le \frac{1}{2}, \qquad \text{hence} \qquad \frac{1}{2}(C^\top C + \alpha I) \preceq B^\top B + \alpha I \preceq \frac{3}{2}(C^\top C + \alpha I).$$
- **(P3) Unpivoted Recursive Block Schur SPD Inversion (Bunch-Hopcroft [10]).** For any explicitly given SPD matrix $W \in \mathbb{S}_{++}^{m \times m}$, partitioning $W = \begin{pmatrix} P & Q \\ Q^\top & R \end{pmatrix}$ into halves yields SPD $P$ and SPD Schur complement $S = R - Q^\top P^{-1} Q$, so the block inverse formula requires no pivoting and no division by zero. With the attained $O(m^{\omega_0})$ matrix-multiplication algorithm, the recurrence $I(m) = 2 I(\lceil m/2 \rceil) + O(m^{\omega_0})$ gives exact inversion of $W$ in $O(m^{\omega_0})$ field operations.

---

## 2. Exact-Arithmetic Core Primitives

We now prove six completely self-contained exact-arithmetic lemmas used across Theorems 1-3.

### Lemma 2.1 (Scale-Invariant Normalization)
Given nonsingular sparse $A \in \mathbb{R}^{n \times n}$ and $b \ne 0$, let $M_1 := \max_{i,j} |A_{ij}| > 0$. Setting $\bar{A} = A / M_1$ and $\bar{b} = b / M_1$ takes $O(N)$ operations, leaves $x_* = A^{-1} b$ and relative residuals $\|\bar{A}\hat{x} - \bar{b}\|_2 / \|\bar{b}\|_2 = \|A\hat{x} - b\|_2 / \|b\|_2$ unchanged, preserves $\kappa_2(\bar{A}) = \kappa_2(A)$ and $\sigma_{k+1}(\bar{A})/\sigma_n(\bar{A})$, and guarantees deterministically
$$1 \le \sigma_1(\bar{A}) \le n, \qquad \frac{1}{n^2 \kappa_2(A)^2} \le \sigma_n(\bar{A})^2 \le n^2.$$

*Proof.* Since $M_1 = |A_{i_0 j_0}| = |e_{i_0}^\top A e_{j_0}| \le \|A\|_2 = \sigma_1(A)$ and $\|A\|_2 \le \|A\|_F \le \sqrt{N} M_1 \le n M_1$, dividing by $M_1$ yields $1 \le \sigma_1(\bar{A}) \le n$. Dividing by $\kappa_2(A)$ gives $\sigma_n(\bar{A}) = \sigma_1(\bar{A})/\kappa_2(A) \ge 1/\kappa_2(A) \ge 1/(n \kappa_2(A))$, and squaring yields the claim. $\square$

Hereafter we assume $A$ has been normalized by Lemma 2.1 so that $1 \le \sigma_1(A) \le n$. Every scale in $[n^{-2}\kappa_2(A)^{-2}, n^2]$ is then within a factor of $4$ of an exact rational square $n^2 \cdot 4^{-j}$ with $0 \le j \le \lceil \log_4(n^4 \kappa_2(A)^2) \rceil$, avoiding any dependence on $\log \|A\|_F$.

### Lemma 2.2 (Exact Zero-Floor Rademacher JL Ridge-Score Estimator)
Let $C \in \mathbb{R}^{n \times n}$, let $\alpha = \rho^2$ with $\rho \in \mathbb{Q}_{>0}$, and let $M_\alpha = C^\top C + \alpha I$. Suppose we have a routine that, given $g \in \mathbb{R}^n$, computes $\hat{x}$ satisfying $\|\hat{x} - M_\alpha^{-1} g\|_{M_\alpha} \le \frac{1}{20n} \|M_\alpha^{-1} g\|_{M_\alpha}$ with probability at least $1 - \delta_{\mathrm{sol}}$. Let $q = \lceil 96 \ln(4n/\delta) \rceil$, draw independent uniform Rademacher pairs $(r_{t,1}, r_{t,2}) \in \{-1, +1\}^{n} \times \{-1, +1\}^n$ for $t \in [q]$, form $g_t = C^\top r_{t,1} + \rho r_{t,2}$, invoke the solver to obtain $\hat{x}_t$, and set
$$u_r := \frac{2}{q} \sum_{t=1}^q (e_r^\top C \hat{x}_t)^2 \qquad (r \in [n]).$$
Then with probability at least $1 - \delta/2 - q \delta_{\mathrm{sol}}$, every row $r \in [n]$ satisfies
$$\tau_r(\alpha) \le u_r \le 3 \tau_r(\alpha).$$
The routine uses $q$ solver calls, $q$ applications of $C$ and $C^\top$, and $O(qn)$ vector operations, using only exact field operations.

*Proof.* Put $C_\alpha = \begin{pmatrix} C \\ \rho I_n \end{pmatrix} \in \mathbb{R}^{2n \times n}$, so $M_\alpha = C_\alpha^\top C_\alpha$. For row $r$ of $C$, put $c_r^\top = e_r^\top C$ and $v_r = C_\alpha M_\alpha^{-1} c_r \in \mathbb{R}^{2n}$; then $\|v_r\|_2^2 = c_r^\top M_\alpha^{-1} c_r = \tau_r(\alpha)$. Let $r_t = (r_{t,1}, r_{t,2}) \in \{-1,+1\}^{2n}$. For any unit vector $v \in \mathbb{R}^{2n}$, the scalar $Z_t = r_t^\top v$ is $1$-sub-Gaussian ($\mathbb{E}[e^{s Z_t}] = \prod_i \cosh(s v_i) \le e^{s^2/2}$) with $\mathbb{E}[Z_t^2] = 1$ and $\mathbb{E}[Z_t^4] = \sum_i v_i^4 + 3 \sum_{i \ne j} v_i^2 v_j^2 \le 3$. For the upper tail, using an independent $g \sim \mathcal{N}(0,1)$, for $\lambda \in (0, 1/2)$ we have $\mathbb{E}[e^{\lambda Z_t^2}] = \mathbb{E}_{Z_t, g}[e^{\sqrt{2\lambda} g Z_t}] \le \mathbb{E}_g[e^{\lambda g^2}] = (1 - 2\lambda)^{-1/2}$, so optimizing $\lambda$ gives $\Pr[\frac{1}{q}\sum_{t=1}^q Z_t^2 \ge 1 + \eta] \le ((1+\eta)e^{-\eta})^{q/2} \le e^{-q\eta^2/6}$ for $\eta \in (0, 1/2)$. For the lower tail, $e^{-\lambda u} \le 1 - \lambda u + \frac{1}{2}\lambda^2 u^2$ for all $u \ge 0, \lambda > 0$ gives $\mathbb{E}[e^{-\lambda Z_t^2}] \le 1 - \lambda + \frac{3}{2}\lambda^2 \le e^{-\lambda + \frac{3}{2}\lambda^2}$, so optimizing $\lambda = \eta/3$ yields $\Pr[\frac{1}{q}\sum_{t=1}^q Z_t^2 \le 1 - \eta] \le e^{-q\eta^2/6}$. Setting $\eta = 1/4$ and applying a union bound over all $n$ rows $v_r / \|v_r\|_2$ (rows with $\tau_r(\alpha) = 0$ satisfy $c_r = 0$, hence $u_r = 0 = \tau_r(\alpha)$ deterministically) shows that with probability at least $1 - 2n e^{-q/96} \ge 1 - \delta/2$,
$$\frac{3}{4} \tau_r(\alpha) \le \frac{1}{q}\sum_{t=1}^q (v_r^\top r_t)^2 \le \frac{5}{4} \tau_r(\alpha) \qquad \forall r \in [n].$$
Condition on this event and on all $q$ solves succeeding (failure probability at most $q \delta_{\mathrm{sol}}$). Let $x_t = M_\alpha^{-1} g_t = M_\alpha^{-1} C_\alpha^\top r_t$; then $c_r^\top x_t = v_r^\top r_t$. Since $C_\alpha M_\alpha^{-1} C_\alpha^\top$ is an orthogonal projector, $\|x_t\|_{M_\alpha} = \|M_\alpha^{-1/2} C_\alpha^\top r_t\|_2 \le \|r_t\|_2 = \sqrt{2n} \le 2n$. Hence the solve error $e_t = \hat{x}_t - x_t$ obeys $\|e_t\|_{M_\alpha} \le \frac{1}{20n} (2n) = \frac{1}{10}$. By Cauchy-Schwarz,
$$|c_r^\top e_t| = |(M_\alpha^{-1/2} c_r)^\top (M_\alpha^{1/2} e_t)| \le \sqrt{\tau_r(\alpha)}\, \|e_t\|_{M_\alpha} \le \frac{1}{10}\sqrt{\tau_r(\alpha)}.$$
Define $a_r, d_r \in \mathbb{R}^q$ by $(a_r)_t = q^{-1/2} c_r^\top x_t$ and $(d_r)_t = q^{-1/2} c_r^\top e_t$. Then $\|a_r\|_2 \in [\frac{\sqrt{3}}{2}\sqrt{\tau_r(\alpha)}, \frac{\sqrt{5}}{2}\sqrt{\tau_r(\alpha)}]$ and $\|d_r\|_2 \le \frac{1}{10}\sqrt{\tau_r(\alpha)}$. By the triangle inequality,
$$\left(\frac{\sqrt{3}}{2} - \frac{1}{10}\right)^2 \tau_r(\alpha) \le \|a_r + d_r\|_2^2 \le \left(\frac{\sqrt{5}}{2} + \frac{1}{10}\right)^2 \tau_r(\alpha).$$
Since $(\frac{\sqrt{3}}{2} - 0.1)^2 > 0.58$ and $(\frac{\sqrt{5}}{2} + 0.1)^2 < 1.49$, multiplying by $2$ gives $1.16\,\tau_r(\alpha) \le u_r \le 2.98\,\tau_r(\alpha)$. $\square$

### Lemma 2.3 (Exact Rational Chebyshev Fixed SPD Operator)
Let $M, Z \in \mathbb{S}_{++}^{m \times m}$ and let rational endpoints $0 < \alpha < \beta$ satisfy $\alpha I \preceq Z^{1/2} M Z^{1/2} \preceq \beta I$. Put $\kappa = \beta/\alpha$, $d = (\beta + \alpha)/2$, $c = (\beta - \alpha)/2$, and let $\gamma_0 = 1$, $\gamma_1 = d/c$, $\gamma_{t+1} = 2(d/c)\gamma_t - \gamma_{t-1}$, $\omega_{t+1} = 2 d \gamma_t / (c \gamma_{t+1})$ for $t \ge 1$. For any $q \ge 1$ and $y \in \mathbb{R}^m$, define $x_0 = 0$, $x_1 = d^{-1} Z y$, and
$$x_{t+1} = \omega_{t+1}\!\left(x_t + \frac{1}{d} Z(y - M x_t)\right) + (1 - \omega_{t+1}) x_{t-1} \qquad (1 \le t \le q - 1).$$
Then there exists a fixed SPD linear operator $Z_{\mathrm{out}} = Z^{1/2} p_q(Z^{1/2} M Z^{1/2}) Z^{1/2}$ such that $x_q = Z_{\mathrm{out}} y$ for all $y \in \mathbb{R}^m$, and
$$(1 - \vartheta) M^{-1} \preceq Z_{\mathrm{out}} \preceq (1 + \vartheta) M^{-1}, \qquad \vartheta := 2 \left(\frac{\sqrt{\kappa} - 1}{\sqrt{\kappa} + 1}\right)^q.$$
In particular, taking $q = \lceil \frac{1}{2}\sqrt{\kappa}\ln(2/\vartheta_0) \rceil$ achieves error at most $\vartheta_0 \in (0, 1)$; taking $q = \lceil \sqrt{\kappa} \rceil$ achieves $\vartheta \le 2 e^{-2} < 1/2$. The recurrence uses $q$ applications of $Z$, $q - 1$ applications of $M$, and only exact rational scalars.

*Proof.* Set $Q_t(z) = T_t((d - z)/c)/T_t(d/c)$, where $T_t$ is the $t$-th Chebyshev polynomial of the first kind. By $T_{t+1}(u) = 2 u T_t(u) - T_{t-1}(u)$ with $u = (d - z)/c$ and $\gamma_t = T_t(d/c)$, we have $1 + \gamma_{t-1}/\gamma_{t+1} = \omega_{t+1}$ and
$$Q_{t+1}(z) = \omega_{t+1}\!\left(1 - \frac{z}{d}\right) Q_t(z) + (1 - \omega_{t+1}) Q_{t-1}(z), \qquad Q_0(z) = 1,\; Q_1(z) = 1 - \frac{z}{d}.$$
Multiplying the iterate recurrence on the left by $M$ and subtracting from $y$ shows by induction that $r_t := y - M x_t$ satisfies $r_t = Z^{-1/2} Q_t(Z^{1/2} M Z^{1/2}) Z^{1/2} y$. Since $Q_t(0) = 1$, $p_t(z) := (1 - Q_t(z))/z$ is a polynomial of degree $t - 1$ satisfying $M x_t = y - r_t = M Z^{1/2} p_t(Z^{1/2} M Z^{1/2}) Z^{1/2} y$, whence $x_q = Z_{\mathrm{out}} y$ with $Z_{\mathrm{out}} = Z^{1/2} p_q(Z^{1/2} M Z^{1/2}) Z^{1/2}$. On $[\alpha, \beta]$, $|1 - z p_q(z)| = |Q_q(z)| \le 2 ((\sqrt{\kappa}-1)/(\sqrt{\kappa}+1))^q = \vartheta$ (standard Chebyshev minimax bound; see [2, Proof of Thm 2.1]). Hence $(1-\vartheta) z^{-1} \le p_q(z) \le (1+\vartheta) z^{-1}$ for all $z \in [\alpha, \beta]$; conjugating by $Z^{1/2}$ gives $(1-\vartheta) M^{-1} \preceq Z_{\mathrm{out}} \preceq (1+\vartheta) M^{-1}$ and positive definiteness whenever $\vartheta < 1$. Finally, $\ln((\sqrt{\kappa}+1)/(\sqrt{\kappa}-1)) \ge 2/\sqrt{\kappa}$ gives $\vartheta \le 2 e^{-2q/\sqrt{\kappa}}$. $\square$

### Lemma 2.4 (Exact Rational Poisson-Summation Quadrature for $x^{-1/p}$)
Fix an integer $p \ge 2$, let $r = 1 + 1/p \in \mathbb{Q}$, and let $h = p \ln(1 + 1/p) \in [2 \ln(3/2), 1)$. Let $c_p \in \mathbb{Q}_{>0}$ be a fixed rational approximation satisfying
$$0.99\, \frac{h \sin(\pi/p)}{\pi} \le c_p \le 1.01\, \frac{h \sin(\pi/p)}{\pi}.$$
For any $M \ge 1$, set $J_- = 12$ and $J_+ = \lceil \log_2 M \rceil + 8 p$, and define the rational function
$$R_p(x) := c_p \sum_{j = -J_-}^{J_+} \frac{r^{(p-1)j}}{x + r^{pj}}.$$
Then $R_p$ has $J_- + J_+ + 1 = O(p + \log M)$ positive rational terms and satisfies
$$0.95\, x^{-1/p} \le R_p(x) \le 1.05\, x^{-1/p} \qquad \forall x \in [1, M].$$

*Proof.* Set $\theta = 1/p \in (0, 1/2]$ and $f_x(u) = e^{(1-\theta) u}/(x + e^u)$ for $x > 0$. Substituting $t = e^u$ gives the exact Mellin/Euler identity $\int_{-\infty}^\infty f_x(u)\, du = \int_0^\infty t^{-\theta}/(x + t)\, dt = x^{-\theta}\pi/\sin(\pi \theta)$. Its Fourier transform is
$$\widehat{f}_x(\xi) = \int_{-\infty}^\infty f_x(u) e^{-2\pi i \xi u}\, du = x^{-\theta - 2\pi i \xi} \frac{\pi}{\sin(\pi(\theta + 2\pi i \xi))},$$
which decays exponentially as $|\xi| \to \infty$ since $|\sin(\pi\theta + 2\pi^2 i \xi)| = (\sin^2(\pi\theta) + \sinh^2(2\pi^2 \xi))^{1/2} \ge \sinh(2\pi^2 |\xi|)$. By the Poisson summation formula, noting $e^{jh} = r^{pj}$ and $e^{(1-\theta)jh} = r^{(p-1)j}$,
$$\frac{h \sin(\pi\theta)}{\pi} \sum_{j = -\infty}^{\infty} \frac{r^{(p-1)j}}{x + r^{pj}} = x^{-\theta} \left(1 + \sum_{m \ne 0} x^{-2\pi i m/h} \frac{\sin(\pi\theta)}{\sin(\pi\theta + 2\pi^2 i m/h)}\right).$$
Since $h < 1$, we have $2\pi^2/h > 2\pi^2 > 19.7$, so the aliasing error is bounded for all $x > 0$ by
$$\sum_{m \ne 0} \frac{1}{\sinh(2\pi^2 |m|/h)} \le \frac{2}{\sinh(19.7) - 1} < 2 \times 10^{-8}.$$
For the left truncation ($j \le -J_- - 1$), $x \ge 1$ gives $x^{-1} \le x^{-\theta}$, and $r^{p-1} = (1 + 1/p)^{p-1} \ge 3/2$ gives
$$\frac{h \sin(\pi\theta)}{\pi} \sum_{j = -\infty}^{-13} \frac{r^{(p-1)j}}{x + r^{pj}} \le \frac{h \sin(\pi\theta)}{\pi x} \frac{r^{-13(p-1)}}{1 - r^{-(p-1)}} \le \frac{1}{\pi} \cdot \frac{(3/2)^{-13}}{1/3} x^{-\theta} < 0.005\, x^{-\theta}.$$
For the right truncation ($j \ge J_+ + 1$), $r^p = (1 + 1/p)^p \ge 9/4 > 2$ gives $r^{-J_+} = (r^p)^{-J_+/p} < 2^{-J_+/p} \le 2^{-8} M^{-1/p} = \frac{1}{256} M^{-\theta}$. Using $1 - r^{-1} = 1/(p+1)$ and $(p+1) h \sin(\pi/p)/\pi \le (p+1)/p \le 3/2$, for all $x \in [1, M]$ we have
$$\frac{h \sin(\pi\theta)}{\pi} \sum_{j = J_+ + 1}^{\infty} \frac{r^{(p-1)j}}{x + r^{pj}} \le \frac{h \sin(\pi\theta)}{\pi} \frac{r^{-(J_+ + 1)}}{1 - r^{-1}} \le \frac{3}{2} \cdot \frac{1}{256} M^{-\theta} < 0.006\, x^{-\theta}.$$
Combining the aliasing error ($< 10^{-7}$), left/right truncation errors ($< 0.011$), and the $1\%$ constant approximation $c_p$ yields $(1 - 0.01)(1 - 0.012) x^{-\theta} > 0.95 x^{-\theta}$ and $(1 + 0.01)(1 + 10^{-7}) x^{-\theta} < 1.05 x^{-\theta}$. $\square$

### Lemma 2.5 (Markov $K$-Draw Sparse Row Sampling)
Let $C \in \mathbb{R}^{n \times n}$, $\alpha > 0$, $u_r \ge \tau_r(\alpha)$ for $r \in [n]$, and let $\widehat{w}_r \ge 1$ be known row weights. Set $U = \sum_{r=1}^n u_r$ and $W = \sum_{r=1}^n \widehat{w}_r u_r$. Fix $\delta \in (0, 1/2)$ and $K = \lceil \log_2(4/\delta) \rceil$. Draw $K$ independent realizations of the rounded-probability Matrix Bernstein row-sampling indicator vector $\xi^{(1)}, \dots, \xi^{(K)} \in \{0, 1\}^n$ from (P2) with per-draw spectral failure parameter $\delta' = \delta / (4K)$, so $p_r' = 4^{-\lfloor \log_4(1/p_r) \rfloor} \in [p_r, 4 p_r]$ where $p_r = \min\{1, C_s u_r \log(2n/\delta')\}$. Select the first draw $t \in [K]$ satisfying both
$$\sum_{r=1}^n \xi_r^{(t)} \le 4 \sum_{r=1}^n p_r' \qquad \text{and} \qquad \sum_{r=1}^n \widehat{w}_r \xi_r^{(t)} \le 4 \sum_{r=1}^n \widehat{w}_r p_r',$$
and materialize the sampled matrix $B$ only for that draw (aborting if no draw qualifies). Then testing all $K$ draws takes $O(n \log(1/\delta))$ operations, and with probability at least $1 - \delta/2$, the routine succeeds and outputs $B$ with
$$\frac{1}{2}(C^\top C + \alpha I) \preceq B^\top B + \alpha I \preceq \frac{3}{2}(C^\top C + \alpha I),$$
$$\#\operatorname{rows}(B) = O(U \log(n/\delta)), \qquad \sum_{r \in \mathrm{rows}(B)} \widehat{w}_r = O(W \log(n/\delta)).$$

*Proof.* For each draw $t \in [K]$, by Markov's inequality, each of the two size conditions fails with probability at most $1/4$, so both hold simultaneously with probability at least $1/2$. The probability that all $K$ independent draws fail the size check is at most $2^{-K} \le \delta/4$. By (P2) and a union bound over all $K$ draws, the probability that any draw fails the spectral sandwich $\frac{1}{2}(C^\top C + \alpha I) \preceq B^\top B + \alpha I \preceq \frac{3}{2}(C^\top C + \alpha I)$ is at most $K \delta' = \delta/4$. Hence with probability at least $1 - \delta/2$, the first qualifying draw exists and satisfies the spectral sandwich, with $\sum_r p_r' \le 4 C_s U \log(8nK/\delta) = O(U \log(n/\delta))$ and $\sum_r \widehat{w}_r p_r' = O(W \log(n/\delta))$. Note that this requires *no* upper bound on $\max_r \widehat{w}_r$. $\square$

### Lemma 2.6 (Exact-Arithmetic Rademacher Inexact Power Method)
Let $M \in \mathbb{S}_{++}^{d \times d}$ with condition number $\kappa(M) = \lambda_1/\lambda_d$. Suppose $f: \mathbb{R}^d \to \mathbb{R}^d$ is an $\epsilon_f$-matvec for $M$ ($\|f(v) - Mv\|_2 \le \epsilon_f \|Mv\|_2$ for all $v$), where $\epsilon_f \le \frac{\eta / 16}{(3 \kappa(M))^{5q + 3}}$ for $\eta \in (0, 1/4)$ and $q = \lceil 2 \eta^{-1} \ln(4d/\eta) \rceil$. Draw $R = \lceil 12 \ln(1/\delta) \rceil$ independent uniform Rademacher vectors $x_1, \dots, x_R \in \{-1, +1\}^d$ and compute
$$X := \max_{1 \le i \le R} \frac{x_i^\top f^{(2q+1)}(x_i)}{x_i^\top f^{(2q)}(x_i)}.$$
Then with probability at least $1 - \delta$, $(1 - 4\eta)\lambda_1 \le X \le (1 + \eta)\lambda_1$, in $O((T_f + d) q \log(1/\delta))$ exact field operations.

*Proof.* Let $u_1$ be a unit top eigenvector of $M$. For a uniform Rademacher vector $x \in \{-1, +1\}^d$, set $Z = (u_1^\top x)^2$; then $\mathbb{E}[Z] = 1$ and $\mathbb{E}[Z^2] \le 3$, so by the Paley-Zygmund inequality $\Pr[Z \ge 1/2] \ge (1/2)^2 / 3 = 1/12$. Moreover $\|x\|_2^2 = d$ deterministically. On the event $Z \ge 1/2$, letting $S_{\mathrm{hi}} = \{j : \lambda_j \ge (1-\eta)\lambda_1\}$,
$$\frac{x^\top M^{2q+1} x}{x^\top M^{2q} x} \ge \frac{(1-\eta)\lambda_1 \sum_{j \in S_{\mathrm{hi}}} \lambda_j^{2q}(u_j^\top x)^2}{\sum_{j \in S_{\mathrm{hi}}} \lambda_j^{2q}(u_j^\top x)^2 + d(1-\eta)^{2q}\lambda_1^{2q}} \ge \frac{(1-\eta)\lambda_1}{1 + 2d(1-\eta)^{2q}} \ge \frac{1-\eta}{1+\eta}\lambda_1$$
because $2d(1-\eta)^{2q} \le 2d e^{-2\eta q} \le \eta/2 < \eta$. Meanwhile every Rayleigh quotient obeys $x^\top M^{2q+1} x / (x^\top M^{2q} x) \le \lambda_1$ deterministically. By Derezi\'nski-Sidford [3, Lemmas 34-35], the choice of $\epsilon_f$ ensures $f^{(2q)}$ and $f^{(2q+1)}$ are $\epsilon_g$-matvecs for $M^{2q}$ and $M^{2q+1}$ with $\epsilon_g \le \frac{\eta/8}{\kappa(M)^{q+1}}$, which perturbs each quadratic form $x_i^\top M^{m} x_i$ ($m \in \{2q, 2q+1\}$) by a relative factor in $[1 - \eta/4, 1 + \eta/4]$, hence perturbs every ratio by at most $(1+\eta/4)/(1-\eta/4) \le 1 + \eta$. Taking the maximum over $R$ independent trials fails to hit $Z \ge 1/2$ with probability at most $(11/12)^R \le e^{-R/12} \le \delta$. $\square$

---

## 3. Theorem 1: Unconditional Sub-$O(Nk)$ Solver for Arbitrary Sparse Matrices

We first prove a solver that applies to *every* nonsingular sparse matrix $A \in \mathbb{R}^{n \times n}$ with *no* row- or column-degree restriction whatsoever, eliminating both the $n^2$ ambient barrier of Derezi\'nski-Sidford [3] and the $O(Nk)$ Krylov barrier of Holden [2] across all $k \gg \kappa \sqrt{n} N^{-1/4}$.

### Theorem 1 (Sparse Primal-Dual Solver for Arbitrary Sparse Matrices)
Let $A \in \mathbb{R}^{n \times n}$ be nonsingular with $N = \operatorname{nnz}(A)$ and $\sigma_{k+1}(A)/\sigma_n(A) \le \kappa$. Fix any attained $\omega_0 > 2$. There is a randomized exact-arithmetic algorithm that, with probability at least $0.99$, outputs $\hat{x}$ with $\|A\hat{x} - b\|_2 \le \varepsilon \|b\|_2$ using at most
$$\widetilde{O}\!\left(k^{\omega_0} + \kappa \sqrt{n}\, N^{3/4} + \kappa \sqrt{n}\, k^{3/2}\right)$$
exact arithmetic operations, where $\widetilde{O}(\cdot)$ hides only a fixed power of $L_{\mathrm{in}} = 1 + \log(n\kappa_2(A)/\varepsilon)$.

*Proof.* First handle boundary regimes deterministically: if $k = 0$, $k \le \kappa$, or $N \le k^{\omega_0 - 1}$, exact CGLS [2, Thm 2.1] finishes in $O(N(k + 1 + \kappa \log(2/\varepsilon))) = \widetilde{O}(k^{\omega_0} + N\kappa)$; if $n \le 4k$, a dense exact solve finishes in $O(k^{\omega_0})$. Otherwise $1 \le \kappa < k < n/4$. Normalize $A, b$ by Lemma 2.1 so $1 \le \sigma_1(A) \le n$.

Set $k_1 := \max\{\lceil \sqrt{N} \rceil, 2k\}$. If $k_1 \ge n/2$, then $N \ge n^2/4$, so $n^2 \kappa = O(N \kappa)$ and the Derezi\'nski-Sidford primal-dual solver [3, Thm 29] (using Lemma 2.6 in place of Gaussian power iteration, and exact rational Chebyshev/PAGD with integer-rounded $\sqrt{\kappa}$) solves the system in $\widetilde{O}(k^{\omega_0} + N\kappa)$. Assume now $2k \le k_1 < n/2$.

**Doubly-exponential outer search for unknown $(\kappa_2(A), \sigma_n^2)$.** Run outer stages $s = 0, 1, 2, \dots$ with guess $\tilde{\kappa}_s = 2^{2^s}$. At stage $s$, sweep $\tilde{\lambda}$ over the $O(\log(n \tilde{\kappa}_s))$ grid values $\{n^2 \cdot 4^{-j} : 0 \le j \le \lceil \log_4(n^4 \tilde{\kappa}_s^2) \rceil\}$. For each pair $(\tilde{\kappa}_s, \tilde{\lambda})$, run the fixed-budget solver below with hard operation cap matching its stage-$s$ complexity, and immediately test $\|A\hat{x} - b\|_2^2 \le \varepsilon^2 \|b\|_2^2$ in $O(N)$ operations; halt and return $\hat{x}$ as soon as the exact residual check passes. Because the residual check produces zero false positives, we only require the single stage $s^*$ with $\kappa_2(A) \le \tilde{\kappa}_{s^*} < \kappa_2(A)^2$ and the single grid point $\tilde{\lambda}^* \in [\frac{1}{4}\sigma_n^2, \sigma_n^2]$ to succeed with probability at least $0.99$. Since $\log(n \tilde{\kappa}_s) = \log n + 2^s$, summing any fixed polylogarithm $(\log n + 2^s)^q$ over $s = 0, \dots, s^*$ is geometric and bounded by $O([\log(n \kappa_2(A))]^q)$.

**Sparse primal-dual chain at fixed $(\tilde{\kappa}, \tilde{\lambda})$.** Set $\alpha := \lceil \log(10^3 \log^2(80 \cdot 36 n \tilde{\kappa}^2)) \rceil$ (so $e^\alpha = O(\log^2(n\tilde{\kappa}))$) and define the super-exponential schedule
$$k_t := \max\bigl\{\lceil k_1 e^{-\alpha (t-1)^2} \rceil,\, 2k\bigr\} \qquad (t = 1, \dots, T),$$
where $T \ge 1$ is the smallest integer with $k_1 e^{-\alpha(T-1)^2} \le 2k$. Note $T \le \lceil \sqrt{\log(k_1/(2k))/\alpha} \rceil + 1 = O(\sqrt{\log n})$. Put $A_0 := A$ (kept sparse with $\operatorname{nnz}(A_0) = N$, *without* forming a dense $S_0 A$) and $\Pi_0 := I_n$. For each $t = 1, \dots, T$, draw independent sparse OSEs from (P1) with failure budget $\delta' = 1/(1000 T)$:
- $S_t \in \mathbb{R}^{s_t \times n}$ with $(0.1, \delta', 2k_t, O(\log(k_t/\delta')))$-OSE moments, $s_t = O(k_t + \log(1/\delta'))$, column sparsity $b_t = O(\log^3(k_t/\delta'))$;
- $\Pi_t \in \mathbb{R}^{r_t \times n}$ with $(1/4, \delta', s_t, O(\log(s_t/\delta')))$-OSE moments, $r_t = O(s_t + \log(1/\delta'))$, column sparsity $b'_t = O(\log^3(s_t/\delta'))$.

Form $B_t = S_t A \Pi_{t-1}^\top \in \mathbb{R}^{s_t \times r_{t-1}}$ and $A_t = S_t A \Pi_t^\top \in \mathbb{R}^{s_t \times r_t}$ via sparse accumulation (keeping $B_1 = S_1 A$ as a sparse matrix with $\operatorname{nnz}(B_1) \le b_1 N = \widetilde{O}(N)$, and storing $A_t$ for $t \ge 1$ and $B_t$ for $t \ge 2$ densely of sizes $O(s_t r_t)$ and $O(s_t r_{t-1})$). Each entry of $A$ contributes to at most $b_t b'_{t-1}$ entries of $B_t$ and $b_t b'_t$ entries of $A_t$, so constructing all $T$ levels takes $\widetilde{O}(T \cdot N) = \widetilde{O}(N)$ exact operations.

On the OSE event (probability $\ge 1 - 1/500$), by [3, Lemmas 12 and 26], setting $\tilde{A}_t = A \Pi_t^\top$ (with $\tilde{A}_0 = A = A_0$), we have $\Sigma_{k_t}(\tilde{A}_{t-1}) \le 2 \Sigma_{k_t}(A)$ and
$$B_t^\top B_t + \nu I \approx_2 A_{t-1}^\top A_{t-1} + \nu I \quad (\forall \nu \ge 2 \Sigma_{k_t}(A)), \qquad A_t A_t^\top + \nu I \approx_2 B_t B_t^\top + \nu I \quad (\forall \nu \ge 0).$$
Set $\nu_0 = \tilde{\lambda}$ and $\nu_T = \frac{16 n \kappa^2}{k} \tilde{\lambda}$. When $\tilde{\lambda} \in [\frac{1}{4}\sigma_n^2, \sigma_n^2]$, we have $\nu_T \ge 4 \frac{n \kappa^2}{k} \sigma_n^2 \ge 8 \Sigma_{2k}(A) = 8 \Sigma_{k_T}(A)$. Using unpivoted block Schur inversion (P3), form $(A_T^\top A_T + \nu_T I)^{-1}$ in $O(r_T^{\omega_0}) = \widetilde{O}(k^{\omega_0})$ operations, giving a direct solver `bsolve` with application cost $T_{\mathrm{bsolve}} = O(r_T^2) = \widetilde{O}(k^2)$.

As in [3, Proof of Thm 29], determine valid chain parameters $\nu_{T-1}, \dots, \nu_1$ inductively in decreasing order $t = T - 1, \dots, 1$ by halving candidates $\hat{\nu}_{t, i} = \nu_T / 2^i$ down to $\nu_0$ and testing $B_t^\top B_t + \hat{\nu} I \approx_4 A_{t-1}^\top A_{t-1} + \hat{\nu} I$ via [3, Lemma 31] instantiated with the exact-arithmetic Rademacher inexact power method of Lemma 2.6. Whenever the test returns $0$, we know $\hat{\nu}_{t, i} < 2 \Sigma_{k_t}(A)$, so setting $\nu_t := \hat{\nu}_{t, i-1} \le 4 \Sigma_{k_t}(A)$ (and updating $\nu_j \leftarrow \max\{\nu_j, \nu_t\}$ for $j > t$ if needed) maintains $\nu_t \le 8 \Sigma_{k_t}(A)$ and yields a valid primal-dual chain $((A_0, \nu_0), (A_t, B_t, \nu_t)_{t=1}^T)$.

**Exact arithmetic cost of solving via [3, Lemma 28].** For any $\nu \in [\nu_0, \nu_1]$, Lemma 28 of [3] yields a solver for $A_0^\top A_0 + \nu I$ (implemented with integer-rounded condition numbers so PAGD/Chebyshev uses only rational scalars) in time
$$T_{\mathrm{solve}} = O\!\left(K_T T_{\mathrm{bsolve}} + \sum_{t=1}^T K_t(T_{A_t} + T_{B_t} + T_{A_{t-1}})\right), \qquad K_t \le \sqrt{\frac{\nu_t}{\nu_0}}\, e^{\alpha t} \log(2/\varepsilon_{\mathrm{in}}).$$
Since $\nu_t \le 8 \Sigma_{k_t}(A) \le \frac{8 n \kappa^2}{k_t} \sigma_n^2$ and $\nu_0 = \tilde{\lambda} \ge \frac{1}{4}\sigma_n^2$, we have $\sqrt{\nu_t / \nu_0} \le 6 \kappa \sqrt{n / k_t}$. We bound every term:
1. **Level $t = 1$:** $T_{A_0} = O(N)$, $T_{B_1} = \widetilde{O}(N)$, $T_{A_1} = \widetilde{O}(\min\{N, k_1^2\})$, so
   $$K_1(T_{A_1} + T_{B_1} + T_{A_0}) = \widetilde{O}\!\left(\kappa \sqrt{\frac{n}{k_1}}\, e^\alpha \cdot N\right) = \widetilde{O}\!\left(\kappa \sqrt{\frac{n}{k_1}}\, N\right).$$
2. **Levels $2 \le t \le T$:** $T_{A_{t-1}} + T_{B_t} + T_{A_t} = \widetilde{O}(k_{t-1}^2)$. By definition of $T$, for every $2 \le t \le T$ we have $k_{t-1} \le 2 k_1 e^{-\alpha(t-2)^2}$ and $k_t \ge k_1 e^{-\alpha(t-1)^2}$. Therefore
   $$\frac{k_{t-1}^2}{\sqrt{k_t}}\, e^{\alpha t} \le 4 k_1^{3/2} \exp\!\left(\alpha\!\left[-2(t-2)^2 + \frac{1}{2}(t-1)^2 + t\right]\right) = 4 k_1^{3/2} \exp\!\left(\alpha\!\left[-\frac{3}{2} t^2 + 8t - \frac{15}{2}\right]\right).$$
   The quadratic $Q_1(t) := -\frac{3}{2} t^2 + 8t - \frac{15}{2}$ attains its global maximum over $\mathbb{R}$ at $t = 8/3$ with value $Q_1(8/3) = \frac{19}{6} < 4$. Hence $e^{\alpha Q_1(t)} \le e^{4\alpha} = O(\log^8(n\tilde{\kappa}))$ for *every* $t \ge 2$, giving
   $$\sum_{t=2}^T K_t(T_{A_t} + T_{B_t} + T_{A_{t-1}}) = \widetilde{O}\!\left(\kappa \sqrt{n}\, k_1^{3/2}\right).$$
3. **Endpoint `bsolve` at $t = T$:** $K_T T_{\mathrm{bsolve}} = \widetilde{O}(\kappa \sqrt{n}\, k^{3/2} e^{\alpha T})$. If $T = 1$, then $k_1 = 2k$ and $e^{\alpha} = \operatorname{polylog}(n\tilde{\kappa})$, giving $\widetilde{O}(\kappa \sqrt{n}\, k^{3/2})$. If $T \ge 2$, then by minimality of $T$ we have $2k < k_1 e^{-\alpha(T-2)^2}$, whence
   $$k^{3/2} e^{\alpha T} < k_1^{3/2} \exp\!\left(\alpha\!\left[-\frac{3}{2}(T-2)^2 + T\right]\right) = k_1^{3/2} \exp\!\left(\alpha\!\left[-\frac{3}{2} T^2 + 7T - 6\right]\right).$$
   The quadratic $Q_2(T) := -\frac{3}{2} T^2 + 7T - 6$ attains its global maximum at $T = 7/3$ with value $Q_2(7/3) = \frac{13}{6} < 3$. Hence $K_T T_{\mathrm{bsolve}} = \widetilde{O}(\kappa \sqrt{n}\, k_1^{3/2})$ for *every* $T \ge 1$.

Now substitute $k_1 = \max\{\lceil \sqrt{N} \rceil, 2k\}$:
- If $2k \le \lceil \sqrt{N} \rceil$, then $k_1 = \lceil \sqrt{N} \rceil$, so $\kappa \sqrt{n/k_1}\, N = O(\kappa \sqrt{n}\, N^{3/4})$ and $\kappa \sqrt{n}\, k_1^{3/2} = O(\kappa \sqrt{n}\, N^{3/4})$.
- If $2k > \lceil \sqrt{N} \rceil$, then $k_1 = 2k$ ($T = 1$), so $N < 4k^2$ implies $\kappa \sqrt{n/k_1}\, N = O(\kappa \sqrt{n}\, k^{3/2})$ and $\kappa \sqrt{n}\, k_1^{3/2} = O(\kappa \sqrt{n}\, k^{3/2})$.

Determining all $\nu_t$ performs $O(T \log(n\tilde{\kappa}) \log n)$ solves of $A_t^\top A_t + \hat{\nu} I$, adding only polylogarithmic overhead. Finally, since $H \preceq H + \nu_0 I \preceq 2 H$ when $\nu_0 \in [\frac{1}{4}\sigma_n^2, \sigma_n^2]$, running $O(\log(2/\varepsilon))$ outer preconditioned CG/Chebyshev iterations on $H x = A^\top b$ with the solver for $H + \nu_0 I$ yields $\|x - x_*\|_H = \|A x - b\|_2 \le \varepsilon \|b\|_2$ [2, eq. (3)]. Setting all internal failure budgets so their union bound at $(s^*, \tilde{\lambda}^*)$ is at most $0.01$ completes the proof. $\square$

---

## 4. Theorem 2: Doubly-Exponential Chebyshev Ridge Chain ($p = 1$)

We now eliminate the $n^{o(1)}$ factor, the $\kappa = O(1)$ restriction, the $\kappa_2(A) \le \operatorname{poly}(n)$ restriction, the $\omega + \eta$ overhead, and the uniform row-sparsity restriction of Liu-Nguyen-Peng-Yang [4].

For a matrix $A \in \mathbb{R}^{n \times n}$ with row supports $w_r = \operatorname{nnz}(A[r,:])$ sorted as $w_{(1)} \ge \cdots \ge w_{(n)} \ge 1$, define its **top-$k$ row-support sum**
$$W_k(A) := \sum_{j=1}^k w_{(j)} \le \min\bigl\{k \max_r w_r,\, N\bigr\}.$$

### Lemma 4.1 (Orientation-Free Weighted Ridge Mass Bound)
Assume $\tilde{\lambda} \in [\frac{1}{4}\sigma_n(A)^2, \sigma_n(A)^2]$ and $\sigma_{k+1}(A)/\sigma_n(A) \le \kappa$. For every ridge $\mu > 0$, the row ridge leverage scores $\tau_r(\mu) = a_r^\top (A^\top A + \mu I)^{-1} a_r$ satisfy
$$\sum_{r=1}^n \tau_r(\mu) \le k + \frac{4 n \kappa^2 \tilde{\lambda}}{\mu}, \qquad \sum_{r=1}^n w_r \tau_r(\mu) \le W_k(A) + \frac{4 N \kappa^2 \tilde{\lambda}}{\mu}.$$

*Proof.* Let $P_{\le k}$ and $P_{>k}$ be the orthogonal projectors onto the top-$k$ and bottom-$(n-k)$ eigenspaces of $H = A^\top A$. Set $\tau_r^{\mathrm{top}} := a_r^\top P_{\le k}(H + \mu I)^{-1} P_{\le k} a_r$ and $\tau_r^{\mathrm{tail}} := a_r^\top P_{>k}(H + \mu I)^{-1} P_{>k} a_r$, so $\tau_r(\mu) = \tau_r^{\mathrm{top}} + \tau_r^{\mathrm{tail}}$. Clearly $0 \le \tau_r^{\mathrm{top}} \le a_r^\top (H + \mu I)^{-1} a_r \le 1$ and $\sum_{r=1}^n \tau_r^{\mathrm{top}} = \sum_{j=1}^k \frac{\sigma_j^2}{\sigma_j^2 + \mu} \le k$. Maximizing the linear functional $\sum_r w_r z_r$ over $z \in [0,1]^n$ with $\sum_r z_r \le k$ yields $\sum_{r=1}^n w_r \tau_r^{\mathrm{top}} \le \sum_{j=1}^k w_{(j)} = W_k(A)$. On the tail subspace, $P_{>k}(H + \mu I)^{-1} P_{>k} \preceq \mu^{-1} P_{>k}$ and $\|P_{>k} a_r\|_2^2 = \|e_r^\top A P_{>k}\|_2^2 \le \|A P_{>k}\|_2^2 = \sigma_{k+1}^2 \le \kappa^2 \sigma_n^2 \le 4 \kappa^2 \tilde{\lambda}$. Summing over $r \in [n]$ gives $\sum_r \tau_r^{\mathrm{tail}} \le 4 n \kappa^2 \tilde{\lambda}/\mu$ and $\sum_r w_r \tau_r^{\mathrm{tail}} \le (4 \kappa^2 \tilde{\lambda}/\mu)\sum_r w_r = 4 N \kappa^2 \tilde{\lambda}/\mu$. $\square$

### Lemma 4.2 (Doubly-Exponential Subchain Identity on a Power-of-4 Geometric Grid)
Let $C_0 = 16$ and $a = 6$ (so $2^{a-1} = 32 = 2 C_0$). Fix integers $0 \le m < M$ and define the increasing index sequence
$$j_0 := m, \qquad j_t := \min\bigl\{m + a + 2^t - 1,\; M\bigr\} \qquad (t = 1, \dots, r),$$
stopping at the first $r \ge 1$ with $j_r = M$. Then:
1. $r \le \lceil \log_2(M - m + 1) \rceil + 1$.
2. For the geometric ridge grid $\mu_j = 4^j \nu_{\mathrm{base}}$, the first step obeys $\mu_{j_1}/\mu_m \le 4^{a+1} = 4^7$.
3. For every $1 \le t \le r - 1$,
   $$\frac{\sqrt{\mu_{j_{t+1}} / \mu_m}}{\mu_{j_t} / \mu_m} \le 2^{-(a-1)} = \frac{1}{2 C_0}.$$

*Proof.* Property (1) follows from $2^r - 1 \ge M - m - a \implies r \le \lceil \log_2(M - m + 1) \rceil + 1$. Property (2) is immediate since $j_1 - m \le a + 1 = 7$. For (3), since $t \le r - 1$, we have $j_t < M$, so $j_t - m = a + 2^t - 1$, while $j_{t+1} - m \le a + 2^{t+1} - 1$. Therefore
$$\frac{\sqrt{4^{j_{t+1} - m}}}{4^{j_t - m}} \le \frac{2^{a + 2^{t+1} - 1}}{4^{a + 2^t - 1}} = \frac{2^{a-1} \cdot 2^{2^{t+1}}}{2^{2a-2} \cdot 2^{2^{t+1}}} = 2^{-(a-1)} = \frac{1}{32} = \frac{1}{2 C_0}. \qquad \square$$

### Theorem 2 (Doubly-Exponential Fixed-Operator Chebyshev Ridge Chain, $p = 1$)
Let $A \in \mathbb{R}^{n \times n}$ be nonsingular with $N = \operatorname{nnz}(A)$ and $\sigma_{k+1}(A)/\sigma_n(A) \le \kappa$. Fix any attained $\omega_0 > 2$, and set $W_k := \min\{W_k(A), W_k(A^\top)\}$. There is a randomized exact-arithmetic algorithm that, with probability at least $0.99$, outputs $\hat{x}$ with $\|A\hat{x} - b\|_2 \le \varepsilon \|b\|_2$ in at most
$$\widetilde{O}\!\left(k^{\omega_0} + N \kappa + \kappa \sqrt{\frac{n}{k}}\bigl(W_k + k^2\bigr)\right)$$
exact arithmetic operations, where $\widetilde{O}(\cdot)$ hides only a fixed power of $L_{\mathrm{in}} = 1 + \log(n\kappa_2(A)/\varepsilon)$.

*Proof.* **Orientation selection.** Compute $W_k(A)$ and $W_k(A^\top)$ in $O(N + n)$ operations (using linear-time bucket/radix selection since all supports are integers in $[1, n]$). If $W_k(A) \le W_k(A^\top)$, we work in the primal orientation $H = A^\top A$, solving $H x = A^\top b$ to relative $H$-energy error $\varepsilon$, which directly yields $\|A\hat{x} - b\|_2 \le \varepsilon \|b\|_2$. If $W_k(A^\top) < W_k(A)$, we work in the dual orientation $H_{\mathrm{dual}} = A A^\top$ (replacing $A$ by $A^\top$ throughout the chain), solving $H_{\mathrm{dual}} y = b$ to relative $H_{\mathrm{dual}}$-energy error $\varepsilon / \tilde{\kappa}_s$ and setting $\hat{x} = A^\top \hat{y}$; whenever $\tilde{\kappa}_s \ge \kappa_2(A)$, we have
$$\|A\hat{x} - b\|_2 = \|H_{\mathrm{dual}}(\hat{y} - y_*)\|_2 \le \sigma_1(A)\|\hat{y} - y_*\|_{H_{\mathrm{dual}}} \le \sigma_1(A) \frac{\varepsilon}{\tilde{\kappa}_s} \|y_*\|_{H_{\mathrm{dual}}} \le \frac{\sigma_1(A)}{\sigma_n(A)} \frac{\varepsilon}{\tilde{\kappa}_s} \|b\|_2 \le \varepsilon \|b\|_2.$$
Thus without loss of generality we assume $W_k = W_k(A)$ and handle the boundary cases ($k = 0$, $k \le \kappa$, $N \le k^{\omega_0 - 1}$, or $n \le 4k$) deterministically as in Theorem 1. Normalize $A, b$ by Lemma 2.1 so $1 \le \sigma_1(A) \le n$, and run the same doubly-exponential outer search $\tilde{\kappa}_s = 2^{2^s}$ and scale grid $\tilde{\lambda} = n^2 \cdot 4^{-j}$ with hard per-run budget caps and exact residual check $\|A\hat{x} - b\|_2^2 \le \varepsilon^2 \|b\|_2^2$.

**Exact power-of-4 geometric ridge grid.** Fix a candidate pair $(\tilde{\kappa}, \tilde{\lambda})$ where $\tilde{\lambda} = n^2 \cdot 4^{-j_0}$ is an exact rational square. Round $\kappa$ up to $\tilde{\kappa}_{\mathrm{tail}} = 2^{\lceil \log_2 \kappa \rceil} \in [\kappa, 2\kappa]$ and set
$$\nu_{\mathrm{base}} := 4 \tilde{\kappa}_{\mathrm{tail}}^2 \tilde{\lambda}, \qquad M := \left\lceil \log_4\!\left(\frac{n}{k}\right) \right\rceil, \qquad T := \max\bigl\{M,\; \lceil \log_4(n^2 / \nu_{\mathrm{base}}) \rceil\bigr\}.$$
Define the geometric ridge grid $\mu_j := 4^j \nu_{\mathrm{base}}$ for $j = 0, 1, \dots, T$. Every $\mu_j$ is an exact rational square with $\sqrt{\mu_j} = 2^{j+1} \tilde{\kappa}_{\mathrm{tail}} n \cdot 2^{-j_0}$. Notice:
- $\mu_M = 4^M \nu_{\mathrm{base}} \in [\frac{4 n \tilde{\kappa}_{\mathrm{tail}}^2}{k}\tilde{\lambda},\; \frac{16 n \tilde{\kappa}_{\mathrm{tail}}^2}{k}\tilde{\lambda}]$, so at every $j \ge M$ Lemma 4.1 gives $\sum_r \tau_r(\mu_j) \le 2k$ and $\sum_r w_r \tau_r(\mu_j) \le W_k + \frac{k}{n} N \le 2 W_k$ (since $W_k \ge \frac{k}{n}\sum_r w_r = \frac{k}{n} N$ by monotonicity of sorted row supports!).
- $\mu_T \ge n^2 \ge \|H\|_2$, so $H + \mu_T I$ has condition number at most $2$.
- $M = O(\log n)$ and $T = O(\log(n \tilde{\kappa}))$.

**Active-coordinate endpoint operator $Z_j$ for $j \ge M$.** For any $j \ge M$, suppose we have a sampled row matrix $B_j$ with $m_j = O(k \log(nT/\delta))$ rows, $\operatorname{nnz}(B_j) = O(W_k \log(nT/\delta))$, and $\frac{1}{2}(H + \mu_j I) \preceq P_j := B_j^\top B_j + \mu_j I \preceq \frac{3}{2}(H + \mu_j I)$. Let $T_j = \{q \in [n] : B_j[:, q] \ne 0\}$ be its active column set; then $|T_j| \le \operatorname{nnz}(B_j)$. After permuting coordinates, $P_j = \operatorname{diag}(B_{j, T_j}^\top B_{j, T_j} + \mu_j I_{|T_j|},\; \mu_j I_{T_j^c})$. By Woodbury,
$$(B_{j, T_j}^\top B_{j, T_j} + \mu_j I_{|T_j|})^{-1} = \frac{1}{\mu_j}\!\left(I_{|T_j|} - B_{j, T_j}^\top (B_{j, T_j} B_{j, T_j}^\top + \mu_j I_{m_j})^{-1} B_{j, T_j}\right).$$
Let $K_j := B_{j, T_j} B_{j, T_j}^\top + \mu_j I_{m_j} \in \mathbb{S}_{++}^{m_j \times m_j}$. Draw a sparse OSE $\Pi_j \in \mathbb{R}^{s_j \times |T_j|}$ from (P1) with $s_j = O(m_j + \log(T/\delta))$ rows and $b_j = O(\log^3(m_j T/\delta))$ nonzeros per column, form $G_j = B_{j, T_j} \Pi_j^\top$ in $\widetilde{O}(\operatorname{nnz}(B_j))$ operations, form $W_j = G_j G_j^\top + \mu_j I_{m_j}$ and invert $W_j$ exactly by (P3) in $O(s_j^{\omega_0}) = \widetilde{O}(k^{\omega_0})$ operations. On the OSE event, $\frac{1}{2} K_j \preceq W_j \preceq \frac{3}{2} K_j$, so $\operatorname{spec}(W_j^{-1/2} K_j W_j^{-1/2}) \subseteq [2/3, 2]$ (condition number $\le 3$). Applying Lemma 2.3 with $M = K_j$, $Z = W_j^{-1}$, $[\alpha, \beta] = [2/3, 2]$, and $q_{\mathrm{end}} = \lceil 2 \ln(100 n^2 / \mu_j) \rceil = O(\log(n\tilde{\kappa}))$ produces a fixed SPD linear operator $C_{\mathrm{end}, j}$ satisfying $(1 - \vartheta_{\mathrm{end}}) K_j^{-1} \preceq C_{\mathrm{end}, j} \preceq (1 + \vartheta_{\mathrm{end}}) K_j^{-1}$ with $\vartheta_{\mathrm{end}} \le \frac{\mu_j}{4(2n^2 + \mu_j)}$. Defining
$$Z_j y := \frac{1}{\mu_j} y + \Delta_{T_j}, \qquad \Delta_{T_j} := -\frac{1}{\mu_j} B_{j, T_j}^\top C_{\mathrm{end}, j} (B_{j, T_j} y_{T_j})$$
yields a **fixed SPD linear operator** $Z_j$ on $\mathbb{R}^n$ that:
1. satisfies $\frac{1}{2} P_j^{-1} \preceq Z_j \preceq \frac{3}{2} P_j^{-1}$ (since $B_j^\top K_j^{-1} B_j \preceq I$ and $P_j^{-1} \succeq (2 n^2 + \mu_j)^{-1} I$, the error $\frac{\vartheta_{\mathrm{end}}}{\mu_j} B_j^\top K_j^{-1} B_j \preceq \frac{1}{4} P_j^{-1}$);
2. is exact diagonal scaling $\mu_j^{-1}$ outside $T_j$;
3. applies to any lazy vector $y$ (whose restriction $y_{T_j}$ is available in $R_{T_j}$ time) in $R_{T_j} + O(q_{\mathrm{end}}(\operatorname{nnz}(B_j) + m_j^2)) = R_{T_j} + \widetilde{O}(W_k + k^2)$ exact operations.

**Recursive fixed-operator Chebyshev chain on any suffix $\{j_1, \dots, j_r\}$.** Given sampled matrices $B_j$ for all $j \ge m + 1$ (with $0 \le m < M$) and the endpoint operator $Z_M$, let $m = j_0 < j_1 < \cdots < j_r = M$ be the doubly-exponential sequence from Lemma 4.2. Define fixed SPD operators $Z^{(r)}, Z^{(r-1)}, \dots, Z^{(1)}$ downward by $Z^{(r)} := Z_M$ and, for $t = r - 1, \dots, 1$, apply Lemma 2.3 to $M = P_{j_t}$ with preconditioner $Z = Z^{(t+1)}$ on the known rational interval $[\alpha_t, \beta_t] = \bigl[\frac{1}{6}\frac{\mu_{j_t}}{\mu_{j_{t+1}}},\; \frac{9}{2}\bigr]$ (condition number $\kappa_t = 27 \frac{\mu_{j_{t+1}}}{\mu_{j_t}}$, whose square root is bounded by $6 \cdot 2^{j_{t+1} - j_t}$) with degree $q_t := 6 \cdot 2^{j_{t+1} - j_t} \le C_0 \sqrt{\mu_{j_{t+1}} / \mu_{j_t}}$ ($C_0 = 16$). By downward induction and Lemma 2.3, every $Z^{(t)}$ satisfies $\frac{1}{2} P_{j_t}^{-1} \preceq Z^{(t)} \preceq \frac{3}{2} P_{j_t}^{-1}$.

**Static-index query-lazy active vectors.** For $1 \le t \le r$, let $U_t := \bigcup_{s=t}^r T_{j_s}$. Before running the chain, build static integer offset arrays mapping $T_{j_s}$ into $U_t$ in $O(r \sum_{s=1}^r |T_{j_s}|)$ time. Every vector passed into $Z^{(t)}$ is represented lazily as a linear combination of the $t - 1$ active ancestor base vectors plus an explicit array of length $|U_t|$ (depth at most $r = O(\log \log n)$). Hence restricting any lazy vector to $T_{j_t}$ costs $O(r |T_{j_t}|)$ via direct array lookups, multiplying by $P_{j_t} v = B_{j_t}^\top (B_{j_t} v) + \mu_{j_t} v$ updates only $U_t$ in $O(\operatorname{nnz}(B_{j_t}) + |U_t|)$ time, and returning $Z^{(t)} y = \sigma_t y + \Delta_{U_t}$ never materializes a dense $n$-vector.

**Cost of one application of $Z^{(1)}$.** Unrolling the recursion $T(Z^{(t)}) \le q_t (O(r \operatorname{nnz}(B_{j_t}) + |U_t|) + T(Z^{(t+1)}))$ gives
$$T(Z^{(1)}) \le \sum_{t=1}^{r-1} \left(\prod_{i=1}^t q_i\right) O\!\left(r \operatorname{nnz}(B_{j_t}) + |U_t|\right) + \left(\prod_{i=1}^{r-1} q_i\right) T(Z_M).$$
Since $\prod_{i=1}^t q_i \le C_0^t \sqrt{\mu_{j_{t+1}} / \mu_{j_1}}$ and $\operatorname{nnz}(B_{j_s}) = \widetilde{O}(W_k + \frac{N \kappa^2 \tilde{\lambda}}{\mu_{j_s}})$ (so $|U_t| \le \sum_{s=t}^r \operatorname{nnz}(B_{j_s}) = \widetilde{O}(r W_k + \frac{N \kappa^2 \tilde{\lambda}}{\mu_{j_t}})$), Lemma 4.2(3) gives for every $1 \le t \le r - 1$:
$$\left(\prod_{i=1}^t q_i\right) \frac{N \kappa^2 \tilde{\lambda}}{\mu_{j_t}} \le C_0^t \frac{\sqrt{\mu_{j_{t+1}} / \mu_m}}{\mu_{j_t} / \mu_m} \cdot \frac{N \kappa^2 \tilde{\lambda}}{\sqrt{\mu_m \mu_{j_1}}} \le \frac{C_0^{t-1}}{2} \cdot \frac{N \kappa^2 \tilde{\lambda}}{\mu_m} \le C_0^r N$$
because $\mu_m \ge \nu_{\mathrm{base}} \ge 4 \kappa^2 \tilde{\lambda}$. Moreover, since $r \le \lceil \log_2(M+1) \rceil + 1 = O(\log \log n)$ and $C_0 = 16$ is an absolute constant,
$$C_0^r = O\!\left((\log n)^{\log_2 16}\right) = O(\log^4 n) \quad \text{(a fixed polylogarithm, with zero } n^{o(1)} \text{ factor!)}.$$
Similarly, the $W_k$ and endpoint terms sum to
$$C_0^r \sqrt{\frac{\mu_M}{\mu_{j_1}}}\, \widetilde{O}(W_k + k^2) = \widetilde{O}\!\left(\sqrt{\frac{n}{k} \cdot \frac{\nu_{\mathrm{base}}}{\mu_m}}\, (W_k + k^2)\right).$$

**Top-down construction of the geometric grid $j = T, T-1, \dots, 0$.**
- At $j = T$: $H + \mu_T I$ has condition number $\le 2$, so $O(\log n)$ steps of unpreconditioned CG solve each of the $q = O(\log(nT/\delta))$ JL right-hand sides from Lemma 2.2 in $\widetilde{O}(N)$ operations. Check the hard budget bounds $\sum_r u_r \le 6 k$ and $\sum_r w_r u_r \le 6 W_k$ (aborting the $(\tilde{\kappa}, \tilde{\lambda})$ run if violated), run Lemma 2.5 to sample $B_T$, and preprocess $Z_T$ in $\widetilde{O}(W_k + k^{\omega_0})$.
- For $j = T - 1, \dots, M$: $Z_{j+1}$ preconditions $H + \mu_j I$ with condition number $O(\mu_{j+1}/\mu_j) = O(1)$, so PCG solves all $q$ JL systems in $\widetilde{O}(N + W_k + k^2)$ operations; Lemma 2.5 samples $B_j$; preprocess $Z_j$ in $\widetilde{O}(W_k + k^{\omega_0})$. Summing over $T - M = O(\log(n\tilde{\kappa}))$ levels takes $\widetilde{O}(N + k^{\omega_0})$.
- For $m = M - 1, \dots, 0$: build the doubly-exponential suffix operator $Z^{(1)}$ starting from $j_0 = m$. By Lemma 4.2(2), $\mu_{j_1}/\mu_m \le 4^7$, so $Z^{(1)}$ preconditions $H + \mu_m I$ with **constant** condition number $O(1)$! Hence PCG solves each of the $q$ JL systems in $O(\log n)$ iterations, each costing $O(N) + T(Z^{(1)}) = \widetilde{O}(N + \sqrt{n/k}(W_k + k^2))$. Check the hard mass bounds $\sum_r u_r \le 3(k + 4 n \kappa^2 \tilde{\lambda}/\mu_m)$ and $\sum_r w_r u_r \le 3(W_k + 4 N \kappa^2 \tilde{\lambda}/\mu_m)$ (aborting if violated) and run Lemma 2.5 to sample $B_m$. Summing over $M = O(\log n)$ levels takes $\widetilde{O}(N + \sqrt{n/k}(W_k + k^2))$.

**Final solve for $H x = A^\top b$.** Build the doubly-exponential operator $Z^{(1)}$ for $m = 0$ ($\mu_0 = \nu_{\mathrm{base}} = 4 \tilde{\kappa}_{\mathrm{tail}}^2 \tilde{\lambda}$). On the good scale $\tilde{\lambda} \in [\frac{1}{4}\sigma_n^2, \sigma_n^2]$, we have $\mu_{j_1} \le 4^7 \nu_{\mathrm{base}} \le 4^8 \kappa^2 \sigma_n^2$, so $H \preceq H + \mu_{j_1} I \preceq (1 + 4^8 \kappa^2) H$ and thus $Z^{(1)}$ is a fixed SPD preconditioner for $H$ with condition number $O(\kappa^2)$. Running PCG on $H x = A^\top b$ with preconditioner $Z^{(1)}$ for $O(\kappa \log(2\tilde{\kappa}/\varepsilon))$ iterations (capped deterministically!) applies $H$ and $Z^{(1)}$ at most $\widetilde{O}(\kappa)$ times, costing
$$\widetilde{O}\!\left(\kappa \bigl(N + \sqrt{n/k}(W_k + k^2)\bigr)\right).$$
Adding the construction and endpoint preprocessing cost $\widetilde{O}(k^{\omega_0} + N + \sqrt{n/k}(W_k + k^2))$ and taking a union bound over all $O(\log(n\tilde{\kappa}))$ levels gives total failure probability at most $0.01$ at $(s^*, \tilde{\lambda}^*)$ and the asserted exact arithmetic bound. $\square$

---

## 5. Theorem 3: L\"owner-Heinz Powered Ridge Chain ($p \ge 2$)

In Theorem 2, the endpoint call multiplier $\kappa \sqrt{n/k}$ arises because $P_M = B_M^\top B_M + \mu_M I$ approximates $H + \mu_M I$ only once $\mu_M = \Theta(n \kappa^2 / k)$, making $\sqrt{\mu_M / \sigma_n^2} = \Theta(\kappa \sqrt{n/k})$. We now break this $\sqrt{n/k}$ barrier for every fixed integer $p \ge 2$ by compressing the endpoint ridge from $\Theta(\kappa^2 n/k)$ down to $\Theta(\kappa^2 (n/k)^{1/p})$ via implicit $p$-th power ridge leverage sampling, L\"owner-Heinz operator monotonicity, and exact rational quadrature.

### Definition 5.1 (Implicit $p$-th Power Factor and $p$-Hop Support Accounting)
For any fixed integer $p \ge 1$ and nonsingular sparse $A \in \mathbb{R}^{n \times n}$, define
$$C_p := \begin{cases} (A^\top A)^{p/2} & \text{if } p \text{ is even,} \\ A(A^\top A)^{(p-1)/2} & \text{if } p \text{ is odd,} \end{cases}$$
so $C_p^\top C_p = (A^\top A)^p = H^p$. Let $|A|_0 \in \{0,1\}^{n \times n}$ denote the binary sparsity pattern of $A$. Define the integer $p$-hop support vector $v^{(p)} \in \mathbb{Z}_{\ge 1}^n$ recursively by $v^{(0)} = \mathbf{1}_n$, $v^{(1)} = |A|_0 v^{(0)}$, and for $t \ge 1$,
$$v^{(2t)} := |A^\top|_0 v^{(2t-1)}, \qquad v^{(2t+1)} := |A|_0 v^{(2t)}.$$
Put $\widehat{w}_r^{(p)} := \min\{v_r^{(p)}, N\}$, let $W_k^{(p)}(A) := \sum_{j=1}^k \widehat{w}_{(j)}^{(p)}$ be the sum of the $k$ largest entries of $\widehat{w}^{(p)}$, and set $S^{(p)}(A) := \sum_{r=1}^n \widehat{w}_r^{(p)}$.

### Lemma 5.2 (Exact $p$-Hop Extraction and Weighted Mass Bounds)
1. Computing $\widehat{w}^{(p)}$, $W_k^{(p)}(A)$, and $S^{(p)}(A)$ takes $O(p N)$ exact operations.
2. For every $r \in [n]$, row $r$ of $C_p$ satisfies $\operatorname{nnz}(e_r^\top C_p) \le \min\{\widehat{w}_r^{(p)}, n\}$ and can be extracted explicitly in $O(p\, \widehat{w}_r^{(p)} \log n)$ operations without forming $C_p$.
3. If every row of $A$ has at most $d_R$ nonzeros and every column of $A$ has at most $d_C$ nonzeros, then $\widehat{w}_r^{(p)} \le \min\{d_R^{\lceil p/2 \rceil} d_C^{\lfloor p/2 \rfloor}, N\}$ for every $r \in [n]$, so $W_k^{(p)}(A) + \frac{k}{n} S^{(p)}(A) \le 2 k \min\{d_R^{\lceil p/2 \rceil} d_C^{\lfloor p/2 \rfloor}, N\}$.
4. Under $\tilde{\lambda} \in [\frac{1}{4}\sigma_n(A)^2, \sigma_n(A)^2]$ and $\sigma_{k+1}/\sigma_n \le \kappa$, at ridge $\alpha_p = (4 \kappa^2 \tilde{\lambda})^p \rho_p$ with $\rho_p \ge n/k$, the row ridge leverage scores $\tau_r^{(C_p)}(\alpha_p) = e_r^\top C_p (H^p + \alpha_p I)^{-1} C_p^\top e_r$ satisfy
   $$\sum_{r=1}^n \tau_r^{(C_p)}(\alpha_p) \le 2k, \qquad \sum_{r=1}^n \widehat{w}_r^{(p)} \tau_r^{(C_p)}(\alpha_p) \le W_k^{(p)}(A) + \frac{k}{n} S^{(p)}(A).$$

*Proof.* (1) Each matrix-vector product by $|A|_0$ or $|A^\top|_0$ costs $O(N)$. (2) Extracting $e_r^\top C_p$ computes $u_0^\top = e_r^\top$ and iteratively multiplies on the right by $A$ or $A^\top$ (matching the alternating factors of $C_p$ from left to right). Because $A$ is nonsingular, every row and column has at least one nonzero, so $|A|_0 \mathbf{1} \ge \mathbf{1}$ and $|A^\top|_0 \mathbf{1} \ge \mathbf{1}$ coordinatewise; hence by induction the number of elementary scalar multiplications at every step $1 \le t \le p$ is at most $v_r^{(p)}$, and dense fallback costs $O(N)$ per step, giving $O(p\, \widehat{w}_r^{(p)} \log n)$ including sparse merge/sort. (3) Immediate by induction on $t$. (4) Since $C_p^\top C_p = H^p$ has eigenvalues $\sigma_i^{2p}$, splitting into $P_{\le k}$ and $P_{>k}$ as in Lemma 4.1 gives $\sum_r \tau_r^{\mathrm{top}} \le k$, $\sum_r \widehat{w}_r^{(p)} \tau_r^{\mathrm{top}} \le W_k^{(p)}(A)$, and $\|e_r^\top C_p P_{>k}\|_2^2 \le \|C_p P_{>k}\|_2^2 = \sigma_{k+1}^{2p} \le (4 \kappa^2 \tilde{\lambda})^p$, so $\tau_r^{\mathrm{tail}} \le (4\kappa^2\tilde{\lambda})^p / \alpha_p = 1/\rho_p \le k/n$. Summing over $r \in [n]$ gives the bounds. $\square$

### Lemma 5.3 (L\"owner-Heinz Active-Coordinate Rational Endpoint Operator)
Fix an integer $p \ge 2$, $\nu_L > 0$, $\alpha_p = \nu_L^p$, and suppose $B \in \mathbb{R}^{m \times n}$ satisfies
$$\frac{1}{2}(H^p + \alpha_p I) \preceq B^\top B + \alpha_p I \preceq \frac{3}{2}(H^p + \alpha_p I),$$
with $m = \widetilde{O}(k)$, active column set $T_L = \{q \in [n] : B[:, q] \ne 0\}$, and $\|B\|_2^2 \le 2 n^{2p}$. Let $r = 1 + 1/p$, $M_{\mathrm{quad}} := \lceil 1 + 2 n^{2p} / \alpha_p \rceil$, and let $R_p(x) = c_p \sum_{j = -J_-}^{J_+} r^{(p-1)j}/(x + r^{pj})$ be the rational quadrature from Lemma 2.4 ($J_- = 12$, $J_+ = \lceil \log_2 M_{\mathrm{quad}} \rceil + 8p$). For each shift $\mu_j := \alpha_p (1 + r^{pj})$ ($-J_- \le j \le J_+$), let $Z^{(j)}$ be the exact-arithmetic Woodbury-OSNAP-Chebyshev fixed SPD operator for $(B^\top B + \mu_j I)^{-1}$ constructed as in Theorem 2 with accuracy $\vartheta_{\mathrm{end}} \le 0.01 \cdot \mu_j / (2 n^{2p} + \mu_j)$, so $(1 - 0.01)(B^\top B + \mu_j I)^{-1} \preceq Z^{(j)} \preceq (1 + 0.01)(B^\top B + \mu_j I)^{-1}$. Define
$$Z_L := \frac{c_p \alpha_p}{\nu_L} \sum_{j = -J_-}^{J_+} r^{(p-1)j} Z^{(j)}.$$
Then $Z_L$ is a fixed SPD linear operator on $\mathbb{R}^n$ such that:
1. $\frac{1}{4}(H + \nu_L I)^{-1} \preceq Z_L \preceq 4(H + \nu_L I)^{-1}$.
2. Outside $T_L$, $Z_L$ acts as exact scalar multiplication by $\gamma_L := \frac{c_p \alpha_p}{\nu_L} \sum_{j=-J_-}^{J_+} \frac{r^{(p-1)j}}{\mu_j} \in \mathbb{Q}_{>0}$.
3. Preprocessing all $J_- + J_+ + 1 = O(p \log(n\tilde{\kappa}))$ terms costs $\widetilde{O}(\operatorname{nnz}(B) + k^{\omega_0})$ exact operations, and applying $Z_L$ to any lazy vector $y$ (with restriction $y_{T_L}$ in $R_{T_L}$ time) costs $R_{T_L} + \widetilde{O}(\operatorname{nnz}(B) + k^2)$ exact operations.

*Proof.* Put $X := \alpha_p^{-1} B^\top B + I \in \mathbb{S}_{++}^{n \times n}$. Its eigenvalues lie in $[1, M_{\mathrm{quad}}]$. By the $1\%$ inner-operator accuracy of each $Z^{(j)}$ and Lemma 2.4,
$$Z_L \approx_{1.01} \frac{c_p \alpha_p}{\nu_L} \sum_{j=-J_-}^{J_+} r^{(p-1)j} (B^\top B + \alpha_p(1 + r^{pj})I)^{-1} = \frac{1}{\nu_L} R_p(X) \approx_{1.06} \frac{1}{\nu_L} X^{-1/p} = (B^\top B + \alpha_p I)^{-1/p}.$$
Now apply the **L\"owner-Heinz theorem** ($t \mapsto t^{1/p}$ is operator monotone on $\mathbb{S}_{++}^{n \times n}$ for every $p \ge 1$) to $\frac{1}{2}(H^p + \alpha_p I) \preceq B^\top B + \alpha_p I \preceq \frac{3}{2}(H^p + \alpha_p I)$:
$$2^{-1/p} (H^p + \alpha_p I)^{1/p} \preceq (B^\top B + \alpha_p I)^{1/p} \preceq (3/2)^{1/p} (H^p + \alpha_p I)^{1/p}.$$
For all scalars $\lambda \ge 0$ and $\nu_L > 0$, elementary convexity gives $2^{-(p-1)/p}(\lambda + \nu_L) \le (\lambda^p + \nu_L^p)^{1/p} \le \lambda + \nu_L$, hence $2^{-(p-1)/p}(H + \nu_L I) \preceq (H^p + \alpha_p I)^{1/p} \preceq H + \nu_L I$. Inverting both chains (matrix inversion reverses Loewner order on SPD matrices) gives
$$\frac{1}{1.01 \cdot 1.06 \cdot (3/2)^{1/p}} (H + \nu_L I)^{-1} \preceq Z_L \preceq 1.01 \cdot 1.06 \cdot 2^{1/p} \cdot 2^{(p-1)/p} (H + \nu_L I)^{-1}.$$
Since $(3/2)^{1/p} \le \sqrt{3/2} < 1.23$, $1.01 \cdot 1.06 \cdot 1.23 < 1.32 < 4$, and $1.01 \cdot 1.06 \cdot 2 < 2.15 < 4$, property (1) holds. Property (2) holds because every $Z^{(j)}$ acts as exact diagonal scaling $\mu_j^{-1}$ outside $T_L$. Property (3) follows because all $O(p \log(n\tilde{\kappa}))$ shifts share the same $B$ and active set $T_L$; each shift takes $\widetilde{O}(\operatorname{nnz}(B) + k^{\omega_0})$ preprocessing (in fact, one shared OSNAP sketch $G = B \Pi^\top$ and one product $G G^\top$ suffice for all shifts, requiring only $O(p \log(n\tilde{\kappa}))$ inversions of $G G^\top + \mu_j I$ via (P3)) and $\widetilde{O}(\operatorname{nnz}(B) + k^2)$ per application. $\square$

### Theorem 3 (L\"owner-Heinz Powered Doubly-Exponential Ridge Chain, Fixed $p \ge 2$)
Let $A \in \mathbb{R}^{n \times n}$ be nonsingular with $N = \operatorname{nnz}(A)$ and $\sigma_{k+1}(A)/\sigma_n(A) \le \kappa$. Fix any attained $\omega_0 > 2$ and any fixed integer $p \ge 2$. Let $E_p(A) := \min\bigl\{W_k^{(p)}(A) + \frac{k}{n} S^{(p)}(A),\, k N\bigr\}$. There is a randomized exact-arithmetic algorithm that, with probability at least $0.99$, outputs $\hat{x}$ with $\|A\hat{x} - b\|_2 \le \varepsilon \|b\|_2$ in at most
$$\widetilde{O}\!\left(k^{\omega_0} + N\kappa + \kappa \left(\frac{n}{k}\right)^{\frac{1}{2p}}\bigl(W_k(A) + E_p(A) + k^2\bigr)\right)$$
exact arithmetic operations (and symmetrically with $A^\top$ in place of $A$), where $\widetilde{O}(\cdot)$ hides only a fixed power of $L_{\mathrm{in}} = 1 + \log(n\kappa_2(A)/\varepsilon)$ (with constants depending on fixed $p$).

*Proof.* Normalize $A, b$ by Lemma 2.1 so $1 \le \sigma_1(A) \le n$, handle boundary cases deterministically as in Theorem 1, and run the doubly-exponential outer search over $(\tilde{\kappa}_s, \tilde{\lambda})$ with $\tilde{\lambda} = n^2 \cdot 4^{-j_0}$.

**Exact power-of-$4$ compressed endpoint scale.** Round $\kappa$ up to $\tilde{\kappa}_{\mathrm{tail}} = 2^{\lceil \log_2 \kappa \rceil}$, set $\nu_{\mathrm{base}} := 4 \tilde{\kappa}_{\mathrm{tail}}^2 \tilde{\lambda}$, and set
$$M_p := \left\lceil \frac{1}{p} \log_4\!\left(\frac{n}{k}\right) \right\rceil, \qquad \nu_L := 4^{M_p} \nu_{\mathrm{base}}, \qquad \alpha_p := \nu_L^p = (4 \tilde{\kappa}_{\mathrm{tail}}^2 \tilde{\lambda})^p \cdot 4^{p M_p}.$$
Check the exact arithmetic properties:
- $\rho_p := 4^{p M_p} \in [n/k,\; 4^p n/k]$, so $\nu_L / \nu_{\mathrm{base}} = 4^{M_p} = O((n/k)^{1/p})$ and $\sqrt{\nu_L / \sigma_n^2} = O(\kappa (n/k)^{1/(2p)})$.
- Both $\nu_L$ and $\alpha_p = \nu_L^p$ are exact squares of rational numbers, and $\mu_j := 4^j \nu_{\mathrm{base}}$ for $0 \le j \le M_p$ is an exact power-of-$4$ geometric grid matching Lemma 4.2!

**Stage 1: Top-down implicit construction of $B^{(p)}$ and $Z_L$ for $H^p + \alpha_p I$.** If $\alpha_p \ge n^{2p}$, then $\nu_L \ge n^2 \ge \|H\|_2$, so $Z_L := \nu_L^{-1} I$ satisfies Lemma 5.3 directly with zero preprocessing; assume hereafter $\alpha_p < n^{2p}$, so any matrix $B$ with $B^\top B + \alpha_p I \preceq \frac{3}{2}(H^p + \alpha_p I)$ obeys $\|B\|_2^2 \le \frac{3}{2} n^{2p} + \frac{1}{2}\alpha_p \le 2 n^{2p}$. Let $T_p := \max\{0, \lceil \log_4(n^{2p} / \alpha_p) \rceil\} = O(p \log(n\tilde{\kappa}))$ and define the high geometric grid $\beta_\ell := 4^\ell \alpha_p$ ($\ell = 0, \dots, T_p$). Every $\beta_\ell$ is an exact rational square with $\sqrt{\beta_\ell} = 2^\ell \sqrt{\alpha_p}$, and $\beta_{T_p} \ge n^{2p} \ge \|H^p\|_2$. For $\ell = T_p, T_p - 1, \dots, 0$:
1. Estimate the row ridge leverage scores $\tau_r^{(C_p)}(\beta_\ell)$ of $C_p$ using Lemma 2.2 with implicit products by $C_p$ and $C_p^\top$ (each costing $O(p N)$). Solve each of the $q = O(\log(n T_p/\delta))$ systems $(H^p + \beta_\ell I) x = g$ by PCG using the identity preconditioner if $\ell = T_p$ (condition number $\le 2$) or the already-constructed Woodbury-OSNAP-Chebyshev solver $Z_{\mathrm{hi}, \ell+1}$ for $(B_{(\ell+1)}^\top B_{(\ell+1)} + \beta_{\ell+1} I)^{-1}$ if $\ell < T_p$ (condition number $O(\beta_{\ell+1}/\beta_\ell) = O(1)$). Each PCG step costs $O(p N) + \widetilde{O}(E_p(A) + k^2)$.
2. Verify the hard mass caps $\sum_r u_r \le 6k$ and $\sum_r \widehat{w}_r^{(p)} u_r \le 3(W_k^{(p)}(A) + \frac{k}{n} S^{(p)}(A))$ (aborting if violated), run Lemma 2.5 with row weights $\widehat{w}_r^{(p)}$ to select $O(k \log(n T_p / \delta))$ row indices, and extract those sampled rows of $C_p$ explicitly into $B_{(\ell)}$ using Lemma 5.2(2) in $\widetilde{O}(E_p(A))$ exact operations.
3. If $\ell > 0$, preprocess the single-shift Woodbury-OSNAP-Chebyshev solver $Z_{\mathrm{hi}, \ell}$ for $B_{(\ell)}^\top B_{(\ell)} + \beta_\ell I$ in $\widetilde{O}(E_p(A) + k^{\omega_0})$ operations.

At $\ell = 0$, set $B^{(p)} := B_{(0)}$ and construct the L\"owner-Heinz rational-quadrature endpoint operator $Z_L$ from Lemma 5.3 in $\widetilde{O}(E_p(A) + k^{\omega_0})$ operations. Total cost of Stage 1 across all $T_p = O(p \log(n\tilde{\kappa}))$ levels is $\widetilde{O}(N + E_p(A) + k^{\omega_0})$.

**Stage 2: Doubly-exponential primal ridge chain on $A$ from $\mu_{M_p} = \nu_L$ down to $\mu_0 = \nu_{\mathrm{base}}$.** Construct the sampled row matrices $B_m$ of $A$ for $m = M_p - 1, \dots, 0$ exactly as in Theorem 2, replacing the endpoint $Z_M$ by $Z_L$ from Lemma 5.3! Since Lemma 5.3(1) gives $\frac{1}{4}(H + \nu_L I)^{-1} \preceq Z_L \preceq 4(H + \nu_L I)^{-1}$, the top-step Chebyshev interval at $t = r - 1$ is $[\frac{1}{8}\frac{\mu_{j_{r-1}}}{\nu_L}, 6]$ with condition number $48 \frac{\nu_L}{\mu_{j_{r-1}}}$ and degree $q_{r-1} = 8 \cdot 2^{M_p - j_{r-1}} \le C_0 \sqrt{\nu_L / \mu_{j_{r-1}}}$ (still within $C_0 = 16$!). By Lemma 5.3(2), $Z_L$ is exact scalar multiplication $\gamma_L$ outside its active set $T_L$ ($|T_L| \le \operatorname{nnz}(B^{(p)}) = \widetilde{O}(E_p(A))$), so the static-index query-lazy invariant holds verbatim with $|U_t| \le \widetilde{O}(r W_k(A) + E_p(A) + \frac{N \kappa^2 \tilde{\lambda}}{\mu_{j_t}})$.

For every $m \in \{0, \dots, M_p - 1\}$, applying $Z^{(1)}$ calls $Z_L$ at most
$$C_0^r \sqrt{\frac{\nu_L}{\mu_{j_1}}} = O(\log^4 n) \cdot \left(\frac{n}{k}\right)^{\frac{1}{2p}}$$
times, while the tail terms across levels $t = 1, \dots, r - 1$ remain bounded by $C_0^r N = O(N \log^4 n)$ by Lemma 4.2(3). Hence one application of $Z^{(1)}$ costs
$$\widetilde{O}\!\left(N + \left(\frac{n}{k}\right)^{\frac{1}{2p}}\bigl(W_k(A) + E_p(A) + k^2\bigr)\right).$$
Building all $M_p = O(\log n)$ levels costs $\widetilde{O}(N + (n/k)^{1/(2p)}(W_k(A) + E_p(A) + k^2))$. Finally, running $O(\kappa \log(2\tilde{\kappa}/\varepsilon))$ outer PCG iterations on $H x = A^\top b$ with preconditioner $Z^{(1)}$ for $m = 0$ achieves $\|A\hat{x} - b\|_2 \le \varepsilon \|b\|_2$ in the asserted bound. $\square$

---

## 6. Theorem 4: Combined Solver and Complete KE-01 Closure Regimes

Because $N$, $W_k(A)$, $W_k(A^\top)$, $W_k^{(p)}(A)$, and $S^{(p)}(A)$ are all explicitly computable in $O(p N)$ exact operations before choosing a solver, we obtain a single adaptive solver matching the best bound across CGLS, dense elimination, Theorem 1, Theorem 2, and Theorem 3 (for any fixed finite set $p \in \{2, \dots, p_{\max}(\omega_0)\}$).

### Theorem 4 (Combined Adaptive Solver)
Fix any attained $\omega_0 > 2$ and set $p_{\max} := \left\lceil \frac{1}{2(\omega_0 - 2)} + \frac{1}{2} \right\rceil$. Given any KE-01 instance $(A, b, \varepsilon, k, \kappa)$, evaluating the exact structural counts in $O(p_{\max} N)$ operations and dispatching to the solver with minimum predicted cost achieves exact arithmetic complexity
$$\widetilde{O}\!\left(\min\!\left\{N(k + \kappa),\; n^{\omega_0},\; k^{\omega_0} + \kappa\sqrt{n}\,N^{3/4} + \kappa\sqrt{n}\,k^{3/2},\; k^{\omega_0} + N\kappa + \min_{1 \le p \le p_{\max}} \kappa\left(\frac{n}{k}\right)^{\frac{1}{2p}}(W_k + E_p + k^2)\right\}\right)$$
with probability at least $0.99$, where $W_k + E_p$ is minimized over the two orientations $A$ and $A^\top$ (with $E_1 := W_k$).

### Corollary 4.1 (Full KE-01 Closure for All Bounded-Degree Matrices and All $\omega_0 > 2$)
For every fixed attained $\omega_0 > 2$, every constant-tail ($\kappa = O(1)$) sparse nonsingular matrix $A \in \mathbb{R}^{n \times n}$ with maximum row and column support $d \le (\log n)^c$ (arbitrary non-flat tail, arbitrary $\kappa_2(A)$) is solved by Theorem 4 in
$$\widetilde{O}\!\left(k^{\omega_0} + N\right)$$
exact arithmetic operations, attaining the exact KE-01 target.

*Proof.* Choose $p = p_{\max} = \lceil \frac{1}{2(\omega_0 - 2)} + \frac{1}{2} \rceil$. Then $2 + \frac{1}{2p - 1} \le \omega_0$. By Young's inequality with dual exponents $(2p,\, \frac{2p}{2p-1})$,
$$\left(\frac{n}{k}\right)^{\frac{1}{2p}} k^2 = n^{\frac{1}{2p}} \cdot k^{2 - \frac{1}{2p}} \le n + k^{\frac{2 - 1/(2p)}{1 - 1/(2p)}} = n + k^{2 + \frac{1}{2p-1}} \le N + k^{\omega_0}.$$
Meanwhile $W_k + E_p = O(k d^p) = \widetilde{O}(k)$, so $(n/k)^{1/(2p)}(W_k + E_p) = \widetilde{O}(n^{1/(2p)} k^{1 - 1/(2p)}) = \widetilde{O}(n) = \widetilde{O}(N)$. $\square$

### Corollary 4.2 (Full KE-01 Closure on 100% of Uniformly Sparse $(d, k)$ Inputs for All $\omega_0 \ge 2.4$)
Let $\omega_0 \ge 2.4$ (including Strassen $\omega_0 = \log_2 7 \approx 2.807$ and classical $\omega_0 = 3$). For every uniformly sparse nonsingular matrix $A \in \mathbb{R}^{n \times n}$ with maximum row and column support $d$ ($N = \Theta(n d)$, for *any* $1 \le d \le n$), *any* $k \in \{0, \dots, n-1\}$, arbitrary non-flat tail with $\kappa = O(1)$, and arbitrary $\kappa_2(A)$, Theorem 4 (using only $p \in \{1, 2\}$) solves $Ax = b$ in
$$\widetilde{O}\!\left(k^{\omega_0} + N\right)$$
exact arithmetic operations. Moreover, for $\omega_0 \in [7/3, 2.4)$, parametrizing $d = n^x$ and $k = n^y$ ($0 \le x, y \le 1$), the exact maximum exponent excess over $T^*(x, y) = \max(1 + x, \omega_0 y)$ across all $(x, y) \in [0, 1]^2$ is
$$\Delta(\omega_0) = \frac{12 - 5\omega_0}{8\omega_0 - 3} = \frac{5(2.4 - \omega_0)}{8\omega_0 - 3},$$
attained uniquely at $(x_*, y_*) = \bigl(\frac{\omega_0 + 3}{8\omega_0 - 3},\, \frac{9}{8\omega_0 - 3}\bigr)$. At $\omega_0 = 2.371339$, this reduces the worst-case excess from $\frac{3 - \omega_0}{2\omega_0} \approx 0.13255$ (in [4]) to $\Delta(2.371339) \approx 0.00897$ (a $14.8\times$ reduction).

*Proof.* Parametrize $d = n^x$ and $k = n^y$ ($0 \le x, y \le 1$), with KE-01 target exponent $T^*(x, y) = \max(1 + x, \omega_0 y)$.
- Theorem 2 ($p = 1$) gives exponent $T_1(x, y) = \max(1 + x,\, \frac{1}{2} + \frac{3}{2}y,\, \omega_0 y)$, which strictly exceeds $T^*(x, y)$ if and only if
  $$x < \frac{3}{2} y - \frac{1}{2} \qquad \text{and} \qquad y < \frac{1}{2\omega_0 - 3}.$$
- Theorem 3 ($p = 2$) gives exponent $T_2(x, y) = \max(1 + x,\, \frac{1}{4} + \frac{3}{4}y + 2x,\, \frac{1}{4} + \frac{7}{4}y,\, \omega_0 y)$. Since $\omega_0 \ge 7/3$, Young's inequality gives $\frac{1}{4} + \frac{7}{4}y \le \max(1,\, \frac{7}{3}y) \le T^*(x, y)$ everywhere. Thus $T_2(x, y)$ strictly exceeds $T^*(x, y)$ if and only if
  $$\frac{1}{4} + \frac{3}{4}y + 2x > 1 + x \iff x > \frac{3}{4}(1 - y), \qquad \text{and} \qquad \frac{1}{4} + \frac{3}{4}y + 2x > \omega_0 y.$$
- Combining $\frac{3}{4}(1 - y) < x < \frac{3}{2}y - \frac{1}{2}$ requires $\frac{5}{4} < \frac{9}{4}y$, i.e., $y > \frac{5}{9}$. Whenever $\omega_0 \ge 2.4 = \frac{12}{5}$, we have $\frac{1}{2\omega_0 - 3} \le \frac{5}{9}$, so the two open failure regions are completely disjoint and $\min(T_1(x,y), T_2(x,y)) = T^*(x,y)$ for all $(x,y) \in [0,1]^2$.
- For $\omega_0 \in [7/3, 2.4)$, maximizing the concave-over-region piecewise-linear excess $\min(T_1, T_2) - \max(1 + x, \omega_0 y)$ over $[0,1]^2$ attains its unique global maximum where the two active upper bounds meet ($T_1 = T_2$) and the two target terms meet ($1 + x = \omega_0 y$):
  $$\frac{1}{2} + \frac{3}{2}y = \frac{1}{4} + \frac{3}{4}y + 2x \implies x = \frac{1}{8} + \frac{3}{8}y, \qquad 1 + x = \omega_0 y \implies y_* = \frac{9}{8\omega_0 - 3},\quad x_* = \frac{\omega_0 + 3}{8\omega_0 - 3}.$$
  Indeed, increasing $x$ raises $1 + x$ at rate $1$ while raising $T_2$ at rate $2$ and leaving $T_1$ constant, so at any maximum $T_1 = T_2$; along $x = \frac{1}{8} + \frac{3}{8}y$, $T_1 - (1+x) = \frac{9}{8}y - \frac{5}{8}$ increases with $y$ while $T_1 - \omega_0 y = \frac{1}{2} - (\omega_0 - \frac{3}{2})y$ decreases with $y$ (since $\omega_0 > 3/2$), proving uniqueness of $(x_*, y_*)$. Substituting yields $T^*(x_*, y_*) = \frac{9\omega_0}{8\omega_0 - 3}$, $T_1(x_*, y_*) = T_2(x_*, y_*) = \frac{4\omega_0 + 12}{8\omega_0 - 3}$, and $\Delta(\omega_0) = \frac{12 - 5\omega_0}{8\omega_0 - 3}$. Meanwhile, Theorem 2 alone (matching [4]'s exponent region) achieves its maximum excess at $x = 0, y = 1/\omega_0$, with value $\frac{1}{2} + \frac{3}{2\omega_0} - 1 = \frac{3 - \omega_0}{2\omega_0}$. $\square$

### Corollary 4.3 (Full KE-01 Closure on Holden's Gram-Fill Family and One-Sided Heavy Matrices)
Every sparse matrix $A \in \mathbb{R}^{n \times n}$ with $\kappa = O(1)$ whose sparser orientation satisfies $\min\{W_k(A), W_k(A^\top)\} \le N \sqrt{k/n}$ (including Holden's Gram-fill family $A_n = \begin{pmatrix} n & \mathbf{1}^\top \\ 0 & I_{n-1} \end{pmatrix}$ where $W_k(A_n^\top) = 2k$, and power-law sparse matrices with $w_{(j)} \le O(N/(j\sqrt{nk}))$) is solved by Theorem 2 in $\widetilde{O}(k^3 + N)$ for $\omega_0 = 3$, and by Theorem 4 in $\widetilde{O}(k^{\omega_0} + N)$ whenever additionally $k^2 \sqrt{n/k} \le \max\{N, k^{\omega_0}\}$ or $p$-hop degrees are polylogarithmic.

---

## 7. Exact Characterization of the Remaining Open Frontier for Universal KE-01

Our Theorems 1-4 isolate the **exact three obstructions** that separate our results from a universal $\widetilde{O}(k^{\omega_0} + N\kappa)$ resolution of KE-01:

1. **The $\omega_0 < 2.4$ medium-density sliver ($d \approx n^{0.336}, k \approx n^{0.564}$).** For $\omega_0 \in (2, 2.4)$ and uniform degree $d = n^x$, the integer power $p = 2$ yields $E_2 = O(k d^2)$ while $p = 1$ yields $(n/k)^{1/2} k^2$. Closing the remaining $\Delta(\omega_0) = \frac{5(2.4 - \omega_0)}{8\omega_0 - 3}$ gap (equal to $0.008973$ at $\omega_0 = 2.371339$) would require either a way to sparsify $C_2 = A^\top A$ below $d^2$ nonzeros per row without losing operator monotonicity in $H^2$, or a fractional-power analogue $H^{3/2}$ with row sparsity $O(d^{3/2})$.
2. **Large-$\kappa$, large-$k$ endpoint coupling ($\kappa k^2$ vs. $k^{\omega_0} + N\kappa$).** Whenever an iterative solver applies a dense $k \times k$ core inverse (cost $\Omega(k^2)$ per application) inside $\Omega(\kappa)$ outer iterations, it incurs $\kappa k^2$. For $N = n$, $k = n^{0.6}$, $\kappa = n^{0.5} < k$, and $\omega_0 = 2.371$, we have $\kappa k^2 = n^{1.7} \gg N\kappa + k^{\omega_0} = n^{1.5} + n^{1.423}$. Avoiding $\kappa k^2$ requires decoupling the $k$-dimensional outlier solve from the $\kappa$-step tail solve (as in exact invariant-subspace deflation, where the $k \times k$ inverse is applied only once) without forming a dense $n \times k$ basis.
3. **Simultaneously heavy-row and heavy-column non-uniform matrices.** When a matrix has $h \gg k$ heavy rows *and* $h \gg k$ heavy columns (so both $W_k(A)$ and $W_k(A^\top)$ are $\Theta(N)$), row sampling retains $\Theta(N)$ nonzeros at the endpoint $\nu_L$, forcing reliance on Theorem 1's $\widetilde{O}(k^{\omega_0} + \kappa\sqrt{n}\,N^{3/4} + \kappa\sqrt{n}\,k^{3/2})$ primal-dual bound. Closing the gap from $\kappa \sqrt{n}\,N^{3/4}$ to $N\kappa$ requires an active-coordinate compression mechanism that simultaneously handles heavy rows and heavy columns without inflating the outlier rank (naive binary-tree row splitting creates $h$ independent outlier variables whenever $h$ heavy rows lie near a $k$-dimensional subspace).

**Note on lower bounds.** No unconditional super-linear arithmetic lower bound is known in the direct-access Real-RAM model (even for general sparse linear systems without the outlier promise). Moreover, because KE-01 asks for a single right-hand side $A^{-1} b$ (output size $n$) rather than $k$ right-hand sides, reductions from square or rectangular matrix multiplication ($V^\top U \in \mathbb{R}^{k \times k}$ or $k$ sequential online matrix-vector queries as in OMv) do not yield lower bounds exceeding $\Omega(k^{\omega_0} + N)$: in particular, for block systems $A = \begin{pmatrix} I_n & -L G_1 \\ L G_2^\top & I_k \end{pmatrix}$ satisfying $\sigma_{\min}(A) \ge 1/\kappa$, the single-vector Schur solve can itself be preconditioned in $\widetilde{O}(N + k^{\omega_0})$ via sparse approximate matrix multiplication. Thus the universal KE-01 bound remains plausible, and Theorems 1-4 show that it already holds across all bounded-degree regimes (all $\omega_0 > 2$) and all uniformly sparse regimes (all $\omega_0 \ge 2.4$, $\kappa = O(1)$).

---

## References

[1] N. Amsel et al., *Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*, arXiv:2602.05394v3 (2026), Definition 2.4 and Problem 2.5; OpenProblemsInNLA entry KE-01 (`linear-systems-and-elimination/KE-01`).

[2] S. Holden, *KE-01: Exact-arithmetic bounds, a flat-tail special case, and the remaining sparsity gap*, OpenProblemsInNLA partial-results submission (12 September 2026).

[3] M. Derezi\'nski and A. Sidford, *Approaching Optimality for Solving Dense Linear Systems with Low-Rank Structure*, SODA 2026, pp. 925-938; full version arXiv:2507.11724 (2025).

[4] Y. P. Liu, H.-A. Nguyen, R. Peng, and J. Yang, *Faster Solvers for Sparse Systems with Large Spectral Outliers*, manuscript (2026).

[5] J. Alman, R. Duan, V. Vassilevska Williams, Y. Xu, Z. Xu, and R. Zhou, *More Asymmetry Yields Faster Matrix Multiplication*, SODA 2025.

[6] J. Nelson and H. L. Nguyen, *OSNAP: Faster numerical linear algebra algorithms via sparser subspace embeddings*, FOCS 2013; arXiv:1211.1002, Theorem 9.

[7] M. B. Cohen, *Nearly Tight Oblivious Subspace Embeddings by Trace Inequalities*, SODA 2016, Theorem 4.2.

[8] J. A. Tropp, *User-Friendly Tail Bounds for Sums of Random Matrices*, Foundations of Computational Mathematics 12(4) (2012), 389-434, Theorem 1.6.

[9] M. B. Cohen, C. Musco, and C. Musco, *Input Sparsity Time Low-Rank Approximation via Ridge Leverage Score Sampling*, SODA 2017, Theorem 1.

[10] J. R. Bunch and J. E. Hopcroft, *Triangular Factorization and Inversion by Fast Matrix Multiplication*, Mathematics of Computation 28(125) (1974), 231-236.

[11] M. R. Hestenes and E. Stiefel, *Methods of Conjugate Gradients for Solving Linear Systems*, Journal of Research of the National Bureau of Standards 49 (1952), 409-436.

[12] N. Hale, N. J. Higham, and L. N. Trefethen, *Computing $A^\alpha$, $\log(A)$, and Related Matrix Functions by Contour Integrals*, SIAM Journal on Numerical Analysis 46(5) (2008), 2505-2523.
