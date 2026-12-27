# Symmetric Square-Root Upper Bounds, Improved Rank-3 Lower Bounds, and Structural Barriers for TR-03 (Simons Workshop 2026 Problem 4.7)

## 1. Problem Statement and Main Results

Let $n \ge 3$, $1 \le k \le n - 2$, and $m = n - k$. For a positive spectrum $\lambda = (\lambda_1, \dots, \lambda_n) \in (0, \infty)^n$ ordered as $\lambda_1 \ge \cdots \ge \lambda_n > 0$ and a real orthogonal matrix $V \in O(n)$, set $K_V = V^T \operatorname{diag}(\lambda) V$. For a coordinate subset $I \subset \{1, \dots, n\}$ of size $|I| = k$, denote the trace error of the rank-$k$ Nystrom approximation using pivots $I$ by
$$
\mathcal{E}_I(K_V) = \operatorname{tr}\!\bigl(K_V - (K_V)_{:I} (K_V)_{II}^{-1} (K_V)_{I:}\bigr).
$$
OpenProblemsInNLA Problem TR-03 (posed in Section 4.2, Problem 4.7 of the Simons Workshop 2026 report, arXiv:2602.05394v3, following Fornace and Lindsey, arXiv:2407.01698v2) defines
$$
x_k(\lambda) = \max_{V \in O(n)} \min_{|I| = k} \mathcal{E}_I(K_V), \qquad
y_k(\lambda) = (k + 1)\frac{e_{k+1}(\lambda)}{e_k(\lambda)}, \qquad
R_{n,k} = \sup_{\lambda \in (0, \infty)^n} \frac{y_k(\lambda)}{x_k(\lambda)},
$$
where $e_j(\lambda) = \sum_{|S| = j} \prod_{i \in S} \lambda_i$ is the $j$-th elementary symmetric polynomial. The endpoints $R_{n,1} = 1$ (Holden, 2026-09-12) and $R_{n,n-1} = 1$ are known, leaving $n \ge 4$ and $2 \le k \le n - 2$.

Previously, Sidney Holden (2026-09-13 and 2026-09-14, OpenProblemsInNLA TR-03) proved:
- the all-spectrum upper bound $R_{n,k} \le \min\{k + 1,\, n - k,\, 2^{34} e^{2560} \sqrt{k}\}$, leaving open both an all-spectrum $O(\sqrt{n - k})$ bound in the strongly unbalanced regime $n - k \ll k$ and the astronomical constant $2^{34} e^{2560} \approx 1.08 \times 10^{1122}$;
- the square-frame upper bound $\mathcal{F}(n, r) \le r + \frac{5}{6} r(n - r)$ via real three-term Plucker relations on octahedral patches, giving the constant lower bound $R_{n,k} \ge \frac{6(k+1)}{5k+6} \ge \frac{9}{8}$ (limiting to $6/5$ as $k \to \infty$).

In this note we establish four main results that close the strongly unbalanced upper-bound regime, slash the universal constant by over 1076 orders of magnitude, strictly sharpen the universal and $m = 2$ lower bounds, and clarify the exact structural barrier to growing lower bounds via the 1997 Goreinov-Tyrtyshnikov-Zamarashkin (GTZ) conjecture (OpenProblemsInNLA RA-18).

### Main Theorems

**Theorem 1 (All-Spectrum Symmetric Square-Root Upper Bound).**
*For every $n \ge 4$, every $2 \le k \le n - 2$, and every $\lambda \in (0, \infty)^n$, writing $m = n - k$ and $s = \min(k, m)$,*
$$
R_{n,k} \;\le\; \min\bigl\{k + 1,\; n - k,\; C \sqrt{\min(k, n - k)}\bigr\}, \qquad C = 24{,}192\, e^{94} < 1.62 \times 10^{45}.
$$

In particular, this completely resolves the strongly unbalanced regime $n - k \ll k$ left open by Holden (2026-09-14), where previously only $O(\min(n - k, \sqrt{k}))$ was known. The proof in Regime I ($k \ge 12m$) introduces a direct finite-spectrum method avoiding Holden's scalar finite-to-infinite loss: a strengthened capped-tail spectral counting inequality, a harmonic-block clipping criterion, a deterministic real-DFT precision-group construction, and a non-commuting regularized trace-inverse inequality.

**Theorem 2 (Universal Rank-3 Plucker-Square Bound and Sharpened All-$(n,k)$ Lower Bound).**
*Let $\operatorname{St}(n, r) = \{Q \in \mathbb{R}^{n \times r} : Q^T Q = I_r\}$ and define the square-frame minimax*
$$
\mathcal{F}(n, r) = \max_{Q \in \operatorname{St}(n, r)} \min_{|J| = r} \operatorname{tr}\!\bigl((Q_J Q_J^T)^{-1}\bigr)
$$
*(with $\operatorname{tr}((Q_J Q_J^T)^{-1}) = +\infty$ when $Q_J$ is singular). For all $n \ge 4$ and $2 \le r \le n - 2$,*
$$
\mathcal{F}(n, r) \;\le\; \frac{2}{3} r(n - r) + \frac{4}{3} r.
$$
*Combining with complementary duality $\mathcal{F}(n, m) - m = \mathcal{F}(n, k) - k$ yields, for every $n \ge 4$ and $2 \le k \le n - 2$ ($m = n - k$),*
$$
\mathcal{F}(n, m) \;\le\; \frac{2}{3} k m + m + \frac{1}{3} \min(k, m), \qquad
R_{n,k} \;\ge\; \frac{3(k + 1) m}{2 k m + 3 m + \min(k, m)}.
$$

Theorem 2 strictly improves Holden's bound $m + \frac{5}{6} k m$ for every $n \ge 5$ and $2 \le k \le n - 2$ (and strictly improves $\mathcal{F}(n, r) \le r + \frac{5}{6} r(n - r)$ whenever $n - r \ge 3$), pushing the universal lower bound from $6/5 = 1.20$ to $3/2 = 1.50$ as $\min(k, n - k) \to \infty$ (and to $9/7$ for $k = 2$, $3/2$ for $k = n - 2$ as $n \to \infty$).

**Theorem 3 (Exact Solution for $m = 2$, Sharp Weighted $(m+1, m)$ Bound, and Exact $(4, 2)$ Value).**
1. *For every $n \ge 3$, $\mathcal{F}(n, 2) \le \frac{4}{3} n$, with exact equality $\mathcal{F}(3h, 2) = 4h = \frac{4}{3} n$ for every integer $h \ge 1$ (attained by an $h$-fold repeated Mercedes-Benz frame). Hence $R_{n, n-2} \ge \frac{3(n-1)}{2n}$ for all $n \ge 4$.*
2. *For every $m \ge 1$, every $U \in \operatorname{St}(m + 1, m)$, and all positive weights $w_1, \dots, w_{m+1}$ with $W = \sum_{i=1}^{m+1} w_i$, there exists an $m$-subset $I \subset \{1, \dots, m+1\}$ such that $A_I = \operatorname{diag}(w_i^{-1/2} : i \in I) U_I$ is invertible and $\|A_I^{-1}\|_F^2 \le \frac{2m}{m+1} W$ (exact at the regular simplex). Combining the $m = 2$ case with Caratheodory row elimination in $\operatorname{Sym}_2(\mathbb{R})$ gives an independent constructive proof of $\mathcal{F}(n, 2) \le \frac{4}{3} n$.*
3. *For $(n, k) = (4, 2)$, $\mathcal{F}(4, 2) = 3 + \sqrt{5}$ exactly, whence $R_{4,2} \ge \frac{6}{3 + \sqrt{5}} = \frac{3(3 - \sqrt{5})}{2} \approx 1.145898$.*

**Theorem 4 (Structural Reduction, GTZ Barrier, and Finite-$L$ Rectangular Transfer).**
1. *GTZ Barrier:* For the two-level limiting family $\lambda = (L^{[k]}, 1^{[m]})$ as $L \to \infty$, $y_k(\lambda)/x_k(\lambda) \to (k+1)m / \mathcal{F}(n, m)$. Since $\|Q_J^{-1}\|_2^2 \le \|Q_J^{-1}\|_F^2 = \operatorname{tr}((Q_J Q_J^T)^{-1})$, any subquadratic bound $\mathcal{F}(2m, m) = o(m^2)$ immediately implies $t(m, 2m) := \max_{Q \in \operatorname{St}(2m, m)} \min_{|J| = m} \|Q_J^{-1}\|_2 = o(m)$, breaking the 1992 Hong-Pan / 1997 GTZ barrier $t(m, 2m) \le \sqrt{m^2 + 1}$ that remains open for $3 \le m \le n - 3$ ($n \ge 8$).
2. *Regularized Rectangular Transfer:* For $n = 2m$, $k = m$, any $1 \le t \le m - 1$, and any $L > 1$, let $G(2m, m, t) := \max_{Q \in \operatorname{St}(2m, m)} \min_{|S| = m - t} \operatorname{tr}((Q_S Q_S^T)^{-1})$. By Cauchy interlacing,
$$
x_m(L^{[m]}, 1^{[m]}) \;\le\; \frac{L}{L - 1} G(2m, m, t) + t L.
$$
Consequently, any improvement $G(2m, m, t) \le \frac{m^2}{t \phi(m)}$ with $\phi(m) \to \infty$ for some $1 \le t < \sqrt{m}$ (strictly improving Avron-Boutsidis's $\frac{m^2}{t+1}$ in the under-oversampled regime without solving $t = 0$ GTZ) immediately yields a growing lower bound $R_{2m, m} \ge \frac{3}{14}\sqrt{\min(\phi(m),\, m/4)} \to \infty$.

**Honest Scope Note.** While Theorem 1 completes the symmetric $O(\sqrt{\min(k, n - k)})$ upper bound across all positive spectra and all $(n, k)$ and Theorems 2 and 3 strictly sharpen all known lower bounds, proving a growing lower bound $R_{n,k} \to \infty$ as $\min(k, n - k) \to \infty$ remains open. Thus the sharp joint asymptotic order of $R_{n,k}$ is not yet settled (our numerical evidence up to $n = 800, m = 400$ strongly supports $\mathcal{F}(n, m) = \Theta(n \sqrt{\min(k, m)})$ and $R_{n,k} = \Theta(\sqrt{\min(k, n - k)})$).

---

## 2. Deterministic Preliminaries

### 2.1 Schur Complements, Monotonicity, and Baseline Bounds

For $K \succ 0$ and $I \subset [n]$ with $|I| = k$, write $J = [n] \setminus I$ ($|J| = m = n - k$). By block matrix inversion, the Schur complement satisfies $(K - K_{:I} K_{II}^{-1} K_{I:})_{JJ} = ((K^{-1})_{JJ})^{-1}$, and the remaining rows and columns vanish, so
$$
\mathcal{E}_I(K) = \operatorname{tr}\!\bigl(((K^{-1})_{JJ})^{-1}\bigr). \tag{2.1}
$$
Equivalently, $\mathcal{E}_I(K) = \min_{A \in \mathbb{R}^{n \times k}} \operatorname{tr}((I_n - A S_I) K (I_n - A S_I)^T)$, where $S_I : \mathbb{R}^n \to \mathbb{R}^k$ selects coordinates $I$. Consequently:
- If $K_1 \succeq K_0 \succ 0$, then $\mathcal{E}_I(K_1) \ge \mathcal{E}_I(K_0)$ for every $I$, so $x_k(\lambda)$ is nondecreasing in every eigenvalue $\lambda_i$.
- For any rank-$k$ matrix $B$, $\operatorname{tr}(K - B) \ge \sum_{i = k + 1}^n \lambda_i =: \tau_k$, hence $x_k(\lambda) \ge \tau_k$.
- By the bordered-minor identity, $\det(K_{II}) \mathcal{E}_I(K) = \sum_{a \notin I} \det(K_{I \cup \{a\}, I \cup \{a\}})$. Summing over all $|I| = k$ and applying Cauchy-Binet ($\sum_{|I|=j} \det(K_{II}) = e_j(\lambda)$) shows that $y_k(\lambda)$ is the $\det(K_{II})$-weighted expectation of $\mathcal{E}_I(K)$, giving $x_k(\lambda) \le y_k(\lambda)$.
- Every $(k + 1)$-subset $S$ contains at least one index $i > k$, so $e_{k+1}(\lambda) \le \tau_k e_k(\lambda)$ and $y_k(\lambda) \le (k + 1)\tau_k \le (k + 1) x_k(\lambda)$, proving $R_{n,k} \le k + 1$.

### 2.2 Equal-Diagonal Conjugation and Harmonic-Block Certificate

**Lemma 2.1 (Equal-Diagonal Conjugation).**
*For every $r \ge 1$ and every real symmetric $r \times r$ matrix $H$, there exists $W \in O(r)$ such that $(W H W^T)_{ii} = \operatorname{tr}(H) / r$ for all $1 \le i \le r$.*

*Proof.* Subtracting $(\operatorname{tr}(H)/r) I_r$, assume $\operatorname{tr}(H) = 0$. Induct on $r$; the case $r = 1$ is trivial. For $r \ge 2$, the continuous function $u \mapsto u^T H u$ on the connected unit sphere $S^{r-1}$ has average $\operatorname{tr}(H)/r = 0$, so there exists a unit vector $w_1 \in S^{r-1}$ with $w_1^T H w_1 = 0$. The compression of $H$ to $w_1^\perp \cong \mathbb{R}^{r-1}$ has trace $\operatorname{tr}(H) - w_1^T H w_1 = 0$; applying the induction hypothesis yields an orthonormal basis $w_2, \dots, w_r$ of $w_1^\perp$ with $w_i^T H w_i = 0$ for all $i$. $\square$

**Lemma 2.2 (Harmonic-Block Certificate, Holden 2026).**
*For $\lambda_1 \ge \cdots \ge \lambda_n > 0$, write $H_r = \sum_{i=1}^r \lambda_i^{-1}$ and $\tau_r = \sum_{i = r+1}^n \lambda_i$. Then*
$$
x_k(\lambda) \;\ge\; \max_{k \le r \le n} \left\{ \tau_r + \frac{r(r - k)}{H_r} \right\}. \tag{2.2}
$$
*In particular, $R_{n,k} \le n - k$.*

*Proof.* Fix $k \le r \le n$. By Lemma 2.1, choose $B \succ 0$ of size $r \times r$ with eigenvalues $\lambda_1^{-1}, \dots, \lambda_r^{-1}$ and constant diagonal $H_r / r$, and set $K = B^{-1} \oplus \operatorname{diag}(\lambda_{r+1}, \dots, \lambda_n)$. Take any $k$-subset $I$, and let $h = |I \cap \{r+1, \dots, n\}|$. The unselected coordinates in $\{1, \dots, r\}$ form a set $J_1$ of size $r - k + h$ whose precision block $B_{J_1, J_1}$ has trace $(r - k + h) H_r / r$. By the arithmetic-harmonic mean inequality (Cauchy-Schwarz on eigenvalues),
$$
\operatorname{tr}(B_{J_1, J_1}^{-1}) \;\ge\; \frac{(r - k + h)^2}{\operatorname{tr}(B_{J_1, J_1})} \;=\; (r - k + h)\frac{r}{H_r}.
$$
Every eigenvalue outside $\{1, \dots, r\}$ is at most $\lambda_r$, and by monotonicity $\lambda_1 \ge \cdots \ge \lambda_r$, the harmonic mean $r / H_r$ satisfies $r / H_r \ge \lambda_r$. Removing $h$ outside eigenvalues therefore leaves at least $\tau_r - h (r / H_r)$. Adding gives $\mathcal{E}_I(K) \ge \tau_r + r(r - k)/H_r$ for every $I$.

For $R_{n,k} \le n - k$: since $\lambda_1^{-1} \le \cdots \le \lambda_n^{-1}$, every $(k + 1)$-subset $S$ has $\sum_{i \in S} \lambda_i^{-1} \ge H_{k+1}$. Multiplying by $\lambda_S$ and summing over all $|S| = k + 1$ gives
$$
(n - k) e_k(\lambda) = \sum_{|S| = k+1} \lambda_S \sum_{i \in S} \lambda_i^{-1} \ge H_{k+1} e_{k+1}(\lambda). \tag{2.3}
$$
Applying (2.2) with $r = k + 1$ yields $x_k(\lambda) \ge (k + 1)/H_{k+1} \ge y_k(\lambda) / (n - k)$. $\square$

### 2.3 Limiting Profiles and Finite-to-Infinite Comparison

For $0 \le q < k$, put $j = k - q$, $d = m + q = n - j$, and $\sigma = (\sigma_1, \dots, \sigma_d)$ with $\sigma_1 \ge \cdots \ge \sigma_d > 0$ and $S = \operatorname{diag}(\sigma)$. For $Q \in \operatorname{St}(n, d)$ and $|J| = m$, define
$$
G_J(Q, S) = \begin{cases} \operatorname{tr}\!\bigl((Q_J S^{-1} Q_J^T)^{-1}\bigr), & \operatorname{rank}(Q_J) = m, \\ +\infty, & \operatorname{rank}(Q_J) < m. \end{cases}
$$

**Lemma 2.3 (Limiting Profile and Finite-to-Infinite Comparison, Holden 2026).**
1. *The increasing limit $\mathcal{X}_{n,k,q}(\sigma) := \lim_{L \to \infty} x_k(L^{[j]}, \sigma)$ exists, is finite, is nondecreasing in every $\sigma_i$, satisfies $\mathcal{X}_{n,k,q}(\sigma) \ge \sum_{i = q+1}^d \sigma_i$, and equals*
$$
\mathcal{X}_{n,k,q}(\sigma) = \max_{Q \in \operatorname{St}(n, d)} \min_{|J| = m} G_J(Q, S). \tag{2.4}
$$
2. *For any $\lambda_1 \ge \cdots \ge \lambda_n > 0$ with $j = k - q \ge 1$, $\sigma = (\lambda_{j+1}, \dots, \lambda_n)$, and $0 < a \le \lambda_j$,*
$$
x_k(\lambda) \;\ge\; \frac{a\, \mathcal{X}_{n,k,q}(\sigma)}{a + \mathcal{X}_{n,k,q}(\sigma)}. \tag{2.5}
$$

*Proof.* (1) For fixed $Q \in \operatorname{St}(n, d)$ and $P = I_n - Q Q^T$, the precision matrix of $(L^{[j]}, \sigma)$ is $L^{-1} P + Q S^{-1} Q^T$. As $L \to \infty$, its $J$-block inverse trace increases monotonically to $G_J(Q, S)$ (diverging to $+\infty$ if $\ker(Q_J^T) \ne \{0\}$, since any unit $v \in \ker(Q_J^T)$ satisfies $v^T P_{JJ} v = \|v\|^2 = 1$). Because there are finitely many subsets $J$, the minimum over $|J| = m$ converges to $\min_{|J| = m} G_J(Q, S)$, which is finite (as $\operatorname{rank}(Q) = d \ge m$) and continuous on the compact Stiefel manifold $\operatorname{St}(n, d)$ (finite branches are continuous, singular branches diverge on approach). Hence the maximum over $Q$ is attained; evaluating at a maximizer gives $\liminf_{L \to \infty} x_k(L^{[j]}, \sigma) \ge \max_Q \min_J G_J(Q, S)$, while the reverse inequality holds pointwise.

(2) Let $Q$ attain (2.4). Reducing $\lambda_1, \dots, \lambda_j$ to $a$ only lowers $x_k(\lambda)$, and the resulting precision block satisfies $(K^{-1})_{JJ} \preceq B_J + a^{-1} I_m$ where $B_J = Q_J S^{-1} Q_J^T$. If $B_J$ is singular, the minimum eigenvalue of $(K^{-1})_{JJ}$ is at most $a^{-1}$, so $\mathcal{E}_{J^c}(K) \ge a \ge \frac{a \mathcal{X}}{a + \mathcal{X}}$. If $B_J$ is nonsingular with inverse eigenvalues $z_1, \dots, z_m > 0$, then $\sum_i z_i = G_J(Q, S) \ge \mathcal{X}$, and concavity/subadditivity of $z \mapsto \frac{a z}{a + z}$ on $(0, \infty)$ (since $\frac{a z_i}{a + z_i} \ge \frac{a z_i}{a + \sum_\ell z_\ell}$) yields $\sum_i \frac{a z_i}{a + z_i} \ge \frac{a \sum_i z_i}{a + \sum_i z_i} \ge \frac{a \mathcal{X}}{a + \mathcal{X}}$. $\square$

### 2.4 Non-Commuting Regularized Trace-Inverse Inequality

The following four-line matrix identity is a core new tool in our Regime I proof.

**Lemma 2.4 (Regularized Trace-Inverse Comparison).**
*Let $D \in \mathbb{R}^{m \times m}$ be symmetric positive semidefinite, let $C \in \mathbb{R}^{m \times m}$ be symmetric positive definite with $\|C\| \le c_{\mathrm{cap}}$, and let $\alpha > 0$. Then*
$$
\operatorname{tr}\!\bigl((D C^{-1} D + \alpha I_m)^{-1}\bigr)
\;=\; \operatorname{tr}\!\bigl(C (D^2 + \alpha C)^{-1}\bigr)
\;\ge\; \operatorname{tr}\!\bigl(C (D^2 + \alpha c_{\mathrm{cap}} I_m)^{-1}\bigr). \tag{2.6}
$$

*Proof.* Put $Y = C^{-1/2} D$. Since $Y^T Y = D C^{-1} D$ and $Y Y^T = C^{-1/2} D^2 C^{-1/2}$ have identical eigenvalues,
$$
\operatorname{tr}\!\bigl((D C^{-1} D + \alpha I_m)^{-1}\bigr)
= \operatorname{tr}\!\bigl((Y Y^T + \alpha I_m)^{-1}\bigr)
= \operatorname{tr}\!\bigl(C^{1/2} (D^2 + \alpha C)^{-1} C^{1/2}\bigr)
= \operatorname{tr}\!\bigl(C (D^2 + \alpha C)^{-1}\bigr).
$$
Because $C \preceq c_{\mathrm{cap}} I_m$ and $\alpha > 0$, we have $0 \prec D^2 + \alpha C \preceq D^2 + \alpha c_{\mathrm{cap}} I_m$. By operator monotonicity of matrix inversion, $(D^2 + \alpha C)^{-1} \succeq (D^2 + \alpha c_{\mathrm{cap}} I_m)^{-1}$. Conjugating by $C^{1/2}$ and taking the trace yields (2.6). $\square$

---

## 3. Tightened Elementary Gaussian and Haar Small-Ball Estimates

Throughout Sections 3 to 5, fix the explicit universal constants
$$
\delta = e^{-35}, \qquad a = \frac{\delta}{36} = \frac{e^{-35}}{36}, \qquad \varepsilon = e^{-24}, \qquad d_0 = 256. \tag{3.1}
$$
All Gaussian matrices have independent standard real normal entries $\mathcal{N}(0, 1)$. Unsubscripted matrix norms $\|\cdot\|$ are operator (spectral) norms.

### 3.1 Rectangular Gaussian Singular Values

**Lemma 3.1 (Rectangular Gaussian Norm and Minimum Singular Value).**
*Let $A \in \mathbb{R}^{R \times h}$ be a standard Gaussian matrix with $1 \le h \le R / 2$. Then*
$$
\mathbb{P}\bigl\{\|A\| > 7.5 \sqrt{R}\bigr\} \le e^{-9 R}, \qquad
\mathbb{P}\bigl\{A^T A \not\succeq \delta R I_h\bigr\} \le 2 e^{-6 R}. \tag{3.2}
$$

*Proof.* Recall that a maximal $\eta$-separated subset of the unit sphere $S^{h-1}$ is an $\eta$-net of size at most $(1 + 2/\eta)^h$ (by comparing volumes of disjoint balls of radius $\eta/2$ inside the ball of radius $1 + \eta/2$). Also, for $Z \sim \chi_R^2$:
- Upper tail: for $t > 1$, Markov with $\lambda = \frac{1}{2}(1 - t^{-1}) \in (0, 1/2)$ on $\mathbb{E}[e^{\lambda Z}] = (1 - 2\lambda)^{-R/2}$ gives $\mathbb{P}\{Z \ge t R\} \le (t e^{1 - t})^{R/2}$.
- Lower tail: for $0 < s < 1$, Markov with $\lambda = \frac{1}{2}(s^{-1} - 1) > 0$ on $\mathbb{E}[e^{-\lambda Z}] = (1 + 2\lambda)^{-R/2}$ gives $\mathbb{P}\{Z \le s R\} \le (s e^{1 - s})^{R/2} \le (e s)^{R/2}$.

*Operator norm.* Let $\mathcal{N}_1$ be a $(1/3)$-net of $S^{h-1}$, with $|\mathcal{N}_1| \le 7^h \le 7^{R/2}$. Every $y \in S^{h-1}$ has $y_0 \in \mathcal{N}_1$ with $\|y - y_0\| \le 1/3$, so $\|A y\| \le \|A y_0\| + \frac{1}{3}\|A\|$, giving $\|A\| \le \frac{3}{2} \max_{y_0 \in \mathcal{N}_1} \|A y_0\|$. Since $\|A y_0\|^2 \sim \chi_R^2$ for each $y_0 \in \mathcal{N}_1$, taking $t = 25$ (so $\frac{3}{2}\sqrt{25 R} = 7.5\sqrt{R}$) yields
$$
\mathbb{P}\bigl\{\|A\| > 7.5\sqrt{R}\bigr\}
\;\le\; 7^{R/2} (25 e^{-24})^{R/2}
\;=\; \exp\!\left(\frac{\ln 7 + \ln 25 - 24}{2} R\right)
\;<\; e^{-9.4 R} \;<\; e^{-9 R}.
$$

*Minimum singular value.* On the event $\{\|A\| \le 7.5\sqrt{R}\}$, let $\mathcal{N}_2$ be an $\eta$-net of $S^{h-1}$ with $\eta = \sqrt{\delta}/7.5$, so $|\mathcal{N}_2| \le (1 + 15/\sqrt{\delta})^h \le (16/\sqrt{\delta})^{R/2}$. If $\sigma_{\min}(A) < \sqrt{\delta R}$, pick $y \in S^{h-1}$ with $\|A y\| < \sqrt{\delta R}$ and $y_0 \in \mathcal{N}_2$ with $\|y - y_0\| \le \eta$; then $\|A y_0\| \le \|A y\| + \|A\| \eta < 2\sqrt{\delta R}$, so $\|A y_0\|^2 < 4\delta R$. By the union bound and $\chi_R^2$ lower tail at $s = 4\delta$,
$$
\mathbb{P}\bigl\{\sigma_{\min}(A) < \sqrt{\delta R},\; \|A\| \le 7.5\sqrt{R}\bigr\}
\;\le\; \left(\frac{16}{\sqrt{\delta}}\right)^{R/2} (4 e \delta)^{R/2}
\;=\; \bigl(64 e \sqrt{\delta}\bigr)^{R/2}.
$$
Since $\frac{1}{2}(\ln 64 + 1 - 17.5) < -6.17 < -6$, adding the norm failure probability $e^{-9 R}$ gives at most $2 e^{-6 R}$. $\square$

### 3.2 Rectangular Inverse-Trace Small Ball

**Lemma 3.2 (Kernel Augmentation and Wishart Shift).**
1. *Let $W \in \mathbb{R}^{d \times (d + q)}$ and $A \in \mathbb{R}^{(d + q) \times (p + q)}$ be standard Gaussian ($d, p \ge 1$, $q \ge 0$). For every $T > 0$,*
$$
\mathbb{P}\bigl\{\operatorname{tr}((W W^T)^{-1}) \le T\bigr\}
\;\le\; 2\,\mathbb{P}\bigl\{A^T A \not\succeq \delta(d + q) I_{p + q}\bigr\}
+ 2\,\mathbb{P}\!\left\{\chi^2_{p(p + q)} \ge \frac{\delta(d + q) p}{2 T}\right\}. \tag{3.3}
$$
2. *For $d \ge d_0 = 256$ and $0 \le q \le d / 3$,*
$$
\mathbb{P}\!\left\{\operatorname{tr}\!\bigl((W W^T + I_d)^{-1}\bigr) < \frac{a d}{q + \sqrt{d}}\right\} \;\le\; 6 e^{-5.5 d}. \tag{3.4}
$$

*Proof.* (1) Append an independent standard Gaussian matrix $Z \in \mathbb{R}^{d \times p}$. Conditional on $W$ (full row rank a.s.), $\mathbb{E}[\|W^\dagger Z\|_F^2 \mid W] = p \operatorname{tr}((W W^T)^{-1})$. On the event $\{\operatorname{tr}((W W^T)^{-1}) \le T\}$, Markov's inequality yields $\mathbb{P}\{\|W^\dagger Z\|_F^2 \le 2 p T \mid W\} \ge 1/2$. Notice that $W^\dagger(-Z)$ is the minimum-Frobenius-norm solution $X$ of $W X + Z = 0$. The kernel of $[W\;\; Z] \in \mathbb{R}^{d \times (d + q + p)}$ is a uniform random $(p + q)$-dimensional subspace of $\mathbb{R}^{d + q + p}$, so it has the same distribution as the column space of $[A^T\;\; B^T]^T$, where $A \in \mathbb{R}^{(d+q) \times (p+q)}$ and $B \in \mathbb{R}^{p \times (p+q)}$ are independent standard Gaussian matrices. Solutions of $[W\;\; Z][X^T\;\; I_p]^T = 0$ have the form $X = A Y$ with $B Y = I_p$. On $\{A^T A \succeq \delta(d+q) I_{p+q}\}$, Cauchy-Schwarz on the $p$ singular values of $B^\dagger$ gives
$$
\min_{B Y = I_p} \|A Y\|_F^2 \;\ge\; \delta(d + q)\|B^\dagger\|_F^2 \;\ge\; \frac{\delta(d + q) p^2}{\|B\|_F^2}.
$$
Since $\|B\|_F^2 \sim \chi^2_{p(p+q)}$, the event $\{\|W^\dagger Z\|_F^2 \le 2pT\}$ is contained in $\{A^T A \not\succeq \delta(d+q) I\} \cup \{\|B\|_F^2 \ge \delta(d+q)p/(2T)\}$. Multiplying by $2$ accounts for the conditional Markov factor $1/2$.

(2) First handle the Wishart regularization shift: when $q \ge 1$, the density of $H = W W^T$ on $\{H \succ 0\}$ is proportional to $(\det H)^{(q-1)/2} e^{-\operatorname{tr}(H)/2}$ (verified by matching its Laplace transform $\det(I_d + 2\Theta)^{-(d+q)/2}$ via the Jacobian $|\det C|^{d+1}$ of $H \mapsto C H C^T$). Since $(q - 1)/2 \ge 0$, substituting $U = H + I_d$ gives $\det(U - I_d)^{(q-1)/2} \le (\det U)^{(q-1)/2}$ and $e^{-\operatorname{tr}(U - I_d)/2} = e^{d/2} e^{-\operatorname{tr}(U)/2}$, so
$$
\mathbb{P}\bigl\{\operatorname{tr}((W W^T + I_d)^{-1}) \le T\bigr\}
\;\le\; e^{d/2}\, \mathbb{P}\bigl\{\operatorname{tr}((W W^T)^{-1}) \le T\bigr\}. \tag{3.5}
$$
When $q = 0$, appending one independent Gaussian column only increases $W W^T$ in Loewner order, hence only decreases $\operatorname{tr}((W W^T + I_d)^{-1})$, reducing to $q = 1$.

Now set $v = \max(q, 1)$, $R = d + v$, $p = \lceil 5\sqrt{d}\rceil$, and $T = a d / (q + \sqrt{d})$. For $d \ge 256$ and $0 \le q \le d / 3$:
- $p \le 5\sqrt{d} + 1 \le 5.0625\sqrt{d}$, and $p + v \le 6(q + \sqrt{d})$ (check: for $q = 0$, $v = 1 \le \sqrt{d}/16$, so $p + v \le 5.125\sqrt{d}$; for $q \ge 1$, $p + q \le 5.0625\sqrt{d} + q \le 6(q + \sqrt{d})$);
- $2(p + v) \le 2(5\sqrt{d} + 1) + 2v \le d + v = R$ because $10\sqrt{d} + 2 + d/3 \le d \iff 10\sqrt{d} + 2 \le 2d/3$, which holds at $d = 256$ ($162 \le 170.67$) and hence for all $d \ge 256$;
- the $\chi^2$ degrees of freedom satisfy $N = p(p + v) \ge 25 d$, and the threshold ratio satisfies
$$
\frac{\delta R p}{2 T \cdot p(p + v)} = \frac{\delta (d + v)}{2 a d} \cdot \frac{q + \sqrt{d}}{p + v} \ge \frac{\delta}{12 a} = 3.
$$
By the $\chi^2_N$ upper tail at $t = 3$, $\mathbb{P}\{\chi^2_N \ge 3N\} \le (3 e^{-2})^{N/2} \le \exp(-25(2 - \ln 3)d/2) < e^{-11.2 d}$. Applying (3.3) with excess $v$ and Lemma 3.1 gives unregularized failure probability at most $2 \cdot 2 e^{-6 R} + 2 e^{-11.2 d} \le 6 e^{-6 d}$. Multiplying by the shift factor $e^{d/2}$ from (3.5) proves (3.4). $\square$

### 3.3 Tightened Weighted Haar Small-Ball Estimate

**Lemma 3.3 (Weighted Haar Small Ball).**
*Let $S, M \in \mathbb{R}^{m \times m}$ be nonzero symmetric positive semidefinite matrices with effective ranks $u = \operatorname{tr}(S)/\|S\| \ge 16$ and $v = \operatorname{tr}(M)/\|M\| \ge 16$. If $O \in O(m)$ is Haar orthogonal, then with $\varepsilon = e^{-24}$,*
$$
\mathbb{P}\!\left\{\operatorname{tr}(S O M O^T) \le \varepsilon\, \frac{\operatorname{tr}(S)\operatorname{tr}(M)}{m}\right\} \;\le\; e^{-u v}. \tag{3.6}
$$

*Proof.* By scale invariance, assume $\|S\| = \|M\| = 1$, so $\operatorname{tr}(S) = u$ and $\operatorname{tr}(M) = v$ with $16 \le u, v \le m$. Scaling down to integer traces $P_0 = \lfloor u \rfloor$ and $Q_0 = \lfloor v \rfloor$ only decreases $\operatorname{tr}(S O M O^T)$. Any PSD contraction of integer trace $r$ is a convex combination of rank-$r$ orthogonal projections (diagonalize and use the vertices of $\{z \in [0, 1]^m : \sum_i z_i = r\}$). By convexity of $t \mapsto e^{-\theta t}$ ($\theta > 0$), applied first in $S$ and then in $M$, the negative exponential moment is bounded by that of two orthogonal projections of ranks $P_0, Q_0$.

By symmetry between $S$ and $M$, assume $P_0 \ge Q_0$. Pass to nested subprojections of ranks
$$
P = \min(P_0, m - 1), \qquad Q = \min\bigl(Q_0, \lfloor P / 2 \rfloor\bigr),
$$
which can only decrease the trace and hence increase the negative exponential moment. Check the rank bounds:
- Since $u \ge 16$, $P_0 \ge \frac{15}{16} u$ and $m \ge u \ge 16$, so $m - 1 \ge \frac{15}{16} m \ge \frac{15}{16} P_0$, giving $P \ge \frac{225}{256} u$ and $P \ge 15$.
- If $Q = Q_0$, then $Q \ge \frac{15}{16} v$ and $P Q \ge \frac{3375}{4096} u v > \frac{1}{3} u v$.
- If $Q = \lfloor P / 2 \rfloor$, then since $P \ge 15$ we have $\lfloor P / 2 \rfloor \ge \frac{7}{15} P$, and since $P_0 \ge Q_0$ and $m - 1 \ge \frac{15}{16} Q_0$ we have $P \ge \frac{15}{16} Q_0 \ge \frac{225}{256} v$, so $Q \ge \frac{105}{256} v$ and $P Q \ge \frac{23625}{65536} u v > \frac{1}{3} u v$.
- In both cases, $\ell := P - Q \ge P / 2$, and $m - P + 1 \ge 2$.

Fix a $P$-dimensional subspace $E \subset \mathbb{R}^m$ and reveal orthonormal columns $v_1, \dots, v_Q$ of a Haar random frame sequentially. At step $i \in \{1, \dots, Q\}$, let $D = m - i + 1$. The subspace $E \cap \operatorname{span}(v_1, \dots, v_{i-1})^\perp$ has dimension at least $P - (i - 1) \ge P - Q = \ell$, so conditional on $v_1, \dots, v_{i-1}$, the squared projection $\|\Pi_E v_i\|^2$ stochastically dominates $Z \sim \operatorname{Beta}(\ell/2, (D - \ell)/2)$. Since $D - \ell \ge (m - Q + 1) - (P - Q) = m - P + 1 \ge 2$, the exponent $(D - \ell)/2 - 1$ is nonnegative, so $(1 - z)^{(D - \ell)/2 - 1} \le 1$ on $[0, 1]$. Extending the integral to $[0, \infty)$ gives, for every $\theta > 0$,
$$
\mathbb{E}[e^{-\theta m Z}]
\;\le\; \frac{\Gamma(D/2)}{\Gamma(\ell/2)\Gamma((D - \ell)/2)} \int_0^\infty z^{\ell/2 - 1} e^{-\theta m z}\, dz
\;=\; \frac{\Gamma(D/2)}{\Gamma((D - \ell)/2)} (\theta m)^{-\ell/2}.
$$
Because $\log \Gamma$ has derivative $\psi(x) \le \log x$ for $x > 0$ (by Jensen's inequality on $\log$ of a Gamma$(x)$ variable), integrating from $(D - \ell)/2$ to $D/2$ gives $\Gamma(D/2)/\Gamma((D - \ell)/2) \le (D/2)^{\ell/2} \le (m/2)^{\ell/2}$, so $\mathbb{E}[e^{-\theta m Z}] \le (2\theta)^{-\ell/2}$. Iterating over $i = 1, \dots, Q$:
$$
\mathbb{E}\bigl[e^{-\theta m \operatorname{tr}(S O M O^T)}\bigr]
\;\le\; (2\theta)^{-\ell Q / 2}
\;\le\; (2\theta)^{-P Q / 4}
\;\le\; (2\theta)^{-u v / 12}.
$$
Applying Markov's inequality at threshold $\varepsilon u v / m$ with $\theta = \varepsilon^{-1} = e^{24}$ yields
$$
\mathbb{P}\!\left\{\operatorname{tr}(S O M O^T) \le \frac{\varepsilon u v}{m}\right\}
\;\le\; \exp\!\left(u v - \frac{24 + \ln 2}{12} u v\right)
\;<\; e^{-1.057 u v} \;<\; e^{-u v}. \qquad \square
$$

**Lemma 3.4 (Harmonic Compression, Holden 2026).**
*Let $R \in \operatorname{St}(d, m)$, $q = d - m \ge 0$, and $S = \operatorname{diag}(\sigma_1, \dots, \sigma_d)$ with $\sigma_1 \ge \cdots \ge \sigma_d > 0$. For Haar $O \in O(d)$, set $C(O) = (R^T O S^{-1} O^T R)^{-1}$. Then deterministically*
$$
\operatorname{tr}(C(O)) \;\ge\; \sum_{i = q + 1}^d \sigma_i, \qquad \|C(O)\| \;\le\; \sigma_1,
$$
*and the distribution of $C(O)$ is invariant under conjugation by $O(m)$.*

*Proof.* By Cauchy interlacing on $O S^{-1} O^T$, the eigenvalues $\mu_1 \le \cdots \le \mu_m$ of $R^T O S^{-1} O^T R$ satisfy $\sigma_i^{-1} \le \mu_i \le \sigma_{q+i}^{-1}$, so $\sigma_i \ge \mu_i^{-1} \ge \sigma_{q+i}$. For any $Z \in O(m)$, the extension $E = R Z R^T + (I_d - R R^T) \in O(d)$ satisfies $C(E O) = Z C(O) Z^T$, and $E O$ is Haar orthogonal. $\square$

---

## 4. Proof of Theorem 1 (All-Spectrum Symmetric Square-Root Upper Bound)

Let $n \ge 4$, $2 \le k \le n - 2$, $m = n - k$, and $s = \min(k, m)$. By Section 2.1 and Lemma 2.2, $R_{n,k} \le \min(k + 1, m)$. Whenever $s < 1024$,
$$
R_{n,k} \;\le\; \min(k + 1, m) \;\le\; s + 1 \;\le\; \frac{1025}{32}\sqrt{s} \;<\; 33\sqrt{s} \;<\; C\sqrt{s}.
$$
Assume henceforth that $s = \min(k, m) \ge 1024$, so both $k \ge 1024$ and $m \ge 1024$. We partition all such $(k, m)$ into three exhaustive regimes:
- **Regime I** ($k \ge 12 m$, so $s = m \ge 1024$);
- **Regime II** ($m \le 3 k$ and $k < 12 m$, so $\sqrt{k} < \sqrt{12}\sqrt{s}$);
- **Regime III** ($m > 3 k$, so $s = k \ge 1024$).

### 4.1 Regime I: Direct Finite-Spectrum Proof for $k \ge 12 m$

This section resolves the strongly unbalanced regime $n - k \ll k$ left open in Holden (2026-09-14).

**Lemma 4.1 (Strengthened Capped-Tail Spectral Counting).**
*Let $\lambda_1 \ge \cdots \ge \lambda_n > 0$ be normalized so that $t = e_{k+1}(\lambda) / e_k(\lambda) = 1$, hence $y_k(\lambda) = k + 1$. Set $\tilde{\lambda}_i = \lambda_i$ for $1 \le i \le k$, $\tilde{\lambda}_i = \min(\lambda_i, 1)$ for $k + 1 \le i \le n$, and $\tilde{\tau} = \sum_{i = k + 1}^n \tilde{\lambda}_i$. Then $\tilde{\lambda}_1 \ge \cdots \ge \tilde{\lambda}_n > 0$, and:*
$$
1 \;\le\; \tilde{\tau} \;\le\; m, \qquad H_k := \sum_{i = 1}^k \lambda_i^{-1} \;<\; m, \qquad \sum_{i = 1}^k \frac{1}{\lambda_i + 1} \;\le\; \tilde{\tau}. \tag{4.1}
$$

*Proof.* Monotonicity $\tilde{\lambda}_1 \ge \cdots \ge \tilde{\lambda}_n$ is immediate (if $\lambda_k < 1$ then $\tilde{\lambda} = \lambda$; if $\lambda_k \ge 1$ then $\tilde{\lambda}_k \ge 1 \ge \tilde{\lambda}_{k+1}$).
- *Lower bound $\tilde{\tau} \ge 1$:* Under $(k+1)$-volume sampling $\mathbb{P}(S) = \lambda_S / e_{k+1}(\lambda)$, each inclusion probability $p_i = \lambda_i e_k(\lambda_{-i}) / e_{k+1}(\lambda) \in (0, 1]$ satisfies $p_i \le \lambda_i e_k(\lambda) / e_{k+1}(\lambda) = \lambda_i$ (as $t = 1$), so $p_i \le \min(\lambda_i, 1) = \tilde{\lambda}_i$ for $i > k$. Since $\sum_{i=1}^n p_i = k + 1$ and $\sum_{i=1}^k p_i \le k$, we get $\tilde{\tau} \ge \sum_{i = k+1}^n p_i \ge 1$.
- *Harmonic sum $H_k < m$:* By (2.3) with $e_{k+1}(\lambda) = e_k(\lambda)$, $H_k < H_{k+1} \le m$.
- *Strengthened counting inequality:* Under $k$-volume sampling $\mathbb{P}(I) = \lambda_I / e_k(\lambda)$, let $q_i = \mathbb{P}(i \in I)$. By Newton's log-concavity $e_{k-1}(\lambda) e_{k+1}(\lambda) \le e_k(\lambda)^2$ (from Rolle's theorem on $\prod_i (1 + \lambda_i z)$) and $e_{k+1} = e_k$, we have $e_{k-1}(\lambda) \le e_k(\lambda)$, so for $i > k$, $q_i = \lambda_i e_{k-1}(\lambda_{-i})/e_k(\lambda) \le \min(\lambda_i, 1) = \tilde{\lambda}_i$. For $i \le k$, write $E_r = e_r(\lambda_{-i})$; log-concavity $E_{k+1} E_{k-1} \le E_k^2$ implies $(E_{k+1} + \lambda_i E_k) E_{k-1} \le E_k (E_k + \lambda_i E_{k-1})$, hence $1 = t = \frac{E_{k+1} + \lambda_i E_k}{E_k + \lambda_i E_{k-1}} \le \frac{E_k}{E_{k-1}}$, so $1 - q_i = \frac{E_k}{E_k + \lambda_i E_{k-1}} \ge \frac{1}{1 + \lambda_i}$. Since $\sum_{i=1}^k (1 - q_i) = \sum_{i = k+1}^n q_i$, the third inequality in (4.1) follows. $\square$

**Lemma 4.2 (Real-DFT Zero-Mean Precision Block).**
*For every integer $h \ge 2$ and every nonnegative sequence $\alpha_1, \dots, \alpha_{h-1} \ge 0$ with sum $s = \sum_{r=1}^{h-1} \alpha_r$, there exists an $h \times h$ symmetric positive semidefinite matrix $C$ with $C \mathbf{1}_h = 0$, spectrum $(\alpha_1, \dots, \alpha_{h-1}, 0)$, and*
$$
C_{ii} \;\le\; \frac{2 s}{h} \qquad \text{for all } 1 \le i \le h. \tag{4.2}
$$

*Proof.* Take the real orthogonal discrete Fourier basis of $\mathbb{R}^h$: $v_0 = h^{-1/2}\mathbf{1}_h$; for $1 \le \ell < h/2$, $v_{2\ell-1}(i) = \sqrt{2/h}\cos(2\pi \ell i / h)$ and $v_{2\ell}(i) = \sqrt{2/h}\sin(2\pi \ell i / h)$; and if $h$ is even, $v_{h-1}(i) = (-1)^i / \sqrt{h}$. Every basis vector $v_1, \dots, v_{h-1} \in \mathbf{1}_h^\perp$ has entrywise squared entries bounded by $2/h$. Setting $C = \sum_{r=1}^{h-1} \alpha_r v_r v_r^T$ yields $C \mathbf{1}_h = 0$, the prescribed spectrum, and $C_{ii} = \sum_{r=1}^{h-1} \alpha_r v_r(i)^2 \le (2/h) \sum_{r=1}^{h-1} \alpha_r = 2s/h$. $\square$

**Proposition 4.3 (Regime I: $k \ge 12 m$, $m \ge 1024$).**
*For every $k \ge 12 m$, $m \ge 1024$, and every $\lambda \in (0, \infty)^n$,*
$$
x_k(\lambda) \;\ge\; \frac{\varepsilon \delta a}{9}\, \frac{y_k(\lambda)}{\sqrt{m}}. \tag{4.3}
$$

*Proof.* Rescale $\lambda$ so $t = e_{k+1}(\lambda)/e_k(\lambda) = 1$, $y_k(\lambda) = k + 1$, and define $\tilde{\lambda}, \tilde{\tau}, H_k$ as in Lemma 4.1. Set $A_1 = 120 / a = 4320 e^{35}$ and
$$
a_* = \max_{1 \le r \le m} \frac{r}{H_k + \sum_{i = k+1}^{k+r} \tilde{\lambda}_i^{-1}}.
$$
By monotonicity and Lemma 2.2 applied to $\tilde{\lambda}$, $x_k(\lambda) \ge x_k(\tilde{\lambda}) \ge (k + 1) a_*$. Let $r_1 = \#\{i > k : \tilde{\lambda}_i > a_*\}$. If $r_1 = 0$ then $\tilde{\tau} \le m a_*$; if $r_1 \ge 1$ then by definition of $a_*$,
$$
\sum_{i = k+1}^{k+r_1} \left(\frac{1}{a_*} - \frac{1}{\tilde{\lambda}_i}\right) \;\le\; H_k. \tag{4.4}
$$
Multiplying each positive summand by $a_* \tilde{\lambda}_i \le a_*$ (as $\tilde{\lambda}_i \le 1$) gives $\sum_{i = k+1}^{k+r_1} (\tilde{\lambda}_i - a_*) \le a_* H_k$, hence $\tilde{\tau} \le m a_* + a_* H_k < 2 m a_*$ (using $H_k < m$), so $a_* > \tilde{\tau} / (2 m)$.

If $a_* \ge 1 / (A_1 \sqrt{m})$, then $x_k(\lambda) \ge (k + 1)/(A_1 \sqrt{m}) > (\varepsilon \delta a / 9)(k + 1)/\sqrt{m}$, proving (4.3). Assume therefore that
$$
a_* < \frac{1}{A_1 \sqrt{m}}, \qquad 1 \le \tilde{\tau} < \frac{2\sqrt{m}}{A_1}. \tag{4.5}
$$
Split the head at threshold $b_* = \sqrt{m}$: put $q_* = \#\{1 \le i \le k : \lambda_i < \sqrt{m}\}$, $j = k - q_*$, and $d = m + q_*$. By (4.1) and (4.5),
$$
q_* \;\le\; \tilde{\tau}(\sqrt{m} + 1) \;<\; \frac{2\sqrt{m}}{A_1}(2\sqrt{m}) \;=\; \frac{4 m}{A_1} \;<\; \frac{m}{3},
$$
so $m \le d < \frac{4}{3} m$. Also, for the $j$ head eigenvalues $\lambda_1 \ge \cdots \ge \lambda_j \ge \sqrt{m} \ge 1$,
$$
H_{\mathrm{head}} := \sum_{i = 1}^j \frac{1}{\lambda_i} \;\le\; 2 \sum_{i = 1}^j \frac{1}{\lambda_i + 1} \;\le\; 2 \tilde{\tau}, \qquad \mu_j := \frac{1}{\lambda_j} \;\le\; \frac{1}{\sqrt{m}}.
$$

*Tail cap at $c_{\mathrm{cap}} = 1/(A_1 \sqrt{m})$.* If $r_1 \ge 1$, multiply (4.4) by $a_* \tilde{\lambda}_{k+1}$ and split $H_k = H_{\mathrm{head}} + \sum_{r = j+1}^k \lambda_r^{-1}$. Since $\tilde{\lambda}_i \le \tilde{\lambda}_{k+1} \le 1$ for $i > k$ and $\tilde{\lambda}_{k+1} \le \lambda_{k+1} \le \lambda_r$ for $j + 1 \le r \le k$,
$$
\sum_{i = k+1}^{k+r_1} (\tilde{\lambda}_i - a_*)
\;\le\; a_* \tilde{\lambda}_{k+1} H_{\mathrm{head}} + a_* \sum_{r = j+1}^k \frac{\tilde{\lambda}_{k+1}}{\lambda_r}
\;\le\; a_* (2 \tilde{\tau} + q_*).
$$
Since $q_* \le \tilde{\tau}(\sqrt{m} + 1) \le 2\tilde{\tau}\sqrt{m}$ and $a_* < c_{\mathrm{cap}} = 1/(A_1\sqrt{m})$, this gives
$$
\tilde{\tau}' := \sum_{i = k+1}^n \min(\tilde{\lambda}_i, c_{\mathrm{cap}}) \;\ge\; \tilde{\tau} - \frac{2\tilde{\tau} + 2\tilde{\tau}\sqrt{m}}{A_1\sqrt{m}} \;\ge\; \left(1 - \frac{4}{A_1}\right)\tilde{\tau} \;\ge\; \frac{\tilde{\tau}}{2}.
$$
Define the reduced spectrum $\lambda'$ by keeping $\lambda'_i = \lambda_i$ for $1 \le i \le j$ and setting $\sigma'_r = \lambda'_{j+r} = \min(\tilde{\lambda}_{j+r}, c_{\mathrm{cap}})$ for $1 \le r \le d$. By monotonicity, $x_k(\lambda) \ge x_k(\lambda')$. Write $S' = \operatorname{diag}(\sigma')$ and $\mu_i = \lambda_i^{-1}$ for $1 \le i \le j$ (nondecreasing: $\mu_1 \le \cdots \le \mu_j$).

*Precision-group orientation $V \in O(n)$.* Set $h = \lfloor n / (2d) \rfloor$ and $r_0 = n - 2 d h < 2 d$. Since $n = k + m \ge 13 m$ and $2 d < \frac{8}{3} m$, we have $n/(2d) > 39/8 > 4$, so $h \ge 4$, $2 d h > \frac{31}{39} n > \frac{2}{3} n$ (hence $h > \frac{n}{3d}$), and $j - r_0 - d = 2d(h - 1) \ge \frac{3}{4}(2dh) > \frac{1}{2} n$. Partition $[n]$ into $G_0$ (size $r_0$) and $2d$ disjoint groups $G_1, \dots, G_{2d}$ of size $h$. Let $T \in \operatorname{St}(n, 2d)$ have $g$-th column $e_g = h^{-1/2} \mathbf{1}_{G_g}$. For $[Q_0,\, Q_0^\perp] \in O(2d)$ and $O_2 \in O(d)$ to be fixed below before any subset is chosen, define $K_V^{-1}$ on the orthogonal decomposition $\mathbb{R}^n = \mathbb{R}^{G_0} \oplus \operatorname{col}(T Q_0) \oplus \operatorname{col}(T Q_0^\perp) \oplus \bigoplus_{g=1}^{2d} \mathbf{1}_{G_g}^\perp$ by placing:
1. $T Q_0 O_2 (S')^{-1} O_2^T Q_0^T T^T$ on $\operatorname{col}(T Q_0)$ (spectrum $(\sigma')^{-1}$);
2. $\operatorname{diag}(\mu_1, \dots, \mu_{r_0})$ on $\mathbb{R}^{G_0}$;
3. $T Q_0^\perp \operatorname{diag}(\mu_{r_0+1}, \dots, \mu_{r_0+d}) (Q_0^\perp)^T T^T$ on $\operatorname{col}(T Q_0^\perp)$;
4. $\bigoplus_{g=1}^{2d} C_g$ on $\bigoplus_{g=1}^{2d} \mathbf{1}_{G_g}^\perp$, where the $2d(h-1)$ remaining head precisions $\mu_{r_0+d+1} \le \cdots \le \mu_j$ are distributed round-robin in decreasing order across the $2d$ groups (each receiving $h - 1$ values with sum $s_g$), and each $C_g$ is given by Lemma 4.2.

Because the four subspaces are pairwise orthogonal and span $\mathbb{R}^n$, $K_V$ has exact spectrum $\lambda'$. Now check the deterministic bounds:
- $\mu_{r_0+d} \le \frac{H_{\mathrm{head}}}{j - r_0 - d + 1} < \frac{2\tilde{\tau}}{n/2} = \frac{4\tilde{\tau}}{n} < \frac{8\sqrt{m}}{13 A_1 m} < \frac{1}{\sqrt{m}}$;
- by round-robin telescoping (for nonincreasing $\rho$, $\sum_{\ell \ge 0}(\rho_{1+\ell M} - \rho_{M+\ell M}) \le \rho_1$), $\max_g s_g - \min_g s_g \le \mu_j$, hence
$$
\max_{1 \le g \le 2d} s_g \;\le\; \frac{H_{\mathrm{head}}}{2d} + \mu_j \;\le\; \frac{2\tilde{\tau}}{2m} + \frac{1}{\sqrt{m}} \;<\; \frac{2}{A_1\sqrt{m}} + \frac{1}{\sqrt{m}} \;<\; \frac{2}{\sqrt{m}},
$$
and by Lemma 4.2, $(C_g)_{ii} \le 2 s_g / h < 4 / (h \sqrt{m})$ for every $g$ and every $i \in G_g$.

*Existence of a single common $(Q_0, O_2)$.* Draw a standard Gaussian matrix $G \in \mathbb{R}^{2d \times d}$ and set $Q_0 = G(G^T G)^{-1/2}$. By Lemma 3.1 ($R = 2d, h_{\mathrm{col}} = d = R/2$), $\mathbb{P}\{G^T G \not\succeq \delta(2d) I_d\} \le 2 e^{-12 d}$. For each $m$-subset $B \subset [2d]$, $W_B = G_B$ is $m \times (m + q_*)$ Gaussian with $m \ge 1024 \ge d_0$ and $0 \le q_* < m / 3$; by Lemma 3.2, $\mathbb{P}\{\operatorname{tr}((W_B W_B^T + I_m)^{-1}) < a m / (q_* + \sqrt{m})\} \le 6 e^{-5.5 m}$. Since $\binom{2d}{m} \le 2^{2d} < e^{(8/3 \ln 2) m} < e^{1.85 m}$, the union bound gives failure probability at most $2 e^{-12 m} + 6 e^{-3.65 m} < 1$. Fix a single realization $Q_0$ for which $G^T G \succeq \delta(2d) I_d$ and every $W_B$ satisfies the inverse-trace bound and has full row rank $m$.

For each $B \subset [2d]$ of size $m$, write the thin SVD $Q_{0, B} = L_B D_B R_B^T$ ($L_B \in O(m)$, $R_B \in \operatorname{St}(d, m)$) and put $\eta = (2 \delta d)^{-1}$, $M_B = (D_B^2 + \eta I_m)^{-1}$. Since $D_B^2 = L_B^T W_B (G^T G)^{-1} W_B^T L_B \preceq (2\delta d)^{-1} L_B^T W_B W_B^T L_B$, we have $D_B^2 + \eta I_m \preceq (2\delta d)^{-1} (L_B^T W_B W_B^T L_B + I_m)$, hence
$$
\operatorname{tr}(M_B) \;\ge\; 2\delta d\, \frac{a m}{q_* + \sqrt{m}}, \qquad \|M_B\| \;\le\; \frac{1}{\eta} = 2\delta d.
$$
Using $q_* + \sqrt{m} \le \tilde{\tau}(\sqrt{m} + 1) + \sqrt{m} \le 3\tilde{\tau}\sqrt{m}$ and $\tilde{\tau} < 2\sqrt{m}/A_1$,
$$
v_B := \frac{\operatorname{tr}(M_B)}{\|M_B\|} \;\ge\; \frac{a m}{q_* + \sqrt{m}} \;\ge\; \frac{a \sqrt{m}}{3\tilde{\tau}} \;>\; \frac{a A_1}{6} \;=\; 20 \;\ge\; 16.
$$
Now draw Haar $O_2 \in O(d)$ and set $C_B(O_2) = (R_B^T O_2 (S')^{-1} O_2^T R_B)^{-1}$. By Lemma 3.4, $\operatorname{tr}(C_B(O_2)) \ge \tilde{\tau}' \ge \tilde{\tau}/2$ and $\|C_B(O_2)\| \le c_{\mathrm{cap}} = (A_1\sqrt{m})^{-1}$, so deterministically
$$
u_B := \frac{\operatorname{tr}(C_B(O_2))}{\|C_B(O_2)\|} \;\ge\; \frac{A_1}{2}\tilde{\tau}\sqrt{m} \;\ge\; 16, \qquad u_B v_B \;\ge\; \frac{A_1 a}{6} m \;=\; 20 m.
$$
By conjugation invariance of $C_B(O_2)$ (Lemma 3.4) and Lemma 3.3 (averaging an independent Haar conjugation $O \in O(m)$ conditional on $C_B(O_2)$), for each $B$,
$$
\mathbb{P}\!\left\{\operatorname{tr}(C_B(O_2) M_B) \le \varepsilon\, \frac{\operatorname{tr}(C_B(O_2)) \operatorname{tr}(M_B)}{m}\right\} \;\le\; e^{-20 m}.
$$
A union bound over $\binom{2d}{m} < e^{1.85 m}$ subsets yields a single common $O_2 \in O(d)$ such that, for every $B$,
$$
\operatorname{tr}(C_B(O_2) M_B) \;\ge\; \varepsilon\, \frac{\tilde{\tau}/2}{m}\, 2\delta d\, \frac{a m}{q_* + \sqrt{m}} \;=\; \varepsilon \delta a d\, \frac{\tilde{\tau}}{q_* + \sqrt{m}}. \tag{4.6}
$$

*Verification for every subset $J \subset [n]$ of size $m$.* Recall that for any $P \succ 0$ and unit vector $v$, Cauchy-Schwarz gives $1 = (v^T v)^2 \le (v^T P v)(v^T P^{-1} v)$, hence $\operatorname{tr}(P^{-1}) \ge (v^T P v)^{-1}$.
- **Case A ($J \cap G_0 \ne \emptyset$):** Pick $i \in J \cap G_0$. Since $G_0$ is decoupled, $(K_V^{-1})_{ii} \le \mu_{r_0} < 4\tilde{\tau}/n$, so
$$
\operatorname{tr}\!\bigl(((K_V^{-1})_{JJ})^{-1}\bigr) \;\ge\; \frac{1}{(K_V^{-1})_{ii}} \;>\; \frac{n}{4\tilde{\tau}} \;>\; \frac{A_1 n}{8\sqrt{m}} \;>\; \frac{k + 1}{\sqrt{m}}.
$$
- **Case B ($J \cap G_0 = \emptyset$, and $J$ contains two distinct indices $i_1, i_2$ in the same group $G_g$):** Put $v = 2^{-1/2}(e_{i_1} - e_{i_2}) \in \mathbb{R}^J$. Then $T^T v = 0$, so $v^T (K_V^{-1})_{JJ} v = v^T C_g v$. By positive semidefiniteness of $C_g$, $|(C_g)_{i_1, i_2}| \le \frac{1}{2}((C_g)_{i_1, i_1} + (C_g)_{i_2, i_2})$, so $v^T C_g v \le (C_g)_{i_1, i_1} + (C_g)_{i_2, i_2} < 8 / (h\sqrt{m})$. Hence
$$
\operatorname{tr}\!\bigl(((K_V^{-1})_{JJ})^{-1}\bigr) \;\ge\; \frac{h\sqrt{m}}{8} \;>\; \frac{n\sqrt{m}}{24 d} \;>\; \frac{n\sqrt{m}}{32 m} \;\ge\; \frac{k + 1}{32\sqrt{m}}.
$$
- **Case C ($J \cap G_0 = \emptyset$, and $J$ picks at most one index from each group $G_g$):** Let $B \subset [2d]$ ($|B| = m$) be the touched groups. Then $T_J = h^{-1/2} E_B$ (up to row permutation), $(T Q_0^\perp)_J \operatorname{diag}(\mu_{r_0+1}, \dots, \mu_{r_0+d}) (T Q_0^\perp)_J^T \preceq h^{-1} \mu_{r_0+d} I_m$, and $(\bigoplus_g C_g)_{JJ}$ is diagonal with every entry $< 4/(h\sqrt{m})$. Setting $\alpha = 5/\sqrt{m} > \mu_{r_0+d} + 4/\sqrt{m}$, we obtain
$$
(K_V^{-1})_{JJ} \;\preceq\; \frac{1}{h}\bigl(Q_{0, B} O_2 (S')^{-1} O_2^T Q_{0, B}^T + \alpha I_m\bigr)
\;=\; \frac{1}{h} L_B \bigl(D_B C_B(O_2)^{-1} D_B + \alpha I_m\bigr) L_B^T.
$$
Check that $\alpha c_{\mathrm{cap}} = 5/(A_1 m) < 3/(8m) < (2d)^{-1} < (2\delta d)^{-1} = \eta$. Applying Lemma 2.4, $D_B^2 + \alpha c_{\mathrm{cap}} I_m \preceq D_B^2 + \eta I_m$, (4.6), $h > n/(3d)$, and $\frac{\tilde{\tau}}{q_* + \sqrt{m}} \ge \frac{1}{3\sqrt{m}}$,
$$
\operatorname{tr}\!\bigl(((K_V^{-1})_{JJ})^{-1}\bigr)
\;\ge\; h\,\operatorname{tr}\!\bigl(C_B(O_2) (D_B^2 + \alpha c_{\mathrm{cap}} I_m)^{-1}\bigr)
\;\ge\; h\,\operatorname{tr}\!\bigl(C_B(O_2) M_B\bigr)
\;\ge\; \frac{\varepsilon \delta a}{9}\, \frac{n}{\sqrt{m}}
\;\ge\; \frac{\varepsilon \delta a}{9}\, \frac{k + 1}{\sqrt{m}}.
$$
Because $\frac{\varepsilon \delta a}{9} < \frac{1}{32} < 1$, all three cases satisfy (4.3). $\square$

---

### 4.2 Regimes II and III: Tightened Self-Contained Limiting Profiles and Reduction

To keep Theorem 1 completely self-contained with the improved constant $C = 24{,}192\, e^{94}$, we now establish the oversampled limiting-profile lower bound with constants (3.1) and complete Regimes II and III.

**Lemma 4.4 (Oversampled Tail Clipping, Holden 2026).**
*For $0 \le q < k$, $d = m + q$, and $\sigma_1 \ge \cdots \ge \sigma_d > 0$ with $\tau = \sum_{i = q+1}^d \sigma_i$, set $a_\circ = \max_{1 \le t \le m} t / (\sum_{i=1}^{q+t} \sigma_i^{-1})$. Then $\mathcal{X}_{n,k,q}(\sigma) \ge (k + 1) a_\circ$, and for every $b \ge a_\circ$, $\sum_{i = q+1}^d \min(\sigma_i, b) \ge \tau - q a_\circ$.*

*Proof.* Apply Lemma 2.2 to $(L^{[k-q]}, \sigma)$ with $r = k + t$ and let $L \to \infty$ to obtain $\mathcal{X}_{n,k,q}(\sigma) \ge \frac{(k+t)t}{\sum_{i=1}^{q+t} \sigma_i^{-1}} \ge (k + 1) a_\circ$. Let $t_0 = \#\{i > q : \sigma_i > a_\circ\}$; if $t_0 \ge 1$, then $\sum_{i = q+1}^{q+t_0} (a_\circ^{-1} - \sigma_i^{-1}) \le \sum_{i=1}^q \sigma_i^{-1} \le q / \sigma_{q+1}$. Multiplying each nonnegative summand by $a_\circ \sigma_i \le a_\circ \sigma_{q+1}$ yields $\sum_{i = q+1}^{q+t_0} (\sigma_i - a_\circ) \le q a_\circ$, and raising the cap to $b \ge a_\circ$ only decreases discarded mass. $\square$

**Lemma 4.5 (Hard Frames in Comparable Dimensions).**
*Set $c_2 = \delta a / 4$ and $A_2 = 128 / c_2$. Suppose $m \le 3 k$, $0 \le q < k / 4$, $s = \min(k, m) \ge 1024$, and $m \ge (A_2 - 1)(q + \sqrt{s})$. Then there exists $Q \in \operatorname{St}(n, m + q)$ such that for every full-row-rank $m$-row subset $Q_J$ (thin SVD $Q_J = L_J D_J R_J^T$), the regularized matrix $M_J = (n^{-1} I_m + (1 - n^{-1}) D_J^2)^{-1}$ satisfies*
$$
\operatorname{tr}(M_J) \;\ge\; c_2\, \frac{n m}{q + \sqrt{s}}, \qquad \|M_J\| \;\le\; n, \tag{4.7}
$$
*and up to identical row types and permutations there are at most $2^{4m}$ distinct subsets $M_J$.*

*Proof.* Put $d = m + q$ and $j = k - q$. Feasibility implies $q < m / (A_2 - 1) < m / 3$ and $m \ge (A_2 - 1)\sqrt{s} \ge d_0$.

- *Case 1 ($2 d \le n$):* Here $2(m + q) \le k + m \implies m \le k$, so $s = m$. Draw $G \in \mathbb{R}^{2d \times d}$ standard Gaussian. By Lemmas 3.1 and 3.2 and a union bound over $\binom{2d}{m} \le 2^{2d} < e^{1.85 m}$ subsets, the event $\{G^T G \succeq \delta(2d) I_d\} \cap \bigcap_{|B| = m} \{\operatorname{tr}((G_B G_B^T + I_m)^{-1}) \ge a m / (q + \sqrt{m})\}$ has failure probability at most $2 e^{-12 d} + 6 e^{(1.85 - 5.5) m} < 1$. Choose a successful $G$, normalize $Q_* = G(G^T G)^{-1/2}$, repeat each row $h = \lfloor n / (2d) \rfloor \ge 1$ times scaled by $h^{-1/2}$, and pad $n - 2 d h$ zero rows. Note $2 d h \ge n / 2$ (as $\lfloor x \rfloor \ge x / 2$ for $x \ge 1$) and $\delta(2 d h) \le n$. Every full-row-rank $m$-row subset $Q_J$ uses $m$ distinct nonzero row types $B$ (at most $2^{2d} \le 2^{4m}$ constraints) and obeys $Q_J Q_J^T \preceq (\delta 2 d h)^{-1} G_B G_B^T$, so $n^{-1} I_m + (1 - n^{-1}) D_J^2 \preceq (\delta 2 d h)^{-1} (L_J^T G_B G_B^T L_J + I_m)$, giving $\operatorname{tr}(M_J) \ge \delta (2 d h) \frac{a m}{q + \sqrt{m}} \ge \frac{\delta a}{2} \frac{n m}{q + \sqrt{s}}$.

- *Case 2 ($2 d > n$):* Here $j = n - d < n / 2$, $j > 3 k / 4 \ge 768 \ge d_0$, $q < k / 4 < j / 3$, and $n = k + m \le 4 k < \frac{16}{3} j$. Draw $G \in \mathbb{R}^{n \times j}$ standard Gaussian, set $U = G(G^T G)^{-1/2}$, and let $Q \in \operatorname{St}(n, d)$ be an orthogonal complement. Applying Lemma 3.1 to $G$ ($h = j < n/2$) and Lemma 3.2 to $W^T = G_I^T$ ($j \times (j + q)$) for every $k$-subset $I \subset [n]$ gives failure probability at most $2 e^{-6 n} + 6 \cdot 2^n e^{-5.5 j} \le 2 e^{-6 n} + 6 e^{(16/3 \ln 2 - 5.5) j} < 1$. Choose a successful $G$. Since $G^T G \succeq \delta n I_j$, we have $U_I U_I^T = G_I (G^T G)^{-1} G_I^T \preceq (\delta n)^{-1} G_I G_I^T$; by Weyl monotonicity, the $j$ eigenvalues of $U_I^T U_I$ (the $j$ largest of $U_I U_I^T$) are bounded above by the $j$ eigenvalues of $(\delta n)^{-1} G_I^T G_I$. For $f(t) = (n^{-1} + (1 - n^{-1}) t)^{-1}$, this gives $\operatorname{tr} f(U_I^T U_I) \ge \delta n \operatorname{tr}((G_I^T G_I + I_j)^{-1}) \ge \delta a \frac{n j}{q + \sqrt{j}} =: T$. Since $Q_J Q_J^T = I_m - U_J U_J^T$ and $U_I^T U_I = I_j - U_J^T U_J$ share all non-unit eigenvalues and $f(1) = 1$,
$$
\operatorname{tr}(M_J) = \operatorname{tr} f(Q_J Q_J^T) = (m - j) + \operatorname{tr} f(U_I^T U_I) \ge (m - j) + T.
$$
If $m \ge j$, then $m \le 3 k < 4 j$ and $s = \min(k, m) \ge j$, so $\operatorname{tr}(M_J) \ge T \ge \frac{\delta a}{4} \frac{n m}{q + \sqrt{s}}$. If $m < j$, then $s = m$, $j - m = k - q - m < q < m / 3$ (from $2 d > n$ and feasibility), so $2(j - m) < m$, and $T \ge \delta a \frac{n m}{q + \sqrt{m}}$ (as $x \mapsto x / (q + \sqrt{x})$ is increasing); if $T \ge 2(j - m)$ then $T - (j - m) \ge T / 2$, while if $T < 2(j - m)$ then $\operatorname{tr}(M_J) \ge m > 2(j - m) > T$ (since $Q_J Q_J^T \preceq I_m \implies M_J \succeq I_m$). Finally $n < 2 d < \frac{8}{3} m < 4 m$, so $2^n \le 2^{4 m}$. $\square$

**Proposition 4.6 (Oversampled Limiting-Profile Bound).**
*For all $s = \min(k, m) \ge 1024$, $0 \le q < k / 4$, and $\sigma_1 \ge \cdots \ge \sigma_{m+q} > 0$ with $\tau = \sum_{i = q+1}^{m+q} \sigma_i$,*
$$
\mathcal{X}_{n,k,q}(\sigma) \;\ge\; c_*\, \frac{k + 1}{q + \sqrt{s}}\, \tau, \qquad c_* = \frac{\varepsilon \delta a}{32}. \tag{4.8}
$$

*Proof.*
- *Comparable dimensions ($m \le 3 k$):* Put $b = \tau / (A_2 (q + \sqrt{s}))$. If $a_\circ \ge b$, Lemma 4.4 gives $\mathcal{X}_{n,k,q}(\sigma) \ge \frac{k+1}{A_2(q + \sqrt{s})} \tau$, which exceeds (4.8) since $1/A_2 = c_2/128 > \varepsilon c_2 / 2$. Otherwise cap every $\sigma_i$ at $b$; by Lemma 4.4, the reduced residual mass satisfies $\tau' \ge \tau - q a_\circ > (1 - 1/A_2)\tau$, and $\tau' \le m b$ forces feasibility $m \ge (A_2 - 1)(q + \sqrt{s})$. Take $Q$ from Lemma 4.5 and draw Haar $O \in O(d)$. For each full-row-rank $Q_J$ ($D_J^2 \preceq I_m \implies M_J \preceq D_J^{-2}$), Lemma 3.4 gives $u = \operatorname{tr}(C(O))/\|C(O)\| \ge \tau'/b \ge (A_2 - 1)(q + \sqrt{s}) \ge 16$, $v = \operatorname{tr}(M_J)/\|M_J\| \ge c_2 m / (q + \sqrt{s}) \ge c_2(A_2 - 1) > 127 \ge 16$, and $u v \ge c_2(A_2 - 1) m > 127 m$. By Lemma 3.3, conjugation invariance, and a union bound over at most $2^{4m}$ constraints ($2^{4m} e^{-127 m} < 1$), there is one common $O \in O(d)$ such that every full-row-rank $J$ satisfies
$$
G_J(Q O, S') = \operatorname{tr}\!\bigl(D_J^{-2} C_J(O)\bigr) \;\ge\; \operatorname{tr}\!\bigl(M_J C_J(O)\bigr) \;\ge\; \varepsilon\, \frac{\tau' \operatorname{tr}(M_J)}{m} \;\ge\; \frac{\varepsilon c_2}{2}\, \frac{n \tau}{q + \sqrt{s}} \;\ge\; \frac{\varepsilon \delta a}{8}\, \frac{k + 1}{q + \sqrt{s}}\, \tau.
$$
Singular subsets have infinite cost. Thus $c_{\mathrm{cmp}} = \varepsilon \delta a / 8$ suffices when $m \le 3 k$.

- *Long tails ($m > 3 k$, so $s = k \ge 1024$ and $n > 4 k$):* Follow Holden's exact-spectrum contrast-grouping construction with our tightened constants. Put $N = 2 k$, $j = k - q$, reserve $\sigma_1, \dots, \sigma_{k+q}$ for a core with $\tau_0 = \sum_{i = q+1}^{k+q} \sigma_i$, and distribute the remaining $n - 2 k \ge 2 k$ tail entries in decreasing order round-robin across $N$ groups (each receiving at least one entry, with sum $c_g$). For each group $g$, apply Lemma 2.1 to the trace-zero spectrum $(\alpha_{g,1}, \dots, \alpha_{g,t_g-1}, -c_g)$ to obtain a zero-diagonal matrix $H_g$ with unit eigenvector $u_g$ at $-c_g$, and set $B_g = H_g + c_g u_g u_g^T \succeq 0$; then $B_g u_g = 0$, $(B_g)_{ii} = c_g u_{g, i}^2$, and every $u_{g, i} \ne 0$ (if $u_{g, i} = 0$ then $(B_g)_{ii} = 0 \implies B_g e_i = 0$, contradicting $\dim \ker B_g = 1$). Embed $u_g$ as the $g$-th column of $T \in \operatorname{St}(n, N)$, and for $[U_0,\, V_0] \in O(N)$ ($U_0 \in \operatorname{St}(N, j)$), set $K_L = L (T U_0)(T U_0)^T + T V_0 \operatorname{diag}(\sigma_1, \dots, \sigma_{k+q}) V_0^T T^T + \bigoplus_{g=1}^N B_g$, which has exact spectrum $(L^{[j]}, \sigma)$.
  - *Subcase 1 ($\tau_0 \ge \tau / 4$):* Choose $[U_0, V_0]$ attaining the comparable-dimension bound for $(N = 2k, k, q)$ and drop $\bigoplus_g B_g \succeq 0$. Because every row of $T$ in group $g$ is a nonzero multiple of $e_g^T$ and $T^T T = I_N$, observing any $k$ coordinates reveals at most $k$ core coordinates; letting $L \to \infty$ gives $\mathcal{X}_{n,k,q}(\sigma) \ge \frac{c_{\mathrm{cmp}}}{4} \frac{k+1}{q+\sqrt{k}} \tau = c_* \frac{k+1}{q+\sqrt{k}} \tau$.
  - *Subcase 2 ($\tau_0 < \tau / 4$):* Round-robin spread gives $\max_g c_g - \min_g c_g \le \sigma_{k+q+1} \le \tau_0 / k$, hence $c_{\min} \ge \frac{\tau - \tau_0}{2k} - \frac{\tau_0}{k} > \frac{\tau}{8k}$. Drop the core-tail term, leaving $\widetilde{K}_L = L (T U_0)(T U_0)^T + \bigoplus_g B_g$. Draw $G \in \mathbb{R}^{N \times j}$ standard Gaussian, put $H = G^T G$ and $U_0 = G H^{-1/2}$. For any $k$-subset $I$, let $d'$ be the number of touched groups, $u = k - d'$, $\mathcal{H}$ the $h \le u$ groups touched at least twice, and $\mathcal{S}$ the singleton groups. Granting all coordinates in every heavy group $\mathcal{H}$ reveals the exact linear observations $U_{0, \mathcal{H}} \theta$, while each singleton coordinate $i \in G_g$ ($g \in \mathcal{S}$), divided by $u_{g, i} \ne 0$, reveals $U_{0, g} \theta + \xi_g$ with independent noise variance $c_g$. Letting $Z_{\mathcal{H}}$ be an orthonormal basis of $\ker(G_{\mathcal{H}})$ ($r = j - h$ columns) and projecting the posterior onto $\operatorname{col}(T U_0)$ bounds the trace error from below by $\operatorname{tr}(H_Z (L^{-1} H_Z + W^T D^{-1} W)^{-1})$, where $H_Z = Z_{\mathcal{H}}^T H Z_{\mathcal{H}}$, $W = G_{\mathcal{S}} Z_{\mathcal{H}}$, and $D = \operatorname{diag}(c_g : g \in \mathcal{S})$. If $d' < j$, the leading posterior diverges as $L \to \infty$. Otherwise $r \ge k - 2q > k/2 \ge 512 \ge d_0$, $|\mathcal{S}| = r + (q - u)$ with $0 \le q - u < r/3$ (since $r - 3(q - u) = k - 4q + 3u - h > 0$), and conditional on $G_{\mathcal{H}}$ the matrix $W$ is standard Gaussian. A union bound over at most $3^{2k} \le 3^{4r}$ group assignments using Lemma 3.2 and Lemma 3.1 ($6 \cdot 3^{4r} e^{-5.5 r} + 2 e^{-12 k} < 1$) yields one common $G$ such that $H \succeq \delta(2k) I_j$ and $\operatorname{tr}((W^T W)^{-1}) \ge \operatorname{tr}((W^T W + I_r)^{-1}) \ge \frac{a r}{q - u + \sqrt{r}} \ge \frac{a k}{2(q + \sqrt{k})}$ simultaneously for all admissible patterns. Letting $L \to \infty$ gives trace error at least $\delta(2k) c_{\min} \frac{a k}{2(q+\sqrt{k})} \ge \frac{\delta a}{8} \frac{k \tau}{q + \sqrt{k}} \ge \frac{\delta a}{16} \frac{k + 1}{q + \sqrt{k}} \tau > c_* \frac{k + 1}{q + \sqrt{k}} \tau$. $\square$

### 4.3 Completion of Theorem 1

For Regimes II and III ($m \le 3 k$ with $k < 12 m$, or $m > 3 k$, with $s \ge 1024$), normalize so $t = e_{k+1}(\lambda)/e_k(\lambda) = 1$, $y_k(\lambda) = k + 1$, and set $b = (k + 1)/\sqrt{k}$.
- If $\tau_k = \sum_{i > k} \lambda_i \ge b / 16$, then $x_k(\lambda) \ge \tau_k \ge b / 16 > (c_* / 6) b$.
- Otherwise $\tau_k < b / 16$. Put $q = \#\{1 \le i \le k : \lambda_i < b\}$. By Lemma 4.1 (since $\tilde{\tau} \le \tau_k$),
$$
q \;\le\; \tau_k (b + 1) \;=\; \frac{\tau_k}{b}\left(\frac{(k + 1)^2}{k} + \frac{k + 1}{\sqrt{k}}\right) \;<\; \frac{1}{16} (4 k) \;=\; \frac{k}{4}.
$$
Also $\sqrt{k} = y_k(\lambda)/b \le (k + 1)\tau_k / b$ and $q \le 4 k \tau_k / b \le 4(k + 1)\tau_k / b$, so $q + \sqrt{k} \le 5(k + 1)\tau_k / b$. With $j = k - q \ge 1$, $\lambda_j \ge b$, and $\sigma = (\lambda_{j+1}, \dots, \lambda_n)$, Proposition 4.6 gives $\mathcal{X}_{n,k,q}(\sigma) \ge c_* \frac{k+1}{q + \sqrt{s}} \tau_k \ge c_* \frac{k+1}{q + \sqrt{k}} \tau_k \ge \frac{c_*}{5} b$. Applying Lemma 2.3(2) with $a = b$ yields
$$
x_k(\lambda) \;\ge\; \frac{b \cdot (c_* b / 5)}{b + c_* b / 5} \;=\; \frac{c_*}{5 + c_*}\, b \;\ge\; \frac{c_*}{6}\, \frac{y_k(\lambda)}{\sqrt{k}}.
$$
- In **Regime III** ($m > 3 k$), $s = k$, so $x_k(\lambda) \ge \frac{c_*}{6} \frac{y_k(\lambda)}{\sqrt{s}} = \frac{\varepsilon \delta a}{192} \frac{y_k(\lambda)}{\sqrt{s}}$.
- In **Regime II** ($m \le 3 k$, $k < 12 m$), $\sqrt{k} < \sqrt{12}\sqrt{s} < 3.5 \sqrt{s}$, so $x_k(\lambda) \ge \frac{c_*}{21} \frac{y_k(\lambda)}{\sqrt{s}} = \frac{\varepsilon \delta a}{672} \frac{y_k(\lambda)}{\sqrt{s}}$.
- In **Regime I** ($k \ge 12 m$), Proposition 4.3 gives $x_k(\lambda) \ge \frac{\varepsilon \delta a}{9} \frac{y_k(\lambda)}{\sqrt{s}}$.

Taking the common worst constant across all three regimes and substituting (3.1):
$$
C \;=\; \frac{672}{\varepsilon \delta a} \;=\; 672 \cdot 36 \cdot e^{24 + 35 + 35} \;=\; 24{,}192\, e^{94} \;<\; 1.62 \times 10^{45}.
$$
This completes the proof of Theorem 1. $\square$

---

## 5. Proofs of Theorems 2, 3, and 4 (Lower Bounds, Exact Cases, and Barriers)

### 5.1 Proof of Theorem 2 (Rank-3 Plucker-Square Johnson-Graph Bound)

Let $Q \in \operatorname{St}(n, r)$ ($2 \le r \le n - 2$). For each $r$-subset $J \subset [n]$, put $p_J = \det(Q_J)$ and $w_J = p_J^2 \ge 0$, so $\sum_{|J|=r} w_J = 1$ by Cauchy-Binet. Let $A$ be the adjacency matrix of the Johnson graph $J(n, r)$ (where $J \sim J'$ iff $|J \cap J'| = r - 1$). For any $J$ with $w_J > 0$, setting $B = Q_{J^c} Q_J^{-1}$ gives
$$
g_J(Q) := \operatorname{tr}\!\bigl((Q_J Q_J^T)^{-1}\bigr) = \operatorname{tr}(I_r + B^T B) = r + \|B\|_F^2 = r + \frac{(A w)_J}{w_J}, \tag{5.1}
$$
because by Cramer's rule, $B_{a, b}^2 = \det(Q_{(J \setminus \{b\}) \cup \{a\}})^2 / \det(Q_J)^2 = w_{(J \setminus \{b\}) \cup \{a\}} / w_J$ for $a \notin J, b \in J$.

**Lemma 5.1 (Rank-3 Trace-Zero Squared-Area Bound).**
*Let $N \ge 3$ and let $q_1, \dots, q_N \in \mathbb{R}^2$. Define the symmetric $N \times N$ matrix $\widetilde{W}$ by $\widetilde{W}_{ij} = \det(q_i, q_j)^2$, and let $\tilde{w} \in \mathbb{R}^{\binom{N}{2}}$ be its upper-triangular vector indexed by unordered pairs $\{i, j\}$. Let $A_{J(N, 2)}$ be the adjacency matrix of the Johnson graph $J(N, 2)$. Then*
$$
\tilde{w}^T A_{J(N, 2)} \tilde{w} \;\le\; \left(\frac{4}{3} N - 2\right) \|\tilde{w}\|_2^2. \tag{5.2}
$$

*Proof.* Write $q_i = (x_i, y_i)^T$. Direct algebraic expansion gives the exact identity
$$
\widetilde{W}_{ij} = (x_i y_j - y_i x_j)^2
= \frac{1}{2}(x_i^2 + y_i^2)(x_j^2 + y_j^2) - \frac{1}{2}(x_i^2 - y_i^2)(x_j^2 - y_j^2) - 2(x_i y_i)(x_j y_j).
$$
Defining $u, v_1, v_2 \in \mathbb{R}^N$ by $u_i = 2^{-1/2}(x_i^2 + y_i^2)$, $(v_1)_i = 2^{-1/2}(x_i^2 - y_i^2)$, and $(v_2)_i = \sqrt{2}\, x_i y_i$, we have $\widetilde{W} = u u^T - v_1 v_1^T - v_2 v_2^T$. By Sylvester's law of inertia, $\widetilde{W}$ has rank at most $3$, at most one positive eigenvalue $\lambda_1 \ge 0$, and at most two negative eigenvalues $-\alpha, -\beta \le 0$ ($\alpha, \beta \ge 0$). Since $\widetilde{W}_{ii} = 0$ for all $i$, we have $0 = \operatorname{tr}(\widetilde{W}) = \lambda_1 - \alpha - \beta$, so $\lambda_1 = \alpha + \beta \ge \max(\alpha, \beta)$, hence $\|\widetilde{W}\| = \lambda_1 = \alpha + \beta$.

If $\widetilde{W} = 0$, (5.2) is trivial. Otherwise $\lambda_1 > 0$, $\|\widetilde{W}\|_F^2 = (\alpha + \beta)^2 + \alpha^2 + \beta^2 = 2(\alpha^2 + \alpha\beta + \beta^2)$, and
$$
\|\widetilde{W}\mathbf{1}_N\|_2^2 \;\le\; \|\widetilde{W}\|^2 \|\mathbf{1}_N\|_2^2 \;=\; (\alpha + \beta)^2 N.
$$
Because $4(\alpha^2 + \alpha\beta + \beta^2) - 3(\alpha + \beta)^2 = (\alpha - \beta)^2 \ge 0$, we obtain
$$
\|\widetilde{W}\mathbf{1}_N\|_2^2 \;\le\; \frac{2}{3} N \|\widetilde{W}\|_F^2.
$$
Finally, note that $\|\tilde{w}\|_2^2 = \frac{1}{2}\|\widetilde{W}\|_F^2$ and, using $\widetilde{W}_{ii} = 0$,
$$
\tilde{w}^T A_{J(N, 2)} \tilde{w}
= \frac{1}{2} \sum_{i, j = 1}^N \widetilde{W}_{ij} \bigl((\widetilde{W}\mathbf{1}_N)_i + (\widetilde{W}\mathbf{1}_N)_j - 2\widetilde{W}_{ij}\bigr)
= \|\widetilde{W}\mathbf{1}_N\|_2^2 - \|\widetilde{W}\|_F^2
\;\le\; \left(\frac{2}{3} N - 1\right)\|\widetilde{W}\|_F^2
= \left(\frac{4}{3} N - 2\right)\|\tilde{w}\|_2^2. \qquad \square
$$

*Proof of Theorem 2.* Fix any $(r - 2)$-subset $S_0 \subset [n]$ and put $T = [n] \setminus S_0$, $N = |T| = n - r + 2 \ge 4$. If $\operatorname{rank}(Q_{S_0}) < r - 2$, then $w_{S_0 \cup \{i, j\}} = 0$ for all $i, j \in T$. Otherwise let $U_0 \in \operatorname{St}(r, 2)$ be an orthonormal basis of $\operatorname{row}(Q_{S_0})^\perp$ and set $q_i = U_0^T (Q_{i,:})^T \in \mathbb{R}^2$ for $i \in T$. By the block determinant formula, $w_{S_0 \cup \{i, j\}} = \det(Q_{S_0} Q_{S_0}^T) \det(q_i, q_j)^2$. Applying Lemma 5.1 to $\{q_i : i \in T\}$ and multiplying by $\det(Q_{S_0} Q_{S_0}^T)^2$ gives
$$
\sum_{\substack{J, J' \supset S_0 \\ J \sim J'}} w_J w_{J'} \;\le\; \left(\frac{4}{3}(n - r + 2) - 2\right) \sum_{J \supset S_0} w_J^2.
$$
Sum this inequality over all $\binom{n}{r - 2}$ subsets $S_0$. Each ordered adjacent pair $(J, J')$ in $J(n, r)$ has $|J \cap J'| = r - 1$, so it appears in exactly $\binom{r-1}{r-2} = r - 1$ slices; each vertex $J$ appears in exactly $\binom{r}{r-2} = r(r - 1)/2$ slices. Dividing by $r - 1 \ge 1$ yields
$$
w^T A w \;\le\; \frac{r}{2}\left(\frac{4}{3}(n - r) + \frac{2}{3}\right) \|w\|_2^2 \;=\; \left(\frac{2}{3} r(n - r) + \frac{1}{3} r\right) \|w\|_2^2.
$$
Using positive weights $w_J^2$ in (5.1),
$$
\min_{|J| = r} g_J(Q) \;\le\; \frac{\sum_{w_J > 0} w_J^2 g_J(Q)}{\sum_J w_J^2} \;=\; r + \frac{w^T A w}{\|w\|_2^2} \;\le\; \frac{2}{3} r(n - r) + \frac{4}{3} r.
$$
Maximizing over $Q \in \operatorname{St}(n, r)$ gives $\mathcal{F}(n, r) \le \frac{2}{3} r(n - r) + \frac{4}{3} r$.

For complementary duality, let $[U,\, Q] \in O(n)$ with $U \in \operatorname{St}(n, k)$, $Q \in \operatorname{St}(n, m)$, and $I = [n] \setminus J$. Since $Q_J Q_J^T = I_m - U_J U_J^T$ and $U_I^T U_I = I_k - U_J^T U_J$ have the same non-unit eigenvalues (counting multiplicity), their inverse traces satisfy $\operatorname{tr}((Q_J Q_J^T)^{-1}) - m = \operatorname{tr}((U_I^T U_I)^{-1}) - k$, hence $\mathcal{F}(n, m) - m = \mathcal{F}(n, k) - k$. Comparing the bounds at $r = m$ ($\frac{2}{3} k m + \frac{4}{3} m$) and $r = k$ ($m - k + \frac{2}{3} k m + \frac{4}{3} k = \frac{2}{3} k m + m + \frac{1}{3} k$) gives $\mathcal{F}(n, m) \le \frac{2}{3} k m + m + \frac{1}{3}\min(k, m)$.

Finally, for the two-level spectrum $\lambda(L) = (L^{[k]}, 1^{[m]})$, we have $\lim_{L \to \infty} y_k(\lambda(L)) = (k + 1) m$ and $\lim_{L \to \infty} x_k(\lambda(L)) = \mathcal{X}_{n,k,0}(1^{[m]}) = \mathcal{F}(n, m)$ by Lemma 2.3(1), hence
$$
R_{n,k} \;\ge\; \frac{(k + 1) m}{\mathcal{F}(n, m)} \;\ge\; \frac{3(k + 1) m}{2 k m + 3 m + \min(k, m)}. \qquad \square
$$

---

### 5.2 Proof of Theorem 3 (Exact $m = 2$, Weighted $(m+1, m)$ Bound, and Exact $(4, 2)$ Value)

*Part 1 (Exact $m = 2$ bound).* Setting $r = 2$ in Theorem 2 directly yields $\mathcal{F}(n, 2) \le \frac{4}{3}(n - 2) + \frac{8}{3} = \frac{4}{3} n$ for all $n \ge 4$ (and for $n = 3$, $\mathcal{F}(3, 2) = 4 = \frac{4}{3} \cdot 3$ by Lemma 5.1). For sharpness when $n = 3 h$ ($h \ge 1$), let $Q_0 \in \operatorname{St}(3, 2)$ be the Mercedes-Benz frame with rows $q_r = \sqrt{2/3}(\cos(2\pi r/3), \sin(2\pi r/3))$ ($r = 0, 1, 2$), and form $Q \in \operatorname{St}(3h, 2)$ by repeating each row $h$ times scaled by $h^{-1/2}$. Then $Q^T Q = I_2$, any two copies of the same row form a singular $2 \times 2$ block (cost $+\infty$), and any two distinct row types form a block with Gram matrix $\frac{2}{3h} \begin{pmatrix} 1 & -1/2 \\ -1/2 & 1 \end{pmatrix}$, whose inverse trace is $4 h = \frac{4}{3} n$. Hence $\mathcal{F}(3h, 2) = 4h = \frac{4}{3} n$.

*Part 2 (Sharp weighted $(m+1, m)$ bound and independent Caratheodory proof for $m = 2$).* Let $U \in \operatorname{St}(m + 1, m)$ and $w_1, \dots, w_{m+1} > 0$ with $W = \sum_{i=1}^{m+1} w_i$, and let $v \in \operatorname{range}(U)^\perp$ be a unit vector with $p_i = v_i^2$ ($\sum_{i=1}^{m+1} p_i = 1$). Then $U U^T = I_{m+1} - v v^T$. For any $\ell$ with $p_\ell > 0$ and $I = [m+1] \setminus \{\ell\}$, Sherman-Morrison gives $(U_I U_I^T)^{-1} = (I_m - v_I v_I^T)^{-1} = I_m + p_\ell^{-1} v_I v_I^T$. Setting $A_I = \operatorname{diag}(w_i^{-1/2} : i \in I) U_I$ and $S = \sum_{i=1}^{m+1} w_i p_i > 0$,
$$
\|A_I^{-1}\|_F^2
= \operatorname{tr}\!\bigl(\operatorname{diag}(w_i : i \in I) (I_m + p_\ell^{-1} v_I v_I^T)\bigr)
= \sum_{i \ne \ell} w_i + \frac{\sum_{i \ne \ell} w_i p_i}{p_\ell}
= W - 2 w_\ell + \frac{S}{p_\ell}.
$$
Let $M = \min_{\ell : p_\ell > 0} (W - 2 w_\ell + S / p_\ell)$. If $M \le W$, then $M \le \frac{2m}{m+1} W$ trivially (as $m \ge 1$). Otherwise put $t = M - W > 0$. For every $\ell$ with $p_\ell > 0$, we have $p_\ell (t + 2 w_\ell) \le S$, so $w_\ell p_\ell \le S \frac{w_\ell}{t + 2 w_\ell}$; this also holds trivially when $p_\ell = 0$. Summing over $\ell = 1, \dots, m + 1$ and dividing by $S > 0$ yields
$$
1 \;\le\; \sum_{\ell = 1}^{m+1} \frac{w_\ell}{t + 2 w_\ell}.
$$
The function $f(x) = \frac{x}{t + 2x}$ has $f''(x) = -4t / (t + 2x)^3 < 0$ on $[0, \infty)$, so by Jensen's inequality,
$$
1 \;\le\; (m + 1)\, f\!\left(\frac{W}{m + 1}\right) \;=\; \frac{W}{t + \frac{2}{m + 1} W}
\;\implies\; t \;\le\; \frac{m - 1}{m + 1} W
\;\implies\; M = W + t \;\le\; \frac{2 m}{m + 1} W.
$$
For $m = 2$, given any $Q \in \operatorname{St}(n, 2)$ ($n \ge 3$), put $w_r = 1/n$ and $a_r = \sqrt{n}\, q_r$, so $\sum_{r=1}^n w_r a_r a_r^T = I_2$ and $\sum_{r=1}^n w_r = 1$. Whenever more than $3$ positive weights remain, the matrices $a_r a_r^T \in \operatorname{Sym}_2(\mathbb{R})$ (dimension $3$) are linearly dependent, so there is a nonzero $\gamma$ with $\sum \gamma_r a_r a_r^T = 0$ and $\sum \gamma_r \le 0$; updating $w_r \mapsto w_r + \theta_* \gamma_r$ with $\theta_* = \min_{\gamma_r < 0} w_r / (-\gamma_r)$ eliminates at least one row while preserving $\sum w'_r a_r a_r^T = I_2$ and $W' := \sum w'_r \le 1$ (Bonan Sun, 2026). Let $S$ be the surviving support ($2 \le |S| \le 3$) and form $U \in \operatorname{St}(|S|, 2)$ with rows $u_r = \sqrt{w'_r}\, a_r$ ($r \in S$), so for any $2$-subset $I \subset S$, $A_I = \operatorname{diag}((w'_i)^{-1/2} : i \in I) U_I = \sqrt{n}\, Q_I$. If $|S| = 2$, then $U$ is orthogonal and $\|Q_S^{-1}\|_F^2 = n \|A_S^{-1}\|_F^2 = n W' \le n < \frac{4}{3} n$; if $|S| = 3$, applying the weighted $m = 2$ bound yields a pair $I \subset S$ with $\|Q_I^{-1}\|_F^2 = n \|A_I^{-1}\|_F^2 \le \frac{4}{3} n W' \le \frac{4}{3} n$.

*Part 3 (Exact $(4, 2)$ value $\mathcal{F}(4, 2) = 3 + \sqrt{5}$).*
- *Lower bound (witness):* Let $c = (3 - \sqrt{5})/4 \in (0, 1/2)$, $s_0 = 1 - c = (1 + \sqrt{5})/4$, $b = 1/(2 s_0) = (\sqrt{5} - 1)/2$, and $a_0 = (1 - c/s_0)/2 = (3 - \sqrt{5})/2$. Take $Q \in \mathbb{R}^{4 \times 2}$ with rows $q_1 = q_2 = (\sqrt{a_0}, 0)$, $q_3 = (\sqrt{b c}, \sqrt{b s_0})$, and $q_4 = (\sqrt{b c}, -\sqrt{b s_0})$. Direct check gives $Q^T Q = \operatorname{diag}(2a_0 + 2bc,\, 2bs_0) = I_2$. For $J = \{1, 2\}$, $Q_J$ is singular (cost $+\infty$); for $J = \{3, 4\}$, $\operatorname{tr}((Q_J Q_J^T)^{-1}) = (2b)/(4 b^2 c s_0) = 1/c = 3 + \sqrt{5}$; and for the four remaining pairs $J = \{i, j\}$ ($i \in \{1, 2\}, j \in \{3, 4\}$), $\operatorname{tr}((Q_J Q_J^T)^{-1}) = (a_0 + b)/(a_0 b s_0) = 2 + 2/(s_0 - c) = 3 + \sqrt{5}$. Thus $\mathcal{F}(4, 2) \ge 3 + \sqrt{5}$.
- *Upper bound:* For any $Q \in \operatorname{St}(4, 2)$, let $(x_1, y_1), (x_2, y_2), (x_3, y_3)$ be the absolute values of the three complementary pairs of $2 \times 2$ minors, ordered so $p_1 := x_1 y_1 = \max_i x_i y_i$. By Cauchy-Binet and the real Plucker relation, $\sum_{i=1}^3 (x_i^2 + y_i^2) = 1$ and $p_1 = p_2 + p_3$ where $p_i = x_i y_i$. For each pair $(x, y)$, let $s_i = x_i^2 + y_i^2$. By (5.1), for $x > 0$, $g = 2 + (1 - x^2 - y^2)/x^2 = 1 + (1 - y^2)/x^2$. Put $M = \min_{|J|=2} g_J(Q)$; if $M \le 4$ we are done, so assume $M > 4$. Then $(M - 1)x^2 + y^2 \le 1$ and $x^2 + (M - 1)y^2 \le 1$ hold for every pair $(x_i, y_i)$ (including when $x_i$ or $y_i$ is $0$). Adding gives $M s_i \le 2$, while taking the maximum yields $\frac{M}{2} s_i + \frac{M - 2}{2}\sqrt{s_i^2 - 4 p_i^2} \le 1$. Squaring $(M - 2)\sqrt{s_i^2 - 4 p_i^2} \le 2 - M s_i$ simplifies identically to
$$
(M - 2)^2 p_i^2 \;\ge\; (1 - s_i)\bigl((M - 1) s_i - 1\bigr).
$$
Because $M s_i \le 2 \iff 1 - s_i \ge (M - 1) s_i - 1$, this implies $(M - 2) p_i \ge (M - 1) s_i - 1$ for every $i \in \{1, 2, 3\}$ (trivially if $(M - 1) s_i - 1 \le 0$). Summing for $i = 2, 3$ and using $p_2 + p_3 = p_1 \le s_1 / 2$ and $s_2 + s_3 = 1 - s_1$:
$$
\frac{M - 2}{2} s_1 \;\ge\; (M - 2)(p_2 + p_3) \;\ge\; (M - 1)(1 - s_1) - 2
\;\implies\; \frac{3 M - 4}{2} s_1 \;\ge\; M - 3.
$$
Substituting $s_1 \le 2 / M$ yields $(3 M - 4)/M \ge M - 3$, i.e., $M^2 - 6 M + 4 \le 0$, hence $M \le 3 + \sqrt{5}$. $\square$

---

### 5.3 Proof of Theorem 4 (GTZ Barrier and Finite-$L$ Rectangular Transfer)

*Part 1 (GTZ Barrier).* Immediate from $\|Q_J^{-1}\|_2^2 \le \|Q_J^{-1}\|_F^2 = \operatorname{tr}((Q_J Q_J^T)^{-1})$ and $\lim_{L \to \infty} y_k(L^{[k]}, 1^{[m]})/x_k(L^{[k]}, 1^{[m]}) = (k+1)m / \mathcal{F}(n, m)$.

*Part 2 (Finite-$L$ Cauchy-Interlacing Transfer).* Consider $\lambda = (L^{[m]}, 1^{[m]})$ with $n = 2m$, $k = m$, and $L > 1$. For any $V = [U,\, Q] \in O(2m)$ with $U, Q \in \operatorname{St}(2m, m)$, the precision matrix is $K_V^{-1} = L^{-1} I_{2m} + (1 - L^{-1}) Q Q^T$. Choose a subset $S_0 \subset [2m]$ of size $|S_0| = m - t$ ($1 \le t \le m - 1$) attaining $\operatorname{tr}((Q_{S_0} Q_{S_0}^T)^{-1}) \le G(2m, m, t)$, and extend $S_0$ arbitrarily to any $m$-subset $J \supset S_0$. Let $\mu_1 \ge \cdots \ge \mu_m \ge 0$ be the eigenvalues of $Q_J Q_J^T$ and $\nu_1 \ge \cdots \ge \nu_{m - t} > 0$ be those of $Q_{S_0} Q_{S_0}^T$. By Cauchy interlacing, $\mu_i \ge \nu_i$ for $1 \le i \le m - t$, while $\mu_i \ge 0$ for $i > m - t$. Therefore,
$$
\mathcal{E}_{J^c}(K_V)
= \sum_{i = 1}^m \frac{1}{L^{-1} + (1 - L^{-1})\mu_i}
\;\le\; \frac{L}{L - 1} \sum_{i = 1}^{m - t} \frac{1}{\nu_i} + t L
\;\le\; \frac{L}{L - 1} G(2m, m, t) + t L.
$$
Taking the maximum over $V \in O(2m)$ gives $x_m(L^{[m]}, 1^{[m]}) \le \frac{L}{L - 1} G(2m, m, t) + t L$.

Now suppose $G(2m, m, t) \le \frac{m^2}{t \phi(m)}$ with $1 \le t < \sqrt{m}$ and $\phi(m) \to \infty$. For $m \ge 4$ and $\phi(m) \ge 1$, set $\tilde{\phi}(m) = \min(\phi(m),\, m^2 / (4 t^2)) \ge \min(\phi(m),\, m/4) \to \infty$ and choose $L = \frac{m^2}{t^2 \tilde{\phi}(m)} \in [4, m^2]$. Then $G(2m, m, t) \le \frac{m^2}{t \tilde{\phi}(m)}$ and $\frac{L}{L - 1} \le \frac{4}{3}$, so
$$
x_m(L^{[m]}, 1^{[m]}) \;\le\; \frac{4}{3}\,\frac{m^2}{t \tilde{\phi}(m)} + \frac{m^2}{t \tilde{\phi}(m)} \;=\; \frac{7}{3}\,\frac{m^2}{t \tilde{\phi}(m)}.
$$
To lower-bound $y_m(L^{[m]}, 1^{[m]})$, write $e_m(L^{[m]}, 1^{[m]}) = L^m \sum_{r=0}^m a_r$ with $a_r = \binom{m}{r}^2 L^{-r}$, and $e_{m+1}(L^{[m]}, 1^{[m]}) = L^m \sum_{r=1}^m b_r$ with $b_r = \binom{m}{r-1}\binom{m}{r} L^{-(r-1)}$ (setting $b_0 = b_{m+1} = 0$). Then $b_r = a_r \frac{r L}{m - r + 1}$ for $1 \le r \le m$, and $b_{r+1} = a_r \frac{m - r}{r + 1}$ for $0 \le r \le m - 1$. Check every $r \in \{0, \dots, m\}$:
- for $r = 0$, $\frac{1}{2}(b_0 + b_1) = \frac{m}{2} a_0 \ge \frac{\sqrt{L}}{2} a_0$ (since $L \le m^2$);
- for $r = m$, $\frac{1}{2}(b_m + b_{m+1}) = \frac{m L}{2} a_m \ge \frac{\sqrt{L}}{2} a_m$ (since $L \ge 1$);
- for $1 \le r \le m - 1$, AM-GM together with $\frac{r}{r+1} \ge \frac{1}{2}$ and $\frac{m - r}{m - r + 1} \ge \frac{1}{2}$ gives
$$
\frac{1}{2}(b_r + b_{r+1})
= \frac{a_r}{2}\!\left(\frac{r L}{m - r + 1} + \frac{m - r}{r + 1}\right)
\;\ge\; a_r \sqrt{\frac{r(m - r) L}{(r + 1)(m - r + 1)}}
\;\ge\; \frac{\sqrt{L}}{2}\, a_r.
$$
Summing over $r = 0, \dots, m$ and multiplying by $L^m$ yields
$$
e_{m+1}(L^{[m]}, 1^{[m]})
= L^m \cdot \frac{1}{2}\sum_{r=0}^m (b_r + b_{r+1})
\;\ge\; \frac{\sqrt{L}}{2}\, L^m \sum_{r=0}^m a_r
= \frac{\sqrt{L}}{2}\, e_m(L^{[m]}, 1^{[m]}) \qquad (1 \le L \le m^2). \tag{5.3}
$$
Thus $y_m(L^{[m]}, 1^{[m]}) = (m + 1)\frac{e_{m+1}}{e_m} \ge \frac{m \sqrt{L}}{2} = \frac{m^2}{2 t \sqrt{\tilde{\phi}(m)}}$, giving
$$
R_{2m, m} \;\ge\; \frac{y_m(L^{[m]}, 1^{[m]})}{x_m(L^{[m]}, 1^{[m]})} \;\ge\; \frac{3}{14} \sqrt{\tilde{\phi}(m)} \;\ge\; \frac{3}{14}\sqrt{\min(\phi(m),\, m / 4)} \;\longrightarrow\; \infty. \qquad \square
$$

### 5.4 Remark on Why Naive Johnson-Graph Weightings Cannot Beat $O(m^2)$

For any $Q \in \operatorname{St}(n, m)$ with squared Plucker weights $w_J = \det(Q_J)^2$ and any base subset $J_0$ with $w_{J_0} > 0$ ($B = Q_{I_0} Q_{J_0}^{-1}$ having singular values $\sigma_1, \dots, \sigma_s$), summing $(A w)_J$ across Hamming shell $|J \cap I_0| = t$ obeys the exact identity
$$
\sum_{|J \cap I_0| = t} (A w)_J
= w_{J_0}\Bigl((k - t + 1)(m - t + 1) e_{t-1}(\sigma^2) + t(k + m - 2t) e_t(\sigma^2) + (t + 1)^2 e_{t+1}(\sigma^2)\Bigr),
$$
while $\sum_{|J \cap I_0| = t} w_J = w_{J_0} e_t(\sigma^2)$. Hence volume sampling conditioned on $|J \cap I_0| = t$ satisfies
$$
\mathbb{E}_{|J \cap I_0| = t,\, \mathrm{vol}}\bigl[g_J(Q)\bigr]
\;\le\; m + t(k + m - 2t) + (k - t + 1)(m - t + 1)\frac{e_{t-1}(\sigma^2)}{e_t(\sigma^2)} + (t + 1)^2 \frac{e_{t+1}(\sigma^2)}{e_t(\sigma^2)},
$$
with equality whenever every $t \times t$ minor of $B$ is nonzero, and the $e_t(\sigma^2)$-weighted average of the right-hand side over $t = 0, \dots, s$ equals $(k + 1)m$ identically. Moreover:
- For Haar random $Q \in \operatorname{St}(2m, m)$, the $w$-Rayleigh quotient satisfies $\mathbb{E}[w^T A w]/\mathbb{E}[\|w\|_2^2] = \frac{1}{3} m^2$, so no quadratic Rayleigh-quotient bound on $w$ can improve beyond a factor of $3$.
- For $\beta$-power weightings $\frac{(w^{\beta-1})^T A w}{\|w\|_\beta^\beta}$, the block direct sum $Q = Q_1 \oplus Q_2$ of a Haar frame $Q_1 \in \operatorname{St}(m, m/2)$ (which requires $\beta \gtrsim \sqrt{m}$ to drop from $m^2/(8\beta)$ to $m^{3/2}$) and the rank-1 perturbation $Q_2 \in \operatorname{St}(m, m/2)$ corresponding to $B_2 = 0.9\, \mathbf{1}_{m/2}\mathbf{1}_{m/2}^T$ (where the unique max-volume spike $J_0$ dominates whenever $\beta \gg \log m$ and has cost $0.81 m^2 / 4$) forces $\inf_{\beta \ge 1} \frac{(w^{\beta-1})^T A w}{\|w\|_\beta^\beta} = \Omega(m^2 / \log m)$.

Thus breaking the $O(m^2)$ barrier for $\mathcal{F}(2m, m)$ (or beating Avron-Boutsidis's $m^2/(t + 1)$ for $G(2m, m, t)$ with $t \ll \sqrt{m}$) requires an inherently non-global selection method exploiting the Grassmannian structure beyond global moments of $w_J$.

---

## References

1. N. Amsel et al. (eds.), *Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*, arXiv:2602.05394v3 (2026), Section 4.2, Problem 4.7.
2. M. Fornace and M. Lindsey, *Column and Row Subset Selection Using Nuclear Scores: Algorithms and Theory for Nystrom Approximation, CUR Decomposition, and Graph Laplacian Reduction*, arXiv:2407.01698v2 (2024).
3. S. Holden, *TR-03: an all-spectrum upper bound* (14 September 2026) and prior archives *TR03_analysis*, *TR03_continuation*, *TR03_reduction_addendum*, OpenProblemsInNLA (`ajt60gaibb/OpenProblemsInNLA`, `references/holden-further-2026-09-14/TR-03/`).
4. H. Avron and C. Boutsidis, *Faster subset selection for matrices and applications*, SIAM J. Matrix Anal. Appl. **34**(4) (2013), 1464-1499.
5. S. A. Goreinov, E. E. Tyrtyshnikov, and N. L. Zamarashkin, *A theory of pseudoskeleton approximations*, Linear Algebra Appl. **261** (1997), 1-21.
6. Y. P. Hong and C.-T. Pan, *Rank-revealing QR factorizations and the singular value decomposition*, Math. Comp. **58** (1992), 213-232.
7. R. Sengupta and M. Pautov, *On the submatrices with the best-bounded inverses*, arXiv:2604.05944v5 (2026).
8. B. Sun, *Selecting $2 \times 2$ submatrices with optimally bounded inverses*, arXiv:2611.34506v2 (2026).
9. J. Acevedo, G. Blekherman, S. Debus, S. Lee, and C. Riener, *Eigenvalues of locally positive semidefinite matrices: Frames, Grassmannians, Graphs, and the GTZ Conjecture*, arXiv:2612.26932v1 (2026).
