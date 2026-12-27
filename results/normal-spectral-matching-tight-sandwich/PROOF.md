# Elementary half-integer upper bound, tight relaxation sandwich, and exact 2x2 realization for SP-07

Local research note, 27 December 2026. Run `python3 -IB verify.py` (or `bash replay.sh`). The checker uses only Python standard-library integers and exact `Fraction` arithmetic, refuses optimized Python (`-O` and `-OO`), and certifies every quantitative bound below. It does not formally verify the surrounding analytical derivations in a proof assistant. No search program or external data is required.

For equal-sized complex normal matrices $A, B \in \mathbb{C}^{n \times n}$, let $d_\infty(A, B)$ be the minimum over permutations $\pi \in S_n$ of $\max_i |\lambda_i(A) - \lambda_{\pi(i)}(B)|$, counting algebraic multiplicities. Write $w(E) = \max_{\|x\|_2 = 1} |x^* E x|$ and $\|E\|_2$ for the numerical radius and Euclidean operator norm. Let $C_{\rm normal}$ and $C_w$ be the suprema of $d_\infty(A, B) / \|A - B\|_2$ and $d_\infty(A, B) / w(A - B)$ over all finite orders $n \ge 1$ and unequal normal pairs.

**Main Theorems.**

1. **Universal upper bound (Section 1):**
   $$C_{\rm normal} \le C_w \le \frac{941}{500} = 1.882,$$
   with strict inequality $d_\infty(A, B) < \frac{941}{500} w(A - B)$ whenever $d_\infty(A, B) > 0$.
2. **Smooth planar speed relaxation barrier (Section 2):** There exists an explicit 31-atom rational radial measure supported on $1 \le |z| \le 15$ whose smooth sphere-valued planar lift $y: \mathbb{R}^2 \to S^1 \subset \mathbb{R}^2$ satisfies $y(0) = (1, 0)$, Fourier support gap outside $\{|z| < 1\}$, $-h''(0) = 0$, all ordinary Gram positivity constraints, joint derivative energy $\|\partial_1 y(u)\|_2^2 + \|\partial_2 y(u)\|_2^2 < (4/7)^2$, and complex derivative bounds $\|(\partial_1 \pm i\partial_2) y(u)\|_2 < 4/7$ for all $u \in \mathbb{R}^2$. Hence the planar speed relaxation constant satisfies
   $$C_{\rm planar} \ge \frac{7}{4} = 1.75.$$
3. **1D angular / $C_w$ relaxation barrier (Section 3):** There exists an explicit 32-atom rational radial measure supported on $1 \le |z| \le 15$ whose circular-averaged Fourier transform $h(t) = \cos \theta(t)$ satisfies $h(0) = 1$, $\theta(0) = 0$, Fourier support gap outside $\{|z| < 1\}$, all 1D unit-sphere Gram positivity constraints, and strictly sub-threshold angular speed $|\theta'(t)| < 40/73$ for all $t \ge 0$. Hence the 1D angular-speed relaxation constant satisfies
   $$\frac{73}{40} = 1.825 \le C_{\rm angular} \le \frac{941}{500} = 1.882.$$
4. **Exact $2 \times 2$ realization of $C_w \ge \sqrt{2}$ (Section 4):** The $2 \times 2$ normal pair $A = \operatorname{diag}(1, -1)$ and $B = \begin{pmatrix} 0 & i \\ i & 0 \end{pmatrix}$ satisfies $(A - B)^2 = 0$, $\|A - B\|_2 = 2$, $w(A - B) = 1$, and $d_\infty(A, B) = \sqrt{2}$.

This note builds directly on the repository's [prior SP-07 package](../normal-spectral-matching-two-line-and-barrier/PROOF.md), which proved $1.0373054176426 < C_{\rm normal} \le C_w \le 1.89$, $C_w \ge \sqrt{2}$ (via an asymptotic $2N$-dimensional chain), and $C_{\rm planar} \ge 100/61 \approx 1.6393$.

---

## 1. Universal upper bound $C_{\rm normal} \le C_w \le 941/500 = 1.882$

### 1.1 Reduction to the 1D angular-speed relaxation

The reduction from arbitrary unequal normal pairs $(A, B)$ with $d_\infty(A, B) = 1$ (achieved by positive scaling) to the 1D angular-speed relaxation is identical to Section 3 of [the prior SP-07 note](../normal-spectral-matching-two-line-and-barrier/PROOF.md): Hall's augmenting-path decomposition of the bipartite graph of eigenvalue pairs at distance $< 1$ produces index subsets $I, J$ with $|I| + |J| > n$ and $|a_i - b_j| \ge 1$ for all $i \in I, j \in J$. Choosing a unit vector $x$ in the intersection of the corresponding eigenbasis spans and setting $H_A(e) = e_1 \operatorname{Re} A + e_2 \operatorname{Im} A$, $y(t, e) = e^{i t H_B(e)} e^{-i t H_A(e)} x$, and $h(t) = \operatorname{avg}_{e \in S^1} \operatorname{Re}(x^* y(t, e))$ yields:
- $h(0) = 1$, $|h(t)| \le 1$, and $\theta(t) = \arccos h(t)$ starts at $\theta(0) = 0$ and is $w(A - B)$-Lipschitz;
- $h(t) = \sum_{i \in I, j \in J} \operatorname{Re}\langle Q_j x, P_i x \rangle J_0(t |a_i - b_j|)$ where every radius $|a_i - b_j| \ge 1$.

Thus for every radial function $K \in C^0(\mathbb{R}^2)$ supported on $\{|z| \le 1\}$ whose radial Fourier kernel $k(t) = t \widehat K(t)$ (with $\widehat K(v) = (2\pi)^{-1} \int_{\mathbb{R}^2} e^{-i v \cdot z} K(z)\,dz$) lies in $L^1(0, \infty)$, Gaussian-regularized 2D Fourier inversion gives $\int_0^\infty k(t) J_0(t|z|)\,dt = K(z) = 0$ for all $|z| \ge 1$, and therefore
$$
\int_0^\infty k(t) h(t)\,dt = 0. \tag{1}
$$

### 1.2 Elementary half-integer Rodrigues kernels

In [the prior SP-07 note](../normal-spectral-matching-two-line-and-barrier/PROOF.md), integer Rodrigues polynomials of order $m = 3$ produced Bessel kernels $J_{4+2j}(t)/t^3$, which vanish to order $3$ at $|z| = 1$. Dropping the boundary order to half-integer values $m \in \{3/2, 5/2\}$ sharpens the radial weight near $|z| = 1$ while replacing integer Bessel functions by elementary combinations of $\sin t$, $\cos t$, and $1/t^r$.

For $m \in \{3/2, 5/2\}$ and integer $j \ge 0$, define on $u = |z|^2 \le 1$
$$
K_j^{(m)}(z) = \frac{1}{j!} \left(\frac{d}{du}\right)^j \big[u^j (1 - u)^{m+j}\big],
$$
extended by zero for $|z| > 1$. By the Leibniz rule, every term carries a factor $(1 - u)^{m+r}$ with $m + r \ge 3/2 > 1$, so $K_j^{(m)} \in C^1(\mathbb{R}^2)$ and vanishes with its gradient on $|z| = 1$. Integrating the radial Hankel transform $\widehat K_j^{(m)}(t) = \frac{1}{2} \int_0^1 K_j^{(m)}(\sqrt u) J_0(t \sqrt u)\,du$ by parts $j$ times (all boundary terms vanish at $u = 0$ via $u^{j-r}$ and at $u = 1$ via $(1-u)^{m+j-r}$ with $m+j-r \ge m+1 > 2$) and applying the Beta integral $\int_0^1 u^s (1-u)^{m+j}\,du = \Gamma(s+1)\Gamma(m+j+1)/\Gamma(s+m+j+2)$ yields
$$
t \widehat K_j^{(m)}(t) = \frac{2^m \Gamma(m+j+1)}{j!} \cdot \frac{J_{m+1+2j}(t)}{t^m}.
$$
Let $p = m + 1/2 \in \{2, 3\}$ and $k = m + 1/2 + 2j = p + 2j$. Define the spherical-Bessel elementary function
$$
f_k(t) := \sqrt{\frac{\pi t}{2}} J_{k+1/2}(t) = \sum_{r=0}^\infty \frac{(-1)^r t^{2r+k+1}}{2^r r! (2r + 2k + 1)!!}. \tag{2}
$$
Since $\Gamma(r + k + 3/2) = \sqrt{\pi} (2r + 2k + 1)!! / 2^{r + k + 1}$, the $\sqrt{\pi}$ factor cancels identically in (2), leaving purely rational power-series coefficients. Up to a positive normalizing constant depending only on $(m, j)$, the radial test kernel is
$$
\frac{f_k(t)}{t^p} = \sqrt{\frac{\pi}{2}} \frac{J_{k+1/2}(t)}{t^{p - 1/2}}.
$$

We establish three elementary identities directly from the power series (2):

1. **Three-term recurrence and elementary representation:** Directly from (2), $f_0(t) = \sin t$ (using $2^r r! (2r+1)!! = (2r+1)!$) and $f_1(t) = \frac{\sin t}{t} - \cos t$ (since $\frac{1}{(2r+3)!} - \frac{1}{(2r+2)!} = -\frac{2r+2}{(2r+3)!} = -\frac{1}{2^r r!(2r+3)!!}$). For all $k \ge 1$, comparing coefficients of $t^{2r+k+2}$ gives
   $$
   f_{k+1}(t) = \frac{2k+1}{t} f_k(t) - f_{k-1}(t).
   $$
   Hence by induction $f_k(t) = P_k(1/t) \sin t + Q_k(1/t) \cos t$ for explicit integer polynomials $P_k, Q_k$ of degree at most $k$.
2. **Derivative identity and small-$t$ envelope:** Term-by-term differentiation of (2) gives
   $$
   f_k'(t) = f_{k-1}(t) - \frac{k}{t} f_k(t) \qquad (k \ge 1), \qquad \left(\frac{f_k(t)}{t^p}\right)' = \frac{f_{k-1}(t)}{t^p} - \frac{k+p}{t^{p+1}} f_k(t). \tag{3}
   $$
   Integrating $(t^k f_k(t))' = t^k f_{k-1}(t)$ from $0$ to $t$ and inducting from $|f_0(t)| = |\sin t| \le t$ proves $|f_k(t)| \le \frac{t^{k+1}}{(2k+1)!!}$ for all $t \ge 0$.
3. **Spherical Sonin-Polya Lyapunov envelope:** From (3) and the three-term recurrence, $f_k$ satisfies $f_k''(t) + \left(1 - \frac{k(k+1)}{t^2}\right) f_k(t) = 0$. For $k \ge 1$ and $t > \sqrt{k(k+1)}$, put $q_k(t) = 1 - k(k+1)/t^2 > 0$ and
   $$
   E_k^{\rm sph}(t) := f_k(t)^2 + \frac{f_k'(t)^2}{q_k(t)}.
   $$
   Differentiating gives
   $$
   (E_k^{\rm sph})'(t) = 2 f_k f_k' + \frac{2 f_k' f_k''}{q_k(t)} - \frac{2 k(k+1) f_k'(t)^2}{t^3 q_k(t)^2} = -\frac{2 k(k+1) f_k'(t)^2}{t^3 q_k(t)^2} \le 0.
   $$
   Therefore $|f_k(t)| \le \sqrt{E_k^{\rm sph}(a)}$ for every $t \ge a > \sqrt{k(k+1)}$. Combined with the small-$t$ bound, for every $q \ge 1$, $r \ge 2$, and integer $a > \sqrt{q(q+1)}$,
   $$
   \int_0^\infty \frac{|f_q(t)|}{t^r}\,dt \le \frac{a^{q+2-r}}{(q+2-r)(2q+1)!!} + \frac{\sqrt{E_q^{\rm sph}(a)}}{(r-1) a^{r-1}}. \tag{4}
   $$

### 1.3 Choice of 11-term kernel and collected $1/t^r$ tail

We form the 11-term test kernel
$$
k(t) = 10^{-4} \sum_{(k, p, c)} c \frac{f_k(t)}{t^p}
$$
with exact integer triples $(k, p, c)$:
- Five $m = 5/2$ ($p = 3$) terms: $(3, 3, 23661)$, $(7, 3, 10981)$, $(15, 3, -69765)$, $(19, 3, 67829)$, $(21, 3, -48910)$.
- Six $m = 3/2$ ($p = 2$) terms: $(2, 2, 46876)$, $(8, 2, 1264)$, $(10, 2, -2619)$, $(12, 2, 2755)$, $(16, 2, -118)$, $(18, 2, 1926)$.

Since $k \ge p$ and $k - p$ is even for every term, each term arises from an integer index $j = (k-p)/2 \ge 0$, vanishes at $t = 0$ (at least linearly), and lies in $L^1(0, \infty)$, so (1) holds. Applying (3) and (4) (evaluating $f_q(a)$ and $f_{q-1}(a)$ at exact integers $a$ by alternating power series with certified outward square roots) certifies
$$
\int_0^\infty |k'(t)|\,dt \le 18.883641101 < 20.
$$

Collecting powers of $1/t$ across all 11 terms yields the exact rational representation
$$
k(t) = \sum_{r=2}^{24} \frac{p_r \sin t + q_r \cos t}{t^r} \qquad (t > 0),
$$
with $q_2 = 0$. Crucially, collecting $p_r, q_r$ before bounding the tail preserves all cross-term cancellation in the leading $1/t^2$ coefficient $p_2$.

To bound $\int_T^\infty k(t) h(t)\,dt$ tightly for $w(A - B) \le d = 500/941$ at $T = 512$, consider the $\pi$-periodic mean-zero function $g(t) = |\cos t| - 2/\pi$ and its odd $\pi$-periodic antiderivative $G_0(t) = \int_0^t g(s)\,ds$. On $[0, \pi/2]$, $G_0(t) = \sin t - (2/\pi) t$ vanishes at both endpoints and attains its unique maximum at $t_* = \arccos(2/\pi)$. Using Machin's 80-term rational enclosure $[\pi_-, \pi_+]$ of $\pi$, the checker verifies three exact inequalities:
$$
\cos(22/25) > 2/\pi_- \ge 2/\pi \implies t_* > 22/25,
\qquad
(78/100)^2 + (2/\pi_+)^2 > 1 \implies \sin t_* < 78/100,
$$
$$
\max_{t \in \mathbb{R}} |G_0(t)| = G_0(t_*) < \frac{78}{100} - \frac{2}{\pi_+} \cdot \frac{22}{25} < \frac{1}{4}.
$$
Integrating $\int_T^\infty (|\cos t| - 2/\pi) t^{-r}\,dt$ by parts once therefore gives, for every $r \ge 2$ and $T > 0$ (and identically for $|\sin t| = |\cos(t - \pi/2)|$),
$$
\int_T^\infty \frac{|\cos t|}{t^r}\,dt = \frac{2}{\pi (r-1) T^{r-1}} - \frac{G_0(T)}{T^r} + r \int_T^\infty \frac{G_0(t)}{t^{r+1}}\,dt \le \frac{2}{\pi_- (r-1) T^{r-1}} + \frac{1}{2 T^r}. \tag{5}
$$
For each power $r \ge 2$, combining (5) directly with one integration by parts of $\int_T^\infty (\sin t / t^r) h(t)\,dt$ against the $d$-Lipschitz unit function $h$ (and identically for $\cos t$) bounds each term's tail magnitude by
$$
\tau_r(T, d) := \min\left\{\frac{2}{\pi_- (r-1) T^{r-1}} + \frac{1}{2 T^r}, \;\; \frac{2 d}{\pi_- (r-1) T^{r-1}} + \frac{1 + d/2 + 2/\pi_-}{T^r} + \frac{r}{2 T^{r+1}}\right\}.
$$
Summing $(|p_r| + |q_r|) \tau_r(512, 500/941)$ over $2 \le r \le 24$ certifies the tail debit $\le 0.002824309997$.

### 1.4 Two-regime cell integration and exact integer dynamic program

Set $H = 120$, $a = 1/H$, $\eta = d a = 25/5646$, $T = 512$, $M = H T = 61440$, $t_{\rm split} = 48$, $M_{\rm sp} = H t_{\rm split} = 5760$, $Q = 2^{60}$, and $Q_{\rm rot} = 2^{100}$. Let $W_i = \int_{ia}^{(i+1)a} k(t)\,dt$.

1. **Cell-mean covariance error:** Replacing $k$ by its mean $W_i / a$ on each cell costs at most $\frac{d a^2}{8} \int_0^T |k'(t)|\,dt \le \frac{18.883641101 \, d}{8 H^2} \le 0.000087099095$.
2. **Exact antiderivative on $[0, 48]$:** Since $k + 2 - p$ is even for all 11 terms, the antiderivative $K(t) = \int_0^t k(s)\,ds$ is a single even power series $\sum_{s \ge 1} \alpha_s t^{2s}$. Truncating each basis function at $m = 100$ leaves an absolute remainder at $t = 48$ verified strictly below $1/Q$. Evaluating $K(i/H)$ at scale $Q$ by exact integer Horner arithmetic and taking consecutive differences gives $|W_i - w_i / Q| \le 4/Q$ for all $0 \le i < M_{\rm sp}$.
3. **Exact angle-stepped midpoint quadrature on $[48, 512]$:** On each cell $[ia, (i+1)a]$ with midpoint $t_{\rm mid} = (i + 1/2) a$, Taylor's theorem with integral remainder gives
   $$
   \left|W_i - a k(t_{\rm mid})\right| \le \frac{a^2}{8} \int_{ia}^{(i+1)a} |k''(t)|\,dt.
   $$
   Differentiating $(p_r \sin t + q_r \cos t)/t^r$ twice and integrating term by term from $t_{\rm split} = 48$ to $\infty$ certifies
   $$
   \sum_{i = M_{\rm sp}}^{M-1} |W_i - a k(t_{\rm mid})| \le \frac{a^2}{8} \sum_{r=2}^{24} (|p_r| + |q_r|) \left(\frac{1}{(r-1) 48^{r-1}} + \frac{2}{48^r} + \frac{r}{48^{r+1}}\right) \le 0.000001207131.
   $$
   To compute $a k(t_{\rm mid})$ at scale $Q$ without high-argument power series, the checker encloses $(\cos(1/240), \sin(1/240))$ to accuracy $< 3/Q_{\rm rot}$, squares once for the step rotation $(\cos(1/120), \sin(1/120))$, binary-exponentiates to $2 M_{\rm sp} + 1 = 11521$, and steps across the $55680$ cells by fixed-point complex multiplication at scale $Q_{\rm rot} = 2^{100}$. Using the explicit multiplication error law $|\operatorname{round}(w_1 w_2) - z_1 z_2| \le e_1 + e_2 + e_1 e_2 + 2/Q_{\rm rot}$, `verify.py` tracks the worst-case Euclidean error across both binary exponentiation and all $55680$ linear steps, certifying it strictly below $2^{-75}$, so that the trigonometric error per cell is strictly below $1/Q$ and $|a k(t_{\rm mid}) - w_i / Q| \le 2/Q < 4/Q$.
4. **Common-shift interpolation and exact DP:** Replacing $W_i$ by $w_i / Q$ costs at most $\text{quad\_err} + 4 M / Q$. Averaging over $u \in [0, a)$ and a common phase shift $v \in [0, 1)$ with $j_i = \lfloor \theta(ia + u)/\eta + v \rfloor \in \{0, \dots, J_{\max}\}$ ($J_{\max} = \lfloor 4/\eta \rfloor + 2 = 905$) introduces cosine interpolation and rounding error at most $\left(\sum |w_i| / Q\right)(\eta^2/8 + 2/Q) \le 0.000005811899$, while the initial state $j_0 \in \{0, 1\}$ has probability of $1$ at most $1/2$. Running the exact backward integer DP $V_i(j) = w_i c_j + \min_{|l - j| \le 1} V_{i+1}(l)$ certifies
   $$
   \frac{V_0(0) + \min(V_0(0), V_0(1))}{2 Q^2} - \text{cell\_err} - \text{quad\_err} - \frac{4M}{Q} - \text{cos\_err} - \text{tail\_debit} \ge \frac{598167009}{10^{12}} > \frac{5}{10000}.
   $$
This contradicts (1), proving $d_\infty(A, B) < \frac{941}{500} w(A - B)$ whenever $d_\infty(A, B) > 0$. Since $w(E) \le \|E\|_2$, Theorem 1 follows.

---

## 2. Tightened smooth planar speed barrier ($C_{\rm planar} \ge 7/4 = 1.75$)

### 2.1 Sonin-Polya Lyapunov envelopes for $J_0$ and $J_1$

Write $y_0(x) = \sqrt{x} J_0(x)$ and $y_1(x) = \sqrt{x} J_1(x)$. From Bessel's equation, $y_0'' + (1 + \frac{1}{4x^2}) y_0 = 0$ and $y_1'' + (1 - \frac{3}{4x^2}) y_1 = 0$. Define the rational quadratic functionals (free of square roots via $J_0' = -J_1$ and $J_1' = J_0 - J_1/x$):
$$
E_0(x) := (y_0')^2 + \left(1 + \frac{1}{4x^2}\right) y_0^2 = \left(x + \frac{1}{2x}\right) J_0(x)^2 - J_0(x) J_1(x) + x J_1(x)^2 \qquad (x > 0),
$$
$$
\widetilde E_1(x) := y_1^2 + \frac{(y_1')^2}{1 - 3/(4x^2)} = x J_1(x)^2 + \frac{x J_0(x)^2 - J_0(x) J_1(x) + J_1(x)^2 / (4x)}{1 - 3/(4x^2)} \qquad (x > 1).
$$
Direct differentiation yields
$$
E_0'(x) = -\frac{y_0(x)^2}{2 x^3} \le 0 \quad (x > 0), \qquad \widetilde E_1'(x) = -\frac{3 (y_1'(x))^2}{2 x^3 (1 - 3/(4x^2))^2} \le 0 \quad (x > 1).
$$
Hence both functionals are monotonically decreasing. For any radius $r \ge 1$ and any $t \ge 16$, evaluating $E_0(16 r)$ and $\widetilde E_1(16 r)$ at the single reference argument $16 r$ gives
$$
|J_0(r t)| \le \frac{\sqrt{E_0(16 r) / r}}{\sqrt{t}}, \qquad |J_1(r t)| \le \frac{\sqrt{\widetilde E_1(16 r) / r}}{\sqrt{t}} \qquad (\forall \, t \ge 16). \tag{6}
$$
Because (6) retains the full $t^{-1/2}$ decay using reference points with $16 r \le 240$, we never evaluate any Bessel power series beyond argument $240$.

### 2.2 Convexity of the split-envelope norm

For any finite set of atoms $\{(r_j, a_j)\}$ with $r_j \ge 1$, split $f(t) = f_{\rm sub}(t) + f_{\rm rem}(t)$ and define $v_{\rm sub}(t) = (f_{\rm sub}(t), f'_{\rm sub}(t)/D) \in \mathbb{R}^2$. If $|f_{\rm rem}(t)| \le e_0$ and $|f'_{\rm rem}(t)/D| \le e_1$ uniformly on an interval $[t_a, t_b]$, define $\Phi(x, y) := \sqrt{(|x| + e_0)^2 + (|y| + e_1)^2}$. Then:
- $\Phi$ is $1$-Lipschitz in Euclidean norm: $|\Phi(u) - \Phi(w)| \le \|u - w\|_2$ (by the reverse triangle inequality and $||a| - |b|| \le |a - b|$);
- $\Phi$ is convex on $\mathbb{R}^2$: $(x, y) \mapsto (|x| + e_0, |y| + e_1)$ is componentwise convex and nonnegative, and $(u, v) \mapsto \sqrt{u^2 + v^2}$ is convex and nondecreasing on $\mathbb{R}_{\ge 0}^2$.

Consequently, on any grid cell $[t_k, t_{k+1}]$ of length $h = 1/H_{\rm grid}$, linear interpolation of $v_{\rm sub}$ has Euclidean error at most $\delta_{\rm interp} = \frac{h^2}{8} (M_{2,\rm sub} + M_{3,\rm sub}/D)$ (using $|f_{\rm sub}^{(p)}| \le M_{p,\rm sub} := \sum_{\rm sub} |a_j| r_j^p$ from the angular integral of $J_0$), and therefore
$$
\sqrt{f(t)^2 + (f'(t)/D)^2} \le \Phi(v_{\rm sub}(t)) \le \max\big(\Phi(v_{\rm sub}(t_k)), \Phi(v_{\rm sub}(t_{k+1}))\big) + \delta_{\rm interp}. \tag{7}
$$

### 2.3 Exact 4-tier certification at $D = 4/7$ ($C_{\rm planar} = 7/4 = 1.75$)

Let $\{(r_j, a_j)\}$ be the 31 nonzero rational pairs in `planar_witness_data()` of `verify.py`, with $1 \le r_j \le 15$. Exact rational arithmetic verifies $\sum a_j = 1$, $\sum a_j r_j^2 = 0$, and $c_4 = -\sum a_j r_j^4 / 64 > 0.919691489$. Put $f(t) = \sum a_j J_0(r_j t)$, $D = 4/7$, and $e_6 = M_6 / 2304$. We certify
$$
f(t)^2 + (f'(t)/D)^2 < 1 \qquad (\forall \, t > 0) \tag{8}
$$
across five covering intervals:

- **Tier 0, $t \in (0, 1/8]$:** Since $(15/8)^2 < 64$, the Maclaurin tails of $J_0(r_j t)$ and $J_1(r_j t)$ strictly alternate and decrease past degree $4$. Thus $f(t) = 1 - c_4 t^4 + \rho_0(t)$ with $|\rho_0(t)| \le e_6 t^6$ and $|f'(t)| \le (4 c_4 + 6 e_6 s_0^2) t^3$ at $s_0 = 1/8$. The checker verifies $c_4 > e_6 s_0^2$, $(c_4 + e_6 s_0^2) s_0^4 < 1$, and $(4 c_4 + 6 e_6 s_0^2)^2 s_0^2 / D^2 < (c_4 - e_6 s_0^2)(2 - (c_4 + e_6 s_0^2) s_0^4)$, proving (8) on $(0, 1/8]$.
- **Tier 1, $t \in [1/8, 16]$:** All 31 atoms ($r_j t \le 240$) are combined into a single even series in $z = (t/16)^2 \in [0, 1]$ through index $m = 390$ and evaluated by fixed-point integer Horner arithmetic at scale $Q_{\rm in} = 2^{90}$ on the grid $i/512$. Since $z \in [0, 1]$, each Horner division step adds at most $1/Q_{\rm in}$ without amplification, so the total truncation plus Horner error per coordinate is strictly below $2/Q$. With (7) ($e_0 = e_1 = 0$), the certified upper bound is $\le 0.999886120 < 1$.
- **Tier 2, $t \in [16, 64]$:** Split into low radii $r_j \le 7/2$ ($r_j t \le 224$, combined series through $m = 370$ on step $1/128$) and high radii $r_j > 7/2$ bounded via (6) at $t \ge 16$. By (7), the certified upper bound is $\le 0.998945359 < 1$.
- **Tier 3, $t \in [64, 160]$:** Split into very-low radii $r_j \le 3/2$ ($r_j t \le 240$, combined series through $m = 390$ on step $1/32$) and remaining radii $r_j > 3/2$ bounded via (6) at $t \ge 64$. By (7), the certified upper bound is $\le 0.925808930 < 1$.
- **Tier 4, $t \ge 160$:** Applying (6) to all 31 atoms at $t \ge 160$ yields
  $$
  f(t)^2 + (f'(t)/D)^2 \le \frac{1}{160}\left[\left(\sum |a_j| C_{0,16}(r_j)\right)^2 + \left(\sum |a_j| \frac{r_j}{D} C_{1,16}(r_j)\right)^2\right] \le 0.886509312 < 1.
  $$

Now define $y(u) := (f(|u|), \sqrt{1 - f(|u|)^2}) \in S^1 \subset \mathbb{R}^2$. Since $|f(t)| < 1$ for all $t > 0$ by (8), $y$ is $C^\infty$ away from $0$. Near $u = 0$, $1 - f(|u|)^2 = |u|^4 (2 c_4 + |u|^2 \psi(|u|^2))$ with $2 c_4 > 0$ and $\psi$ real-analytic, so $\sqrt{1 - f(|u|)^2} = |u|^2 \sqrt{2 c_4 + |u|^2 \psi(|u|^2)}$ is real-analytic at the origin as well. Differentiating along radial coordinates gives, for every $u \neq 0$,
$$
\|\partial_1 y(u)\|_2^2 + \|\partial_2 y(u)\|_2^2 = \|(\partial_1 \pm i\partial_2) y(u)\|_{\mathbb{C}^2}^2 = \frac{f'(|u|)^2}{1 - f(|u|)^2} < D^2 = \left(\frac{4}{7}\right)^2,
$$
while $\partial_1 y(0) = \partial_2 y(0) = 0$. Every ordinary Gram matrix $\langle y(u_a), y(u_b) \rangle$ is positive semidefinite because $y(u)$ takes values in the unit sphere of $\mathbb{R}^2$, and $\langle y(0), y(u) \rangle = f(|u|)$ has Fourier support strictly outside $\{|z| < 1\}$. This proves Theorem 2.

---

## 3. Sharp 1D angular / $C_w$ relaxation barrier ($C_{\rm angular} \ge 73/40 = 1.825$)

In the 1D angular-speed relaxation of Section 1.1 (used to prove both $C_w \le 1.89$ and Theorem 1's $C_w \le 1.882$), the circular-averaged function $h(t)$ satisfies only $h(0) = 1$, Fourier support gap outside $\{|z| < 1\}$, unit-sphere 1D Gram positivity, and $|\theta'(t)| \le D$ for $\theta(t) = \arccos h(t)$. In particular, differentiating $\cos \theta(t)$ twice at $t = 0$ imposes only $0 \le -h''(0) \le D^2$, rather than the stronger planar operator-norm bound $-h''(0) \le \|E\|_2^2 / 2$.

Let $\{(r_j, a_j)\}$ be the 32 nonzero rational pairs in `angular_witness_data()` of `verify.py`, with $1 \le r_j \le 15$, $\sum a_j = 1$, and $D = 40/73$. Put $c_2 = \frac{1}{4}\sum a_j r_j^2$, $c_4 = -\frac{1}{64}\sum a_j r_j^4$, and $e_6 = M_6 / 2304$. The checker verifies
$$
0 < -f''(0) = 2 c_2 = 0.279239422\ldots < D^2 = \frac{1600}{5329} = 0.300243948\ldots
$$
(note that $-f''(0) > D^2/2$, separating this 1D angular witness from the planar operator-norm regime of Section 2).

We certify $f(t)^2 + (f'(t)/D)^2 < 1$ for all $t > 0$ using the same 4-tier architecture:

- **Tier 0, $t \in (0, 1/16]$:** Set $s_0 = 1/16$, $u_- = c_2 - |c_4| s_0^2 - e_6 s_0^4$, $u_+ = c_2 + |c_4| s_0^2 + e_6 s_0^4$, and $v_+ = 2 c_2 + 4 |c_4| s_0^2 + 6 e_6 s_0^4$. By the alternating Maclaurin bounds ($15 s_0 < 1$), $1 - u_+ t^2 \le f(t) \le 1 - u_- t^2$ and $|f'(t)| \le v_+ t$ on $(0, s_0]$. The checker verifies $u_- > 0$, $u_+ s_0^2 < 1$, and $v_+^2 / D^2 < u_- (2 - u_+ s_0^2)$, giving $(f'(t)/D)^2 < (1 - f(t))(1 + f(t)) = 1 - f(t)^2$ on $(0, 1/16]$.
- **Tiers 1 to 4:** Identical to Section 2.3 (starting Tier 1 at $s_0 = 1/16$), certifying strict upper bounds $\le 0.999990372$ on $[1/16, 16]$, $\le 0.998109613$ on $[16, 64]$, $\le 0.971452439$ on $[64, 160]$, and squared tail bound $\le 0.945040230 < 1$ on $[160, \infty)$.

Setting $\theta(t) := \arccos f(t)$ and $y(t) := (\cos \theta(t), \sin \theta(t)) \in S^1 \subset \mathbb{R}^2$ produces a unit-sphere 1D curve with $h(t) = \langle y(0), y(t) \rangle = f(t)$, Fourier support strictly outside $\{|z| < 1\}$, and speed
$$
|\theta'(t)| = \frac{|f'(t)|}{\sqrt{1 - f(t)^2}} < D = \frac{40}{73} \qquad (t > 0), \qquad \lim_{t \to 0^+} |\theta'(t)| = \sqrt{-f''(0)} < D.
$$
Hence no proof resting exclusively on the 1D angular-speed relaxation can establish a constant smaller than $73/40 = 1.825$. Together with Theorem 1, this sandwiches the sharp constant of the 1D angular-speed relaxation in $[1.825, 1.882]$.

---

## 4. Exact $2 \times 2$ realization of $C_w \ge \sqrt{2}$

Define the $2 \times 2$ complex matrices
$$
A = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix} = \sigma_z, \qquad B = \begin{pmatrix} 0 & i \\ i & 0 \end{pmatrix} = i \sigma_x.
$$
Both are unitary (hence normal), with eigenvalues $\sigma(A) = \{1, -1\}$ and $\sigma(B) = \{i, -i\}$. Every eigenvalue of $A$ lies at Euclidean distance $\sqrt{1^2 + 1^2} = \sqrt{2}$ from every eigenvalue of $B$, so
$$
d_\infty(A, B) = \sqrt{2}.
$$
Let $E = A - B = \sigma_z - i \sigma_x$. Because $\sigma_z^2 = \sigma_x^2 = I$ and $\sigma_z \sigma_x + \sigma_x \sigma_z = 0$:
- $E^2 = \sigma_z^2 - \sigma_x^2 - i(\sigma_z \sigma_x + \sigma_x \sigma_z) = 0$;
- $E^* E = (\sigma_z + i \sigma_x)(\sigma_z - i \sigma_x) = 2 I - i(\sigma_z \sigma_x - \sigma_x \sigma_z) = 2(I + \sigma_y)$ has eigenvalues $4$ and $0$, so $\|E\|_2 = 2$;
- for every real angle $\theta$, the Hermitian part $H(\theta) = \operatorname{Re}(e^{-i\theta} E) = \cos\theta \, \sigma_z - \sin\theta \, \sigma_x$ satisfies
  $$
  H(\theta)^2 = (\cos^2\theta + \sin^2\theta) I = I,
  $$
  so $\lambda_{\max}(H(\theta)) = 1$ identically, giving $w(A - B) = \max_\theta \lambda_{\max}(H(\theta)) = 1$.

Therefore $d_\infty(A, B) / w(A - B) = \sqrt{2}$ is attained exactly at order $n = 2$ (removing the $O(1/N)$ remainder of the $2N$-dimensional chain used in [the prior note](../normal-spectral-matching-two-line-and-barrier/PROOF.md)). All matrix identities above are verified directly over $\mathbb{Z}[i]$ in `verify_2x2_cw()`.
