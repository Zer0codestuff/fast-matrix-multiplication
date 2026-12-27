# Matrix-multiplication-optimal polynomial approximations of the sign function (Simons Problems 6.3, 6.4, and 6.5)

Self-contained proofs and pure Python 3 standard-library certification suite
(exact `fractions.Fraction` identities and 45-digit directed-rounding integer
interval arithmetic with zero floating-point trust in the certifications)
addressing Simons Workshop 2026 Problems 6.3, 6.4, and 6.5
(`arXiv:2602.05394v3`, Section 6.3, *Matrix sign function*).

## Main results

Let $I = [-1, -\delta] \cup [\delta, 1]$ ($\delta \in (0, 1)$), let
$\Pi_{2^m}^*$ denote the class of univariate polynomials evaluable with at most
$m$ matrix-matrix multiplications and arbitrary additions/scalings, and let
$\Pi_{2^{2T}}^{\mathrm{comp}} \subset \Pi_{2^{2T}}^*$ denote compositions of
$T$ odd cubics $a_t x + b_t x^3$:

1. **Complete resolution of Problem 6.4 (NO for every $m \ge 1$ and $\delta \in (0, 1)$, Section 2):**
   - **Universal Affine Virial Theorem (Theorem 2.1):** Using translation and
     dilation invariance of $\overline{\Pi_{2^m}^*}$, every local $L^2(I)$
     minimizer $p^*$ satisfies
     $e(1)^2 - e(-1)^2 = e(\delta)^2 - e(-\delta)^2$ and
     $(e(1)^2 + e(-1)^2) - \delta(e(\delta)^2 + e(-\delta)^2) = \int_I e(x)^2\,dx > 0$,
     yielding $e(1)^2 + e(-1)^2 < 2 E^2$ strictly ($E = \max_I |e|$) and at most
     $\deg(p^*) + 2$ attainment points of $E$ on $I$, strictly ruling out
     Chebyshev equioscillation for every $(m, \delta)$.
   - **Exact rational disproofs for $m = 1, 2$ and discrete $\ell^2$ (Theorem 2.2):**
     Proves $\Pi_{2^1}^* = \Pi_2$, $\Pi_{2^2}^* = \Pi_4$, $|e(\delta)| > |e(1)|$
     identically in $\mathbb{Q}(\delta)$ for $m = 1, 2$, and the same failure at
     $m = 1$ for every symmetric discrete $\ell^2$ grid on $I$ with at least $2$
     positive nodes.
   - **Non-existence in unclosed $\Pi_{2^3}^*$ (Theorems 1.1 and 2.3):** Proves
     no degree-$7$ polynomial lies in $\Pi_{2^3}^*(\mathbb{C})$ while a
     zero-square-root rational scheme places every degree-$8$ real polynomial
     ($a_8 \ne 0$) in $\Pi_{2^3}^*(\mathbb{R})$, so $\overline{\Pi_{2^3}^*(\mathbb{R})} = \Pi_8(\mathbb{R})$
     and neither the $L^2$ nor $L^\infty$ infimum is attained in unclosed
     $\Pi_{2^3}^*$.
2. **Sharp two-regime asymptotics for Problem 6.3 (Sections 4 and 5):**
   - **Self-contained uniform lower bounds (Theorem 4.1, Corollary 4.2):**
     Elementary Bernstein and Chebyshev-orthogonality proofs (no $\log(1/\delta)$
     loss) establish $m^*(\delta, \epsilon) \ge \log_2(1/\delta) + \log_2\log(1/\epsilon) - O(1)$
     and $\log(1/\epsilon_m^*(\delta)) \le (\frac{1}{2}\log\frac{1+\delta}{1-\delta}) 2^m + \frac{m}{2}\log 2 + \frac{1}{2}\log\pi$
     over both $\mathbb{R}$ and $\mathbb{C}$.
   - **Symmetry-breaking upper bounds (Section 5):** Breaking odd symmetry yields
     $m^*(\delta, \epsilon) \le A_{\mathrm{ub}} \log_2(1/\delta) + B_{\mathrm{ub}} \log_2\log(1/\epsilon) + O(1)$
     with purely hand-verifiable rational constants $A_{\mathrm{ub}} < 1.3383$
     (Rubensson quadratic folding) and $B_{\mathrm{ub}} = 6/\log_2 20 < 1.3883$
     (exact rational $P_{5,4}, P_{4,5} \in \Pi_{2^3}^*(\mathbb{Q})$, order $20$
     in $6$ matmuls), sharpened via directed-rounding Krawczyk certification to
     $A_{\mathrm{ub}} = 3/\log_2 \lambda_8 < 1.09072$ ($\lambda_8 \in [6.72946280, 6.72946281]$,
     within $9.1\%$ of $1$) and $B_{\mathrm{ub}} = 8/\log_2 56 < 1.37757$
     (order-$(8, 7)$ scheme in $\Pi_{2^4}^*(\mathbb{R})$, order $56$ in $8$
     matmuls).
3. **Exact cubic composition asymptotics and resolution of Problem 6.5 (Sections 3 and 6):**
   - **Exact Bottcher asymptotics (Theorems 3.1 and 3.2):** Proves the exact
     closed-form recursion $e_{t+1} = g(e_t)^2$, sharpened non-asymptotic bound
     $\epsilon_{2T}^{\mathrm{comp}}(\delta) < (\frac{1-\delta}{1+\delta})^{2^T}$,
     and exact Bottcher law $\epsilon_{2T}^{\mathrm{comp}}(\delta) = \frac{4}{3}\exp(-C_3(\delta) 2^T)(1 + O(\epsilon_{2T}^{\mathrm{comp}}))$
     with $C_3(\delta) = \Theta(\delta^{\beta_3})$ ($\beta_3 = \log 2 / \log(3\sqrt{3}/2) \approx 0.725982$).
   - **Doubly-exponential separation (Theorem 6.2):**
     $\log(1/\epsilon_{2T}^*(\delta)) / \log(1/\epsilon_{2T}^{\mathrm{comp}}(\delta)) \ge c(\delta)(56^{1/4}/2)^T > c(\delta)(1.36778)^T \to \infty$.
   - **Unconditional global bound and tight linear scaling (Theorems 6.3 and 6.4):**
     $\epsilon_{2m}^{\mathrm{comp}}(\delta) < \epsilon_m^*(\delta)$ for **every**
     $m \ge 1$ and **every** $\delta \in (0, 1)$, proving $T^*(m, \delta) \le m$
     unconditionally (analytic for $m = 1, 2$ and $m \ge 22$, certified by a
     60-subinterval directed-rounding monotone covering for $3 \le m \le 21$),
     and pinning $T^*(m, \delta)/m \in [0.725919, 1]$ (fixed $\delta$, $m \to \infty$)
     and $[0.66560, 0.72599]$ (burn-in regime).

## Scope and open status

- Problem 6.4 is completely resolved.
- In Problems 6.3 and 6.5, determining the exact limiting constants
  $A^* \in [1, 1.09072]$ and $B^* \in [1, 1.37757]$ remains open (proving
  $A^* > 1$ or $B^* > 1$ encounters a multiplicative complexity lower-bound
  barrier).

## Files

- `PROOF.md`: complete self-contained proofs of Theorems 1.1 through 6.4.
- `verify.py`: deterministic Python 3 standard-library verifier using exact
  `Fraction` arithmetic and 45-digit directed-rounding integer intervals
  (rejects `-O` and `-OO`).
- `replay.sh`: checks `SHA256SUMS`, confirms `-O`/`-OO` rejection, and replays
  `verify.py` byte-identically against `verified.txt`.
- `verified.txt`: captured exact output of `python3 -IB verify.py`.
- `SHA256SUMS`: SHA-256 digests of all package files.

## Verification

```sh
bash replay.sh
```
