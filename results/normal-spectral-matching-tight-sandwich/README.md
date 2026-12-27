# Elementary half-integer upper bound, tight relaxation sandwich, and exact 2x2 realization for SP-07

27 December 2026. For equal-sized complex normal matrices $A, B \in \mathbb{C}^{n \times n}$ with optimal eigenvalue matching distance $d_\infty(A, B)$, numerical radius $w(E) = \max_{\|x\|_2 = 1} |x^* E x|$, and Euclidean operator norm $\|E\|_2$, let $C_{\rm normal}$ and $C_w$ denote the dimension-free suprema of $d_\infty(A, B) / \|A - B\|_2$ and $d_\infty(A, B) / w(A - B)$ over all finite orders $n \ge 1$ and unequal normal pairs.

**Main results:**

```math
C_{\rm normal} \le C_w \le \frac{941}{500} = 1.882,
\qquad
\sqrt{2} \le C_w,
```

```math
C_{\rm planar} \ge \frac{7}{4} = 1.75,
\qquad
\frac{73}{40} = 1.825 \le C_{\rm angular} \le \frac{941}{500} = 1.882.
```

- **Improved universal upper bound ($C_{\rm normal} \le C_w \le 941/500 = 1.882$):** Improves the previous [1.89 bound](../normal-spectral-matching-two-line-and-barrier/README.md) using an 11-term signed radial test built from half-integer Rodrigues kernels $(1 - |z|^2)^{3/2}$ and $(1 - |z|^2)^{5/2}$. Their 2D Fourier transforms reduce to elementary rational combinations of $\sin t$, $\cos t$, and $1/t^r$, allowing exact collected $1/t^r$ tail cancellation, a sharp three-line $2/(\pi T)$ average-cosine integration-by-parts tail bound, spherical Sonin-Polya $L^1$ derivative control, exact integer angle-stepped midpoint quadrature past $t = 48$, and an exact integer dynamic programming certificate at $H = 120$ with certified surplus $> 5.98 \times 10^{-4}$ (over 4x larger than the 1.89 surplus).
- **Tightened smooth planar speed barrier ($C_{\rm planar} \ge 7/4 = 1.75$):** Improves the previous planar barrier $100/61 \approx 1.6393$ by $+0.1107$. Constructs a 31-atom exact rational radial witness $f(t) = \sum a_j J_0(r_j t)$ with $1 \le r_j \le 15$, $\sum a_j = 1$, $\sum a_j r_j^2 = 0$, $c_4 > 0.919$, and smooth sphere lift $y(u) = (f(|u|), \sqrt{1 - f(|u|)^2})$ satisfying all ordinary Gram positivity constraints, joint derivative energy $\|\partial_1 y\|^2 + \|\partial_2 y\|^2 < (4/7)^2$, and complex derivative bounds $\|(\partial_1 \pm i\partial_2) y\| < 4/7$. Certified for all $t > 0$ via a 4-tier elementary Sonin-Polya Lyapunov envelope evaluating Bessel series only up to argument $240$.
- **Sharp 1D angular / $C_w$ relaxation barrier ($C_{\rm angular} \ge 73/40 = 1.825$):** Constructs a 32-atom exact rational witness satisfying $1 \le r_j \le 15$, $\sum a_j = 1$, $0 < -f''(0) < (40/73)^2$, and $f(t)^2 + (f'(t) / (40/73))^2 < 1$ for all $t > 0$. This proves no argument using only the 1D angular-speed relaxation ($|\theta'| \le w(A - B)$ plus spectral support gap outside the unit disk, the exact framework of both the 1.89 and 1.882 proofs) can reach below $1.825$, sandwiching the entire 1D angular relaxation to the 3.1% interval $[1.825, 1.882]$.
- **Exact $2 \times 2$ realization of $C_w \ge \sqrt{2}$:** Replaces the previous $2N$-dimensional asymptotic chain with the explicit $2 \times 2$ normal pair $A = \operatorname{diag}(1, -1)$ and $B = \begin{pmatrix} 0 & i \\ i & 0 \end{pmatrix}$, which satisfies $(A - B)^2 = 0$, $\|A - B\|_2 = 2$, $w(A - B) = 1$, and $d_\infty(A, B) = \sqrt{2}$ directly in dimension 2.

- [Full proof, error ledgers and verification details](PROOF.md)
- Exact checks: run `bash replay.sh` to verify `SHA256SUMS` and compare `python3 -IB verify.py` byte-for-byte against `verified.txt` (100% pure-Python stdlib integer and rational arithmetic; refuses `-O` and `-OO`).

Scope and limits: neither sharp matrix constant ($C_{\rm normal}$ or $C_w$) is determined, and the operator-norm target $\pi/2$ remains open. Both relaxation barriers rule out scalar speed-based relaxations (1D angular below $1.825$ and smooth 2D planar below $1.75$), not proofs using richer matrix or non-abelian structure.
