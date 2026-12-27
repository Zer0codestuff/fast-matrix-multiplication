# Finite two-line transfer, a 1.89 universal upper bound, and a planar speed barrier for SP-07

27 December 2026. For arbitrary equal-sized complex normal matrices $A, B \in \mathbb{C}^{n \times n}$ with optimal eigenvalue matching distance $d_\infty(A, B)$, numerical radius $w(E) = \max_{\|x\|_2 = 1} |x^* E x|$, and spectral norm $\|E\|_2$, let $C_{\rm normal}$ and $C_w$ be the dimension-free suprema of $d_\infty(A, B) / \|A - B\|_2$ and $d_\infty(A, B) / w(A - B)$ over all finite orders and unequal pairs.

**Main results:**

```math
1.0373054176426 < C_{\rm normal} \le C_w \le \frac{189}{100} = 1.89,
\qquad
\sqrt{2} \le C_w.
```

- **Finite algebraic lower bound ($C_{\rm normal} > 1.0373054176426$):** Transfers Holden's stationary phase model ([SP-07 report](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/references/holden-sp-continuations-2026-09-14/SP-07/report.tex)) to an explicit finite algebraic normal pair of order $2 \cdot 10^{500}$ with an exact one-label pigeonhole deficit ($N + 1$ upper vs $N$ lower eigenvalues), two separated tapers, a polar-unitary finite implementation, and sliding-window norm certification, exceeding both Holbrook (1992) and Holden's order-193 finite certificate ($20000000/19281027 \approx 1.037289$). Also proves the general finite transfer $C_{\rm normal} \ge \sqrt{(b+c)^2 + T^{-2}}$ for all $b, c \ge 0$, $b + c < 1$.
- **Numerical-radius lower bound ($C_w \ge \sqrt{2}$):** An explicit $2N$-dimensional finite normal chain whose real difference anticommutes with the off-diagonal imaginary difference, leaving a diagonal remainder of norm at most $\pi / N$, gives $w(A - B) \le 1 + \pi / N$ and $d_\infty(A, B) \ge \sqrt{2}$ (already exceeding $1.414$ at $N = 40000$).
- **Improved universal upper bound ($C_{\rm normal} \le C_w \le 1.89$):** Improves the repository's [below-two bound](../normal-spectral-matching-universal-below-two/README.md) ($200/103 \approx 1.94175$) using a 12-term signed radial polynomial test, integration-by-parts Bessel tails, common-shift linear interpolation, and an exact integer dynamic programming certificate.
- **Planar speed relaxation barrier ($C' \ge 100/61 \approx 1.6393 > \pi/2$):** Constructs an explicit smooth sphere-valued radial witness $y(u) = (f(|u|), \sqrt{1 - f(|u|)^2})$ certified in exact rational arithmetic that satisfies the support gap, planar speed $\le 61/100$, derivative-energy bounds, and all Gram positivity constraints. Hence no proof relying solely on those relaxation constraints (including anisotropic disk-supported Fourier tests) can reach $\pi/2$.

- [Full proof, error ledgers and prior literature](PROOF.md)
- Exact checks: run `bash replay.sh` to verify `SHA256SUMS` and compare `python3 -IB verify.py` byte-for-byte against `verified.txt` (100% exact integer/rational arithmetic, refuses `-O` and `-OO`).

Scope and limits: neither sharp constant ($C_{\rm normal}$ or $C_w$) is determined, and the operator-norm upper target $\pi/2$ remains open (the barrier applies to the planar speed relaxation, not to the full matrix problem). The algebraic pair certifying $1.0373054176426$ is defined by an explicit formula and certified by uniform estimates rather than materialized explicitly.
