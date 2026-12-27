# Universal normal spectral matching below 1.49 (below pi/2) and sharp parity-lattice constants for SP-07

27 December 2026. For equal-size complex normal matrices $A, B \in \mathbb{C}^{n \times n}$ with $E = A - B$, optimal eigenvalue matching distance $d_\infty(A, B)$, numerical radius $w(E) = \max_{\Vert x \Vert = 1} |x^* E x|$, Euclidean operator norm $\Vert E \Vert$, and symmetrized square norm

```math
J(E) = \left\Vert \frac{E^*E + EE^*}{2} \right\Vert^{1/2} = \Vert (\operatorname{Re} E)^2 + (\operatorname{Im} E)^2 \Vert^{1/2},
```

we have $w(E) \le J(E) \le \Vert E \Vert$.

**Main results:**

1. **Universal normal spectral matching below $1.49$ and below $\pi/2$ (Theorem 4):** In every finite dimension, if $d_\infty(A, B) > 0$, then

```math
d_\infty(A, B) < \frac{148999}{100000}\, J(A - B) \le \frac{148999}{100000}\,\Vert A - B \Vert,
```

so $C_{\rm normal} \le 1.48999 < 1.49 < \pi/2 \approx 1.5708$. This breaks through the certified $373/200 = 1.865$ nonradial scalar relaxation barrier ([normal-spectral-matching-scalar-barrier-and-two-term-bound](../normal-spectral-matching-scalar-barrier-and-two-term-bound/README.md)), improves on the $941/500 = 1.882$ numerical-radius bound ([normal-spectral-matching-tight-sandwich](../normal-spectral-matching-tight-sandwich/README.md)), and cuts the classical Bhatia-Davis-McIntosh (1983) universal constant $2.903887$ by $48.7\%$.

More strongly, at threshold $J(E) \le 100000/148999$, the Schur-filtered change-of-eigenbasis matrix $M_{ji} = W(\beta_j - \alpha_i)(G^* F)_{ji}$ (supported strictly on pairs with $|\beta_j - \alpha_i| < 1$) satisfies $\sigma_{\min}(M) > 10^{-5}$. Filtering the full unitary $G^* F$ before choosing a vector turns a missing match ($\det M = 0$) into a unit vector whose entire vector-valued Fourier integral vanishes, letting the joint planar derivative energy $\Vert \partial_1 y \Vert^2 + \Vert \partial_2 y \Vert^2 \le J(E)^2$ and an exact tridiagonal SDP contradiction over $43,200$ intervals break the scalar barrier.

2. **Sharp parity-lattice constants (Theorem 3):** For selected eigenvalues on opposite parity classes of $\mathbb{Z} + i\mathbb{Z}$ at unit separation:
   - The sharp constant for nontrivial subspace intersection is $\sqrt{2}$ for all three of $w(E)$, $J(E)$, and $\Vert E \Vert$ (attained in order $2$ for $w(E)$, strict for finite matrices and approached by finite pairs with exact intersections for $J(E)$ and $\Vert E \Vert$).
   - The sharp constant in $\Vert PQ \Vert \le C \max\{\Vert PEQ \Vert, \Vert QEP \Vert\}$ (equivalently, the two simultaneous compressed rectangular Sylvester differences) is $\pi/\sqrt{2} \approx 2.22144$, and remains sharp with a genuine one-label Hall deficit and $d_\infty(A, B) = 1$, ruling out improving $1.882$ via those two compressed norms alone.

- [Full proof, tridiagonal SDP certificate and parity-lattice constructions](PROOF.md)
- Exact checks: run `bash replay.sh` to verify `SHA256SUMS` and compare `python3 -IB verify.py` byte-for-byte against `verified.txt` (100% stdlib exact integer and rational interval arithmetic certifying all $43,200$ intervals in both forward and reverse elimination with contradiction margin $> 8.99 \times 10^{-6}$, plus Machin enclosures and lattice witnesses; refuses `-O` and `-OO`).

The [Lean 4 proof](../../formalization/sp07/README.md) establishes the operator-norm and symmetrized-energy upper bounds in Theorem 4. Lean checks the interval certificate in the kernel.

The exact all-dimension constant $C_{\rm normal}$ remains open. The lower bound $C_{\rm normal} > 1.0373$, the numerical-radius bound $C_w \le 1.882$ and the parity-lattice results are outside this formalization.
