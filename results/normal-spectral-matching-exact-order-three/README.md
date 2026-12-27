# The sharp order-three normal spectral matching constant C_3 = sqrt(28/27)

27 December 2026. Determines the exact worst-case constant for optimal eigenvalue matching of $3 \times 3$ complex normal matrices in Euclidean operator norm, resolving [Tang, arXiv:2609.09177v2, Section 3, Question 2](https://arxiv.org/html/2609.09177v2) and improving the November 28 SP-07 upper bound $\sqrt{7/5}$ down to Krause's exact lower bound:

```math
C_3 = \sqrt{\frac{28}{27}} \approx 1.01835015.
```

**Main results:**

- **Exact order-three constant:** For all $3 \times 3$ complex normal matrices $A, B$, $d_\infty(A, B) \le \sqrt{28/27}\,\Vert A - B \Vert$.
- **Complete rigidity classification (§5-§6):** Every extremal $3 \times 3$ pair with $d_\infty(A, B) > 0$ is equivalent to the explicit attaining pair $A = \Lambda, B = -O \Lambda O^T$ (with squared singular values of $A - B$ equal to $27/28, 27/28, 1/7$) under simultaneous unitary similarity, a common nonconstant complex affine map of the eigenvalues, and possibly simultaneous complex conjugation.
- **Arbitrary-dimension two-value Hall obstruction bound:** In every finite dimension, if a unit vector lies in both an $A$-spectral subspace supported on at most two eigenvalues and a $B$-spectral subspace supported on at most two eigenvalues separated by at least $\delta$, then $\delta \le \sqrt{28/27}\,\Vert A - B \Vert$.

The proof combines two simultaneous constraints on the real overlap $X = \operatorname{Re}(F^* G)$ (the operator norm of $C_{ij} = X_{ij}(\alpha_i - \beta_j)$ and the symmetric energy $\tfrac12(\Vert E \xi \Vert^2 + \Vert E^* \xi \Vert^2)$), a planar-geometry determinant inequality, Cauchy-Schwarz plus three-factor Holder bounds, and an exact cubic discriminant factorization over $\mathbb{Q}$ with unique root $(s, U) = (3/4, 1/2)$.

- [Full proof and rigidity classification](PROOF.md)
- Exact checks: run `bash replay.sh` to verify `SHA256SUMS` and compare `python3 -IB verify.py` byte-for-byte against `verified.txt` (exact rational polynomial identities, degree-16 discriminant, all six matchings, Gram characteristic polynomial in $\mathbb{Q}(\sqrt{2}, \sqrt{5}, i\sqrt{3})$, and singular-vector completion equations; refuses `-O` and `-OO`).

Scope and limits: the unrestricted dimension-independent constant $C_{\rm normal}$ remains open. The checker verifies all algebraic identities exactly, while the analytic inequality steps rest on the written proof.
