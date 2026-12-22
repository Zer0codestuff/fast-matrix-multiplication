# D794 — Strassen powers minimize all Schatten power costs on their entire physical gauge orbit

Let (D_*) be the equilateral exact rank-seven Strassen formula in ordinary cyclic trace order over R or C (the common-coordinate gauge of D786). Its Kronecker power (D_*^{\otimes L}), (N=2^L), has (7^L) displayed rank-one atoms for (N×N) multiplication. Let ((G_0,G_1,G_2)∈GL_N(K)^3) act on its physical matrices by (A↦G_0 A G_1^{-1}, B↦G_1 B G_2^{-1}, C↦G_2 C G_0^{-1}). The matrices (G_j) are **arbitrary**, not required to be Kronecker products, and can mix all index digits. For any Schatten parameter (1≤p≤∞) and power (κ>0), define
```
Φ_(p,κ) = Σ_atoms (||A||_{S_p} ||B||_{S_p} ||C||_{S_p})^κ.
```
**Exact global minimum on this orbit** is
```
( 2^(3κ/p) + 6·(8/(3√3))^κ )^L .
```
The gauge attains it iff each (G_j) is a scalar times orthogonal (R) or unitary (C); the orthogonal/unitary may itself be entangling. This is an orbit theorem, not an optimality statement among *all* larger matrix-multiplication decompositions, not even among all rank-(7^L) decompositions; arbitrary rank-49 formulas need not belong to this particular gauge orbit.

For (p=2,κ=2) it gives ((200/9)^L) on the *entire* physical gauge orbit. The explicit relevant prior control is [Xie et al., arXiv:2609.26077v1, §3.2](https://arxiv.org/html/2609.26077v1#S3.SS2): their proved repeated base optimum statement expressly restricts the Kronecker composition to the image of the product of the base sandwich groups, rather than the full (GL_{2^L}(R)^3). Their (L=1) full-class Frobenius Γ and Φ results remain prior art; D794 crosses that explicit subgroup boundary, still not a full larger-format class theorem. Their geodesic convexity argument on the small orbit is acknowledged. General tensor scaling / moment calculus is established machinery, not claimed novel.

## 1. Convexity on arbitrary physical polar paths

Take any gauge, discard the left unitary/orthogonal factors in its polar decomposition since they multiply the physical coefficients by unitary matrices on the two sides. Write the remainder (G_j=e^{H_j}), Hermitian/symmetric (H_j). For any physical factor (M), the map (t↦\log\|e^{tH} M e^{-tK}\|_{S_p}) is convex. Indeed, apply the scalar Hadamard three-lines theorem to each unit dual functional of the analytic strip family (F(z)=e^{zH} M e^{-zK}). On each vertical line the matrix is its value at the real coordinate with left/right unitary factors (e^{iyH},e^{-iyK}), so all dual evaluations are bounded by the same norm there. Taking the supremum of the interpolated dual bounds proves the claim on any finite subinterval. This applies to every p in [1,∞], also when the underlying physical matrices (M,H,K) are real by embedding in the complex norm space. Thus each atom objective on the path is positive log-convex (hence convex), and their sum convex globally on that path. No geodesic claim for the **entrywise** output mass of D789 is made.

## 2. Moment equality survives entangling directions

In the balanced base formula the special physical atom is (I⊗I⊗I), and the other six atoms have all three physical factors of rank one. On each physical axis, the six outgoing column rays are the same three equilateral real directions twice each; the six incoming right-space rays are their 90-degree rotations twice each. Thus the sum of normalized outgoing rank-one projectors and the sum of normalized incoming ones are both (3I_2). For the special digit alone these projectors are (I_2/2) on both sides. These statements can be checked directly from the three histograms in D786. They hold for Hermitian projectors too since the base formula is real.

For each Kronecker atom, label its **digit mask** of special versus rank-one digits. In each mode that physical factor is a scalar times a partial isometry: all its nonzero singular values equal. Its input and output support projectors divided by its rank are tensor products of the corresponding normalized support projectors for all digits. Sum over the atom indices of a fixed mask. The sums factor into one-digit sums, so for each physical axis j the outgoing normalized projector sum is equal to the incoming normalized projector sum (indeed both are scalar multiples of (I_N)). This equality of entire physical matrices certifies zero gradient against arbitrary Hermitian (H_j), including arbitrary off-diagonal entries mixing digits, not just against Kronecker-sum directions. Each atom's ((\prod\|M_j\|_{S_p})^κ) weight is constant on a given mask, so inserting the objective weights preserves the equality.

For completeness, for finite p the derivative at 0 of (log\|e^{tH} M e^{-tK}\|_{S_p}) at such a partial isometry is
```
tr(H P_col)/rank(M) − tr(K P_row)/rank(M).
```
To justify differentiability even for p=1, rank is fixed along this path: the zero singular values stay zero, the positive cluster stays separated, and the sum of its p-th powers is differentiable. At t=0 all positive squared eigenvalues of (M^*M) coincide. The sum of their derivatives is the trace of the first derivative of (M(t)^*M(t)) on that support (by a spectral projector; repeated individual eigenvalues need not be differentiated), giving exactly the formula. Thus the mask moment equality proves zero directional derivative of the full objective for all H, K at t=0 and every finite p, κ>0. Convexity on the full polar path gives the minimum at t=0. For p=∞ take (p→∞) in the inequality for every fixed gauge; all finite atom sums and the base value converge.

At the base, the special digit weight is (2^{3/p}), every rank-one digit weight is ((2/\sqrt3)^3=8/(3\sqrt3)), and norms are multiplicative under Kronecker product. The displayed value follows for every L.

## 3. Strictness outside scalar-unitary gauges, including p=∞

If the sum reaches another minimum at the end of one polar path, convexity and the global lower bound force the sum constant on [0,1]. Every individual atom objective is then affine there (sum of convex functions is constant ⇒ no positive Jensen defect for any summand); its positivity and log-convexity force that affine function to be constant. Consequently each physical factor's log norm in each atom is affine, being part of a sum of three convex log norms constant on the path.

Now keep only atoms with **rank-one digits at every site**, so all three physical matrices are rank one, independently of p. For a rank-one (xy^*) along an arbitrary Hermitian path, the log norm is
(log\|e^{tH}x\|+log\|e^{-tK}y\|). The two terms are convex log-sums of positive exponentials, and each must be affine. For the left term this happens iff the vector lies in a single eigenspace of H. Across the all-rank-one atoms, the outgoing rays on each physical axis range over all (3^L) products of the three base equilateral directions; this follows because each base outgoing direction is among the six atoms, independently per digit. They span (K^N) and are pairwise nonorthogonal (nonzero product of base inner products). Eigenspaces of a Hermitian matrix for different eigenvalues are orthogonal; hence these rays all lie in the same eigenspace and (H_j) is scalar. Conversely, scalar gauges telescope within each atom product and orthogonal/unitary multipliers preserve the norms. This argument also applies at p=∞ and does not assume differentiability at an operator-norm equality.

## Exact independent replay

`verify_D794_entangled_gauge_moment.py` SHA `d1372cab25cd474ee40061005f1c92df3e80f013849350de4ed6111ed405c653`; JSON SHA `bfac83516afb626406e6a4fafe34dc735cca54c07f86546f44a4ecfcc9c386ed`. The rank-49 replay checks all 24 mode/side/mask projector identities in Q(√3), all 81 pairs of nine outgoing tensor-product rays, and all 4,096 Brent equations after acting by ((I+E_{0,3},I,I)). The first shear is genuinely non-Kronecker: it maps the decomposable (e_1⊗e_1) to (e_1⊗e_1+e_0⊗e_0). The exact (p=2,κ=2) value rises from (40000/81) to (61508/81) under this shear. The proof, not sampling, establishes the inequality for arbitrary gauges. As in D786, these values are coefficient proxies, not observed numerical errors. No publication.
