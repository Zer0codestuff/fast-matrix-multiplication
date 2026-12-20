# Exact projected two-row Koszul bound and extremal Gale moment support

This strengthens the filtered F378 chart, not the global rank number for
6×2×8. Scalar/Gale use here is over Q; the standalone tensor lemma is
characteristic zero.

**Projected two-row lemma.** Let Q be any linear map on k²⊗k^m, of rank r.
The bilinear map (X,Y) ↦ Q(XY) for X of size 2×2 and Y of size 2×m has
tensor rank at least ceil(3r/2). Restrict X to the 3-dimensional span of
I,E₁₂,E₂₁. The p=1 Koszul map of the unprojected restricted tensor is
square of order 6m; up to row signs and order its blocks are
  [−M₁ M₀ 0; −M₂ 0 M₀; 0 −M₂ M₁],
where M₀=I, M₁=E₁₂⊗I_m and M₂=E₂₁⊗I_m. Elimination of M₀ leaves
[M₁,M₂]=diag(I_m,−I_m), invertible. Projecting output by Q composes this
invertible map with three copies of Q, so the Koszul rank is exactly 3r.
A scalar product contributes at most 2 to this Koszul rank. This bound
does not lose 3δ terms as the commutator argument in F378 does when Q
loses δ output dimensions.

## General extremal Gale consequence

Given an exact rational ⟨n,2,m⟩ decomposition let s be the dimension of
the generic active evaluation ray span (notation F377). Suppose s=2k
and the generic scalar Hessian rank is ≤k. The primary Gale bound of
Cattani–Dickenstein, Prop. 4.17, and the flag lower in F378 force Gale
maximal-defect equality, hence a direct-sum partition of active rays
into k balanced 2-planes. As in F378, generic covector/right-input
balance extends identically in t, so each active block contributes
I₂⊗S_i, left-supported on one of k complementary 2-planes. Inactive
blocks contribute I₂⊗S, at cost ≥2 rank S. Their identity support
includes all (n−2k)m coordinates complementary to active planes.

Write rank S=(n−s)m+e, and let δ_i=2m−rank S_i. On the selected
physical left row splitting, each ker S_i contributes an extra
independent subspace on which S is identity, hence Σδ_i≤e. The
projected two-row lemma gives active cost at least
  Σ ceil(3(2m−δ_i)/2) ≥ (3/2)(s m−e).
Therefore the full term count satisfies
  R ≥ (2n−s/2)m + e/2 .
This only invokes additivity of the **counts in disjoint original term
subsets**, not tensor-rank additivity across an arbitrary decomposition.

At (6,2,8), scalar Hessian rank≤2 and s=4 now requires R≥80 (instead of
F378's 72 for this subcase). Scalar Hessian rank≤3 and s=6 requires
R≥72. The simple active-support argument gives R≥72 also at s≤3.
Thus a rational R≤71 algorithm whose generic scalar Hessian rank is ≤3
would require exactly rank3 with active support s=4 or s=5. The remaining
Gale profiles are not closed.
