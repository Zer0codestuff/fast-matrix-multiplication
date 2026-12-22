# D797 — Exact second-order null cone and no cubic descent for Strassen² coefficient Φ

**Result.** At the balanced 49-product Strassen-square decomposition, every real (C³) arc of the exact 4×4 Brent variety either increases the second-moment coefficient functional (Phi=\sum\|A_t\|_F²\|B_t\|_F²\|C_t\|_F²) at quadratic order or has zero second and third Taylor coefficients. This goes beyond the full physical gauge orbit and the D796 nonnegative Hessian. It does **not** preclude a quartic or higher descent, prove local minimality, or bound all rank-49 formulas. The second-order-extendable null velocities have an explicit union-of-linear-subspaces description, and every such velocity occurs on an exact constant-Φ rational arc. Distinguish the all-Brent ambient tangent, the Hessian nullspace and its second-order-extendable subset.

## 1. Coordinates on the Hessian nullspace modulo symmetries

Use the original integer single-digit Strassen table, pulling the balanced Frobenius metric back by P as usual. Take any one nonzero S-skew generator H of the balanced orthogonal group on one original physical index, e.g. (left[\begin{smallmatrix}-1&-2\\2&1\end{smallmatrix}\right]) for (S) proportional to (left[\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right]). For each physical edge (a∈\{0,1,2\}) and native one-digit term (i∈\{0,1,...,6\}), let (Delta_{a,i}) be the ambient derivative tensor of moving that particular atom by the skew gauge on edge a, with the opposite-signed changes on its two adjacent matrices. Then (sum_iDelta_{a,i}=0) for each a; furthermore (sum_aDelta_{a,0}=0) since term 0 consists of identity matrices. Null tangent coordinates by D796 are global orthogonal (dim 18), and independent inner-fiber and outer-fiber orthogonal controls (dim 18 each after removing the global uniform controls). Layer scalings are factored out throughout. Remove global rotations/term scales by composing with exactly objective-preserving global arcs, then write the two arrays
```
φ[a,i] = inner edge a rotation controlled by outer i,
ψ[b,j] = outer edge b rotation controlled by inner j,
where i,j=1,...,6 and control for the special label 0 is fixed to zero.
```
Every direction under discussion is represented uniquely this way. The physically global orthogonal directions removed here include arbitrary entangling 4×4 orthogonal matrices, not just products of the two one-digit rotations.

## 2. Exact obstruction as reshuffled outer product

To test the second-order lift of a velocity, put both sets of gauges on the desired individual factor matrices of the product tape. For term (i,j), use the φ-gauged inner (j)-th factors and the ψ-gauged outer (i)-th factors, forming the physical Kronecker factor at each of its three modes. This reference factor curve has the correct first derivative and all its norms remain fixed; it may fail to be an exact Brent solution at the mixed second order. The pure terms in each hierarchy preserve the identity by their own existing exact curves. The remaining cross term, with digit order outer then inner, is therefore
```
Z = Σ_{a,b,i,j} φ[a,i] ψ[b,j] · Δ_(b,i)⊗Δ_(a,j).
```
A different second-order factor correction changes Z only by an element of the full Brent Jacobian image. Consequently the original velocity lifts through order two iff Z lies in that image.

Exact computation with the D795 base membership-mask basis gives two key dimensions:
1. The map (D:\mathbb R^{3×6}→E, (x_{a,i})↦\sum x_{a,i}\Delta_{a,i}) has rank 17 and kernel (\mathbb R(e⊗f)), where (e=(1,1,1)), (f=(1,...,1)) of length six. The right null vector also follows from the sum identities above and its uniqueness follows from exact rank 17.
2. On (operatorname{im}D⊗operatorname{im}D) the projection to the quotient by the rank-49 Jacobian image is **injective**. The map of all (18×18=324) independent coefficient control-pairs has rank 289 in that quotient, which equals (17²), hence no further collapse. To compute it, change coordinates in each base E to the 64-dimensional basis from D795, then keep exactly the pair-tags whose membership sets have empty intersection (1995 rows). These are the coordinates missing from the Jacobian image. The replay uses exact FLINT rational rank; it also independently checks rank 36 in each of the nine fixed edge-pair column blocks.

Thus second-order extendability is equivalent to the vanishing of the image of the reshuffle ([psi(b,j)phi(a,i)]_{(b,i),(a,j)}) under (D⊗D). It is important that indices i and j cross the hierarchy this way, instead of treating Z as (D(\phi)⊗D(\psi)).

## 3. Complete compatibility and exact constant-cost realization

Choose complementary subspaces (V') to (mathbb R e) in (mathbb R^3), (W') to (mathbb R f) in (mathbb R^6). Decompose each array into four blocks by which of these distinguished factors or complements its coordinates use, with notation (phi_{00},phi_{01},phi_{10},phi_{11}) (0 means distinguished line, 1 complement), and likewise ψ. Under the reshuffle, a pair of components of φ and ψ lands in its own respective direct summand, with pair tags (row-class of ψ, column-class of φ) and (row-class of φ, column-class of ψ). Distinct four-class patterns cannot cancel. The only killed pattern for either factor of D is tag (0,0). Therefore:
- If one array is zero, the other is free.
- If both are nonzero, both 11 blocks vanish, at least one of the two 01 blocks is zero, and at least one of the two 10 blocks is zero.
These conditions are necessary and sufficient. They follow by listing whether (a-class,i-class) and (b-class,j-class) can each be nonzero without either crossed pair being 00; the 00 components otherwise impose no restrictions beyond the absence of 11. In particular with both arrays nonzero they form the union of four linear cases, up to swapping φ and ψ:
```
φ∈e⊗W,                 ψ∈V⊗f;
φ∈e⊗W + V⊗f,           ψ∈ℝ(e⊗f),
where V=ℝ³ and W=ℝ⁶.
```

All these directions integrate with **exact constant Φ**, not merely as formal second jets. The ingredients are exact conditional Cayley rotations (rational in t over the base field) and disjoint term support:
- The e direction is a common conjugation on the three physical factors of the active one-digit formula, which fixes its identity atom *literally*. Thus an e⊗W inner control acts only on terms with inner label (j≠0); the analog outer control acts only on terms with outer label (i≠0).
- A V⊗f control can instead be effected only on the other digit's special label fiber, modulo one global orthogonal rotation on that digit: replacing the equal controls on i=1,…,6 with the negative control on i=0 subtracts the same rotation on all seven fibers, and the difference is a global gauge. The net derivative is restored by composing with that global exact objective-preserving rotation.
- In the first mixed case, the support of φ has (j≠0) and ψ can be supported at (j=0). In the second mixed case choose ψ supported at (j=0,i≠0) (special fiber plus common conjugation). Realize φ by common conjugations having (j≠0) support and/or special-fiber rotations with (i=0) support. Those are disjoint from ψ. Within either pure hierarchy, any number of independent fiber gauges preserve exactness and every atom norm; superposition of disjoint changes from the two hierarchies preserves the tensor since each total fiber change separately sums to zero. This also covers zero/single-hierarchy cases. Apply the previously removed global/layer symmetries at the end if needed.

These arcs constant in Φ need not exhaust all exact arcs with the same leading velocity. They supply comparison arcs for the next argument.

## 4. Cubic coefficient of any exact arc

Use the rational Lagrangian (mathcal L) of D796, stationary in ambient entries, and let Q denote its quadratic form (bilinear polarization also denoted Q). Write an exact (C³) arc (z(t)=z_0+t v+t² a+O(t³)). If v is not in the normalized Hessian radical, D796 gives positive quadratic coefficient. Otherwise an exact constant-Φ curve with the same first derivative exists by §3; let its second-order coefficient be (	ilde a). Both curves satisfy the same exact Brent equations through second order, hence (J(a-	ilde a)=0). The difference of their cubic coefficients of (mathcal L) is (2Q(v,a-	ilde a)) (the pure cubic (v)-term cancels, and the ambient gradient is zero). It is zero because v is in the radical *against the entire tangent*, including layer scales. Along feasible curves (mathcal L-Phi) is constant. The comparison curve has zero cubic coefficient, hence so does the original. The statement even includes v=0 but says nothing about its first nonzero higher-order jet.

## Provenance and reproducibility

Depends on D795's Boolean basis and D796's rational inertia. Prior publications cited there study numerical Brent Jacobian ranks and isotropy charts, but those facts alone do not describe the second-order obstruction or this proxy's cubic behavior. No all-format global optimality priority claim. Replay `verify_D797_mixed_orthogonal_second_order_obstruction.py` SHA `89d92d9e7487e703b0270b75af113eb11bc557a6eaf76c0338e6f6e078d683e7`; JSON SHA `66ef236ea83ee6460ef3bfc3dfa098bae8116c65094999756644eca5da2b1484`. Nonzero ranks are exact rationals, with no numerical tolerance.
