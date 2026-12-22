# F590. Exact weighted local optimum for arbitrary dyadic stencils of the natural mask

**Verified candidate theorem, stronger scope than F589's upper rule restriction.** The exponent log₂(4+√6) for the physically masked MM family of F589 is optimal even if at each dyadic node, after projecting its 2×2-by-2×2 local block tensor to the actually allowed top positions, one can pick **any finite exact bilinear decomposition of that masked local tensor** over Q. Parent terms still use ordinary linear block factors, with child masks the exact union of their inherited regular suffix support, and calls paid separately. No bound on a local decomposition's length or requirement that it comes from full Strassen. This still does not rule out algorithms using deeper/larger stencils, other shape partitions, or sharing/recompression across different recursive nodes. F589 gives the independent matched separation against all depth-blind full-rank7 gauges or classical schedules.

## 1. Weighted local certificate

Keep F589's marker coordinates A00, B10, C11 in trace convention. Each phase q is a subset of active forbidden top coordinates (previous bit remembered); all eight phase types are allowed in this theorem even though the optimal displayed policy reaches only four. Any local rank-one summand with nonempty projected factors determines a subset f disjoint from q of *new* markers: its corresponding factor is supported on just that marker coordinate. It calls a child of phase f after union of the exact suffix masks. This remains true for arbitrary coefficients of an arbitrary local decomposition. Distinct supported top blocks at a given suffix position use independent original entries (different prefix bits), so their linear combination has exactly the union support on generic inputs, and different suffix positions depend on disjoint variables. This argument propagates down a fixed branch in each leg: concatenated prefixes do not coincide. Thus the union is not just a loose bounding mask for a single child under the fixed synchronized most-significant-bit block partition. If terms have a zero projected top factor, discard them outright; only nonzero terms are priced.

Let u=√6, lambda=4+u, and give phase f the positive weight depending only on its number of marked legs:

    w_empty=1,
    w_one=u/3,
    w_two=2/5+u/15,
    w_three=4/5−u/5.

The certificate is: every exact local decomposition of the masked tensor at phase q has sum of its children's weights ≥lambda w_q. The F589 adaptive policy attains equality on all phases it reaches. Induction therefore gives the asserted exact exponent even if a different local decomposition is chosen at every node and even if it is chosen based on hidden history in addition to the support phase; nothing in the lower certificate assumes finite palettes.

Projection rank budgets: for each T disjoint from q, further erase exactly the markers in T. A term with f intersect T vanishes, and all other terms survive (in each erased leg there was some nonmarker coefficient). Thus if n_f is the child-flag histogram,

    sum_{f disjoint T} n_f ≥ R(q union T).

The ordinary rank of these local further-projected tensors depends only on the number of removed markers and is exactly 7,6,4,2 respectively. See §2. These inequalities are necessary regardless of coefficients on the other positions.

Exact finite elimination: enumerate all these histogram inequalities for sum_f n_f w_f < lambda w_q in Q(√6). Each n_f can be capped at R(q) for this search: truncating a larger count to R(q) preserves all inequalities (any inequality containing it has right-hand side at most R(q)) and only drops weight. Every surviving strict histogram below has maximum count strictly less than its cap, so no uncapped strict histogram can evade the list. The residual candidates up to marker symmetry are only:

- q empty: length **seven**; either 6 empty flags + 1 triple flag, or 5 empty flags + 1 single and 1 disjoint double flag. Each uses a double/triple flag. De Groote's complete full rank-seven gauge atlas in F589 proves that *no* such root term appears in any rank-seven decomposition: the symbolic 1,196 support patterns all give only empty or single flags. This also takes care of every rank≥8 root stencil, since none of that length meets the histogram budget below the target.
- q one marker: length **six** and exactly either 4 empty flags + 2 double flags, or 3 empty flags + 1 each of the two single flags and 1 double flag. In the first type the two terms are proportional in both marked legs; combine their third factors, reducing to at most 5 terms, impossible. The second type is excluded algebraically in §3.
- q two or three markers: no strict histogram remains at all.

Replay F590_verify_weighted_mask_certificate.py enumerates the histogram branches with exact signs, verifies the root atlas excludes every multi-flag term, and checks the auxiliary double-mask projections and determinant support calculation.

## 2. Rank budgets 7/6/4/2

**Symmetry.** The three pair markers A00, B10, C11, viewed as marked edges of the factor triangle, use opposite bits at each common physical axis between its two incident marked edges. Permuting the three axes induces a leg permutation with appropriate transpose; at each axis choose a bit flip matching one incidence's required bit, which automatically matches the opposite incidence. Thus the group can arbitrarily permute markers preserving the trace support/canonical masked problem. It suffices to treat one representative for each number masked.

**Zero erasures.** Ordinary exact rank-seven of the full 2×2 tensor and its classification are as F589 (de Groote).

**One erased entry, rank six.** By symmetry of the full tensor place the zero in one off-diagonal position of the A input. Its slice algebra is 2×2 upper triangular matrices acting on two columns. In a suitable basis it is the subspace generated by I, P=diag(I₂,0), and N=[[0,I₂],[0,0]], so [P,N]=N has rank 2, image top plane, and row space bottom covectors.

Suppose it has a decomposition of length r≤5. Over the infinite field Q take one generic invertible A slice with every active decomposed coefficient nonzero; such a slice exists since invertibility is a nonempty Zariski open, and nonzero linear forms each exclude a proper hyperplane. Normalize that slice to identity by right composition of its inverse; the triangular algebra is unchanged. Absorb the slice coefficients in the factors. Thus all slices have form U D V with diagonal D of size r and UV=I₄. Necessarily r≥4. If r=4 then similarity makes every slice commute, contradiction. If r=5, split coefficient space into image V plus the 1-dimensional kernel of U. The two diagonal matrices for P,N are commuting, and in this new basis have blocks

    D_P = [[P, x], [r₀, eta]],     D_N = [[N, y], [s₀, theta]].

Top-left commutation yields N=y r₀−x s₀. Since N has rank 2, x,y are linearly independent spanning its top-plane image, and r₀,s₀ independent spanning its bottom-covector row space. Top-right commutation is y(1−eta)+x theta=0 (P y=y, N x=0), so eta=1 and theta=0. Bottom-left commutation is r₀ N+eta s₀−s₀ P−theta r₀=s₀, since bottom covectors annihilate the top plane. This is nonzero, a contradiction. Six ordinary scalar monomials remain and give rank ≤6. This also proves rank six when the projected leg is B or the output by rotating and transposing the trace representation.

**Two erased entries, rank four.** For example erase B10 and C11, retaining ordered live scalar monomials indexed (A,B,C) by (0,0,0), (0,1,2), (1,3,2), (2,0,1) in row-major trace coordinate order. Each mode is concise of dimension 3 (its active variables have pairwise disjoint nonzero paired support), but every slice in the A mode is singular as a 3×3 B/C matrix: the B1 and B3 rows can only have a coefficient in C column 2. A concise rank-three 3×3×3 tensor must have a slice invertible, by choosing a covector nonzero on each basis element of its rank-three decomposition, contradiction. Four ordinary monomials suffice. Symmetry gives every double erasure. **Three** erasures leave the two complementary no-marker triples, a rank-two diagonal restriction.

## 3. The last exceptional rank-six histogram is impossible

By marker symmetry, work with C11 missing and the remaining possible new markers A00=a and B10=g. Write

    A=[[a,b],[c,d]], B=[[e,f],[g,h]],
    x=C00, y=C01, z=C10 (output-adjoint labels).

The retained scalar tensor is a e x + b g x + a f y + b h y + c e z + d g z. The exceptional histogram would leave a residual R of rank at most three after subtracting one A-marked product a·X (X rank one in B,C), one B-marked product g·Y (Y rank one in A,C), and one double-marked product ag·Z (Z a C form).

Since rank R≤3, its A-flattening has a kernel. Contract a nonzero kernel covector l on A and erase g on B. The equation for R implies

    l_a e x + l_a f y + l_b h y + l_c e z = l_a X projected without g.

If l_a≠0 the left has rank two on B,C: e and (f+(l_b/l_a)h) are independent and so are (x+(l_c/l_a)z) and y. But the right is rank at most one. Hence l_a=0, then l_b=l_c=0. The only possible A-kernel is the d coordinate; since a kernel exists, contracting R there forces the C-direction of Y to be z, with its d coefficient normalized to 1 after choosing that C scale. Thus R is concise in A variables a,b,c. Next contract a B-kernel covector k and erase a on A. If k_g≠0, the b x term survives and cannot equal a multiple of Y, whose C factor is z. Thus k_g=0, then k_e=k_h=0. The only B-kernel is f, forcing X's C-direction to be y with normalized f coefficient 1. R is concise in B variables e,g,h.

In those A/B orders, the general C slice of R has the form

    [[x-A*y,     -R_x*x-R_y*y-R_z*z,    -B*y],
     [0,          x-C*z,                 y],
     [z,         -D*z,                   0]]

for some rational scalars. Its determinant is divisible by yz; at y=z=0, the x-slice has rank 2 (top-left 2×2 minor x²). If rank R≤3 and both A/B supports are concise of dimension 3, the A and B factors in its rank-three decomposition are bases. Its slice determinant is then a nonzero scalar times the product of its three nonzero linear C forms, whether or not C is concise. Since y and z divide it, at least two of those linear forms vanish at y=z=0, where the slice must have rank at most 1. Contradiction. An identically zero determinant would independently contradict the product of three nonzero forms.

This excludes the only remaining locally cheaper histogram. No Gröbner computation or numerical rank test is required. The proof uses the actual marker tensor entries; sharing across recursive calls, changing the primitive dyadic scale, or erasing an arbitrary extra lower-level linear relation between child products might change the model, and is not ruled out.
