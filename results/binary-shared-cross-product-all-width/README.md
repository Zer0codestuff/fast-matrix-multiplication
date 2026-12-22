# Sharing a vector never saves binary cross-product multiplications

Let T_m(u,X)=u×X on m independent three-vector columns, with the same u∈F2³. The unrestricted exact native bilinear rank is

    R_F2(T_m) = 5m     for every m≥0.

More generally, remove any l_B linear directions from the second input and quotient by any l_C directions in the output, independently. The clipped tensor has rank at least

    5m−2(l_B+l_C).

The proof is analytic at all sizes. Arbitrary mixing within either carrier is allowed. Separate rank-five copies give the sharp full upper. The published rational triple tape instead gives at most 14⌊m/3⌋+5(m mod 3), so the binary–rational gap is at least ⌊m/3⌋. This is a fixed structured matrix-space action, not an ordinary unrestricted square multiplication record.

## 1. Binary moments, clean wires, and a cost-seven paired peel

Write E=F2³ for the physical space and W=F2^m for the wire space. Use the same wire basis for input and output, so the trace pairing in the trilinear form is the sum of det(u,x_i,z_i). An input deletion is a subspace L_B⊂E*⊗W* whose common kernel is the retained input. An output deletion is a subspace L_C⊂E⊗W quotiented out. Their dimensions are l_B,l_C, with l=l_B+l_C. Their wire supports S_B,S_C are the spans of their three collections of coordinate slices in W* and W; put h_B=dim S_B,h_C=dim S_C.

Any native bilinear decomposition groups into seven aggregate matrices G_a indexed by a∈E\{0}. Sum of their matrix ranks is at most the formula rank. On these seven points the seven positive squarefree moments of degrees at most three are independent, by ordering nonempty supports by inclusion. The six quadratic moments (degrees one and two, since evaluating squares gives linear moments) thus have sole constant-vector relation; all six have even total evaluation. Moreover Σ_a a⊗a⊗a=det, because repeated physical indices have even count, and three distinct indices occur once. So a group row or column on a carrier physically aligned with a has coefficient of the form H⊗a plus one constant, with H its target wire block. A group between two aligned carrier banks has scalar block exactly H, independently of a. These statements follow by comparing the quadratic or cubic coordinate moments, also when the other carrier is a projection.

For the projected first-leg Koszul F, the exact clean-wire ledger is as follows. In each intact wire before projections F maps Y to tr(Y)I+Yᵗ, with rank eight, scalar kernel and trace-zero image. Restrict its domain by the deleted input covectors: domain dimension drops 3l_B, and exactly h_B of the scalar kernel dimensions are lost. Indeed a scalar wire kernel survives if its wire vector annihilates all three coordinate-wire slices of L_B. Quotient its output by E⊗L_C. Its intersection with the trace-zero image has dimension at most 3l_C−h_C, since the wire trace of this erased space has rank h_C. Thus the projected Koszul rank f satisfies

    f ≥ 8m−3l+h_B+h_C.

Factor the sum of r gates' Koszul matrices through 2r intermediates, two per term. The row and column ranks of the two factors are f+δ_B and f+δ_C; by Sylvester δ_B+δ_C≤2r−f. On the projected output ambient space, the wire trace is well-defined modulo S_C. It kills im F, so its rank on the factor's column space is at most δ_C. The annihilator of that image gives a space B⊂W* of clean output tests, dimension β≥m−h_C−δ_C, with B⊂S_C⊥. In each term with first vector a, the physical output along every clean test is proportional to a: the wedge columns have physical side a⊥, and their pairing by wire trace forces this conclusion. Transpose the same argument to get a clean input space A⊂S_B⊥⊂W of dimension α≥m−h_B−δ_B. In particular

    t=α+β ≥ 10m−3l−2r.                                (1)

If A and B pair nontrivially, choose v∈A and η∈B with η(v)=1. Decompose W=span(v)⊕ker η. Both masks lie wholly on the complement, so the chosen wire is intact and clean on both sides. Compress that input/output physical line a in each group. Its scalar corner equals one in every G_a by the cubic moment test; both cross rectangles to the complementary carriers are constant in a by the quadratic test (zero target wire pairing). Exact Schur elimination of the unit corner reduces each group rank by one. The correction to the rest is independent of a, so vanishes in the tensor sum since Σ_a a=0. Thus the remaining clipped T_(m−1) with the same two mask dimensions has rank at most r−7. This holds regardless of overlaps among the remaining clean wires.

## 2. Affine clipped rectangle theorem

Let D be a binary d-space and L⊂E⊗D an l'-dimensional subspace. Given any constant linear map C into (E⊗D)/L, put M_a(x)=π(a⊗x)+Cx for each of the seven nonzero a, where π is the quotient. Then

    Σ_a rank M_a ≥ 6d−2l'.                            (2)

To prove this, put K_a=ker M_a and H=⊕_a K_a. On H define f((x_a))=Σ_a x_a∈D and g((x_a))=Σ_a a⊗x_a∈E⊗D. Choose a linear lift C̃ of C. Then g+C̃f takes values in L, so the rank of the joint (f,g) exceeds rank f by at most l'.

In H*, let U be the row space of f. Let the commuting projectors P_j on H* multiply the a-th component by a_j for j=1,2,3. We have U_0=U and U_1=U+Σ_j P_j U equal to the row spaces of f and (f,g). Write U_2 for the span of all degree≤2 products of the P_j applied to U. The seven squarefree polynomials of degree≤2 (including 1) span all functions on the seven points: the only nonzero multilinear function supported on the excluded zero point is the product ∏_j(1+x_j), which has degree three. Therefore the seven point projectors are allowed in U_2. Since U projects onto each K_a*, this gives U_2=H*.

The associated graded U_0 ⊕ U_1/U_0 ⊕ U_2/U_1, with higher graded pieces zero, is generated by degree zero under three commuting variables whose squares vanish. Indeed the variables are the degree-one actions of P_j, and P_j²=P_j falls one step down in the filtration. Hence it is a homogeneous quotient of a copy of the square-zero-variable algebra F2[x_1,x_2,x_3]/(x_1²,x_2²,x_3²) for each basis element of U_0. In this free graded module, use a monomial order given by the lexicographic exponent vector then the basis index. Any leading monomial of a homogeneous relation is still leading after multiplication by a missing variable: monomials already containing that variable vanish, while other terms preserve order among the survivors. Thus the standard monomials in each free copy form a downward-closed subset of the Boolean lattice on three elements. Their counts give each quotient dimension by Gaussian elimination degree by degree. On three elements a downward-closed subset has no more two-element than one-element subsets (with 0,1,2,3 singletons the respective maxima are 0,0,1,3 pairs). Summing over the free copies proves

    dim(U_2/U_1) ≤ dim(U_1/U_0) ≤ l'.

Consequently Σ_a dim K_a=dim H*≤d+2l', and subtracting from 7d proves (2). The bound remains valid for a coefficient injection D→D' in place of its identity: apply a wire left inverse to send D' to D, forwarding the deleted subspace to one of dimension at most l', and observe that this projection can only lower each rank. Transposition gives the corresponding rectangle with clean output instead of clean input.

## 3. Exact projection ledger and induction

Prove the claimed clipped bound by induction on m. The case m=0 is immediate. If A and B pair nontrivially, §1 reduces to m−1 wires at cost seven with the same l, proving at least 7+5(m−1)−2l. If they pair to zero and t=0, (1) gives r≥5m−3l/2≥5m−2l.

It remains that A and B are mutually annihilating and t>0. Choose W=A⊕D⊕W_0 so that B is the full wire dual of D, annihilating A and W_0. The input masks may involve D and W_0 only, and the output masks A and W_0 only. Set w=dim W_0=m−t. Let

    l_{w,B}=dim projection of L_B onto E*⊗W_0*,
    l_{w,C}=dim projection of L_C onto E⊗W_0,
    l_w=l_{w,B}+l_{w,C}.

The right unclean retained input space fits into an exact sequence with kernel I_0=(E⊗W_0)∩L_B⊥ (codimension l_{w,B} in E⊗W_0) and image in E⊗D of codimension l_B−l_{w,B}. The latter image is the annihilator of L_B∩(E*⊗D*): a linear equation on the D projection extends to a valid exact mask vanishing on W_0 precisely when it belongs to that intersection. Similarly, the left unclean output quotient maps onto O_0=(E⊗W_0)/(projected L_C) with kernel (E⊗A)/(L_C∩(E⊗A)), losing l_C−l_{w,C} directions in the A bank. These are exact kernel/image counts, so the old cut budget is split as l_w inherited and l−l_w charged to the cross banks, without double counting even for coupled masks.

The clean-clean rectangle is zero in every group. Denote the other rectangles U_a (clean output × unclean input), V_a (unclean output × clean input), X_a (unclean × unclean). The restriction U_a to I_0 is constant of rank g_B. Its rank is g_B plus the rank of its induced map on the D input image, quotienting the clean output by that constant image. To see the remaining family explicitly, choose a fixed linear lift of the D input image to the retained right space; its W_0 component does not affect the target cross pairing to the clean D output, so only a constant changes when the lift is used. On transpose, the resulting target coefficient is the injection of the dual of the remaining clean output (β−g_B dimensions) into D*, tensored by a, projected by the l_B−l_{w,B} cross masks. Thus (2) gives

    Σ_a rank U_a ≥ 7g_B+6(β−g_B)−2(l_B−l_{w,B}).

Likewise V_a projected to O_0 is constant of rank g_C. On the kernel of this constant map its image lies in the displayed A quotient; the target coefficient is the injection of the remaining α−g_C clean input directions into A, tensored by a. A fixed splitting of the A quotient and O_0 does not change any a-dependent target there. Hence the transpose-position inequality gives Σ_a rank V_a≥7g_C+6(α−g_C)−2(l_C−l_{w,C}). Put g=g_B+g_C≤t. The total crossed cost is at least 6t+g−2(l−l_w).

For each group, quotient X_a's image by im V_a on domain ker U_a, and lift the resulting map to Z_a at its exact rank. Opposite block elimination with zero clean-clean corner gives

    rank G_a=rank U_a+rank V_a+rank Z_a,
    X_a=V_a P_a + Q_a U_a + Z_a.

For completeness, choose domain coordinates adapted to ker U_a and output coordinates adapted to im V_a; the two crossed blocks independently contribute their pivot ranks, and the remaining Schur quotient is precisely the indicated map. A lift via complements leaves a difference factoring through U_a or having image in im V_a, as displayed.

Now restrict the input to I_0 and then to the kernel of its constant U map; project output to O_0 and then quotient by the constant V image. The crossed corrections disappear term by term. The target there is the clipped T_w, with exactly l_w+g total masked directions. Therefore the sum of the Z ranks is at least 5w−2(l_w+g) by induction, since w=m−t<m. Adding costs gives

    r ≥ 6t+g−2(l−l_w)+5w−2(l_w+g)
      = 5m+t−g−2l
      ≥ 5m−2l.

This proves the full arbitrary projection theorem and exact binary additivity at l=0.

## 4. Replay and comparison

The verifier checks the affine-kernel filtration inequality on all 78,125 seven-tuples of subspaces of a binary two-space, exhaustively checks (2) for every two-dimensional-domain quotient of zero, one or two directions and every constant map, and verifies literal coefficients for the upper tape through nine columns. The analytic proofs above apply without any finite-size limitation. The upper tape is the ordinary characteristic-two five-product determinant identity, repeated independently.

Primary comparison: [Serafin, December 12 2026](https://lemmata.iol.berlin/batched-cross-product-rank/) leaves the characteristic-two pair open, and gives the odd-characteristic family lower and rational upper comparisons. [Khoruzhii–Gelß–Pokutta, ISSAC26](https://arxiv.org/abs/2511.10786) and [their reference repository](https://github.com/khoruzhii/flip-cpd) give the rational rank-fourteen triple relying on inverse two. [Krishna–Makam](https://arxiv.org/abs/1801.00496) gives one-column rank five over all fields. The [previous lower bound in this repository](https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/20526072a6e0b944893ab88b8218f7c54b84e7a3) gives binary lower 62m/13 and exact counts through four, not all-width additivity. A targeted arXiv, GitHub and 2025–26 preprint search found no earlier proof of binary all-width additivity. Scope here is the base field F2, not arbitrary fields of characteristic two.

Run `python3 -B verify.py` to reproduce the exact finite checks. The proof is not a finite search.
