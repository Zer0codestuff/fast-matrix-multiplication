# Conditional genus-one obstruction at scalar rank31 with ρ=4

This is a further branch exclusion, not a rank32 result. In D94's remaining ρ=4 case let u span the one-dimensional common kernel (viewed in J). Suppose A-coordinate support S of u is all 31 positions, dim C²=8, and the two independent quadrics through the distinct A-coordinate points cut out an **integral complete-intersection quartic curve** D in P³. Under these assumptions rank31 is impossible.

## Reduction to sections on the quartic

D94's cyclic 3-space shows dim(u C²+E)=5+3=8 (products u c_i c_j have quotient image exactly the 3-dimensional commuting space F₁(K_λ)). Hence E⊂u C² because dim(u C²)=8 on full support. After dividing the B code by u and compensating W on coordinates, E is a subspace of evaluated degree-two sections, and C·E (dimension 11 in the ρ4, rank31 case) consists of evaluated cubic sections. Choose the affine chart corresponding to the normalized constant A function. At least eleven coordinate points are distinct because C·E has dimension11 and its coordinates depend only on these points.

The integral quartic complete intersection has arithmetic genus one and trivial dualizing bundle by adjunction, so any line bundle of positive degree d has d sections by Riemann–Roch and duality. In particular C is the entire evaluated section space of O_D(1) (degree4), and the ambient evaluated cubic space has dimension at most 12. This reasoning also applies to an integral singular complete intersection, not just a smooth elliptic curve.

Choose two distinct smooth curve points P,Q away from the finite coordinate support. Choose independent hyperplane sections a₀,a₁ through their joining line, with the denominator a₀ avoiding every coordinate point (and with remaining intersections smooth). A line meeting the complete intersection in at least three points counted scheme-theoretically would lie in both defining quadrics, impossible for an integral quartic. Thus the pencil has exactly P,Q as base divisor, and t=a₁/a₀ has at most two poles counted with multiplicity, at a smooth divisor T. In particular t is a nonconstant rational function of degree at most two.

## A twisted Hankel-type relation

W is surjective, K=ker W has dimension11, and K=C·E because the off-color products vanish and have dimension11. The space K+tK is evaluated from sections of O_D(3)(T), degree at most14, so dim(K+tK)≤14. Thus its annihilator has dimension at least 31−14=17.

Let A_t be the physical A inputs a for which t C₀(a) is again in C. These contain the evaluated sections of O_D(1)(−T), dimension at least2. Define T_A:A_t→A by that shift; include B_t of dimension at least2 in the B inputs for which the second-color B₁ undergoes the same shift, since (after scaling) E contains C. Define T_B similarly. For λ annihilating K+tK the correct-color representations C₀(a)B₀(v), C₁(a)B₁(v) of the same output differ in K, as in D92. After multiplication by t, their λ-evaluations still agree. Therefore the output form h associated to λ satisfies
h(T_A a ⊗ v − a ⊗ T_B v)=0 for a∈A_t,v∈B_t.

These relations span at least four independent output tensors. In detail the displayed linear map on A_t⊗B_t is injective: if Y is in its kernel, view it as a map B_t^*→A_t. The first term has image T_A(im Y) (because the dual of the inclusion of B_t is surjective), and the second has image contained in im Y. Thus a nonzero Y would give a nonzero T_A-invariant subspace in A_t and an eigenvector over the algebraic closure. Such an eigenvector section would vanish on every coordinate point except on a single level set t=c of size at most two. There are at least eleven distinct coordinate points, but a nonzero hyperplane section vanishes at only four distinct curve points at most. Thus no eigenvector.

The 17-dimensional annihilator injects into a space of output forms of dimension at most 20−4=16, contradiction.

Remaining ρ4 possibilities include incomplete kernel support, a reducible or non-proper quadratic base locus, and dim C²=7 without a univariate structure. The argument does not assert that every remaining first-column projective support is an integral quartic.
