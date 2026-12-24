# The adaptive rational approximation lower extends to every output norm

24 December 2026. Companion to [the adaptive Frobenius proof](FROBENIUS.md). This supplies a substantially stronger norm-uniform rank test, not a dimension-dependent norm comparison. All arithmetic and memory transfer conclusions of that proof hold when relative error is measured in ANY prescribed norm of the entire ambient output space, even a norm changing with the input dimensions and with no bound on its condition number. The aspect restriction k≥constant·min(m,l), arbitrary finite adaptive rational comparison trees, fixed positive pointwise success probability p, and uniform fidelity arbitrarily close to cancellation are unchanged. The norm is fixed for the problem size and does not depend on the input. All local reductions are unconditional; numerical exponent consequences use the same explicitly named late-2026 unrefereed exact spectral results. No claim concerns arbitrary discontinuous primitives, unbounded comparison trees, or thin-inner two-long-exterior shapes.

There are two new ingredients. A second radial limit makes the comparison leading values homogeneous, but their degrees need not be one. Normalize them by a shared homogeneous degree-one output component on a fixed sign region; this makes affine fibers combine into half-linear planes that are saturated by the branch. A common gauge changes a scalar Hessian by rank at most two plus a weighted sum of the actual unnormalized Hessians. Thus the original computation can still use the streamed scalarization with O(1) extra local words: it need not store or evaluate normalized comparison values after learning the gauge.

## 1. Two stabilized Laurent limits, including tests

Use the one-sided chart and seedwise finite path expansion from §§1–3 of the adaptive Frobenius proof. Crop the smaller exterior by a fixed factor if necessary, with active m×l output embedded as a coordinate subspace in the ambient output. Let K be the symmetric convex unit ball of the induced active norm. Instead of Gaussian Z take Z uniformly in K, independent of B₀,U₀. Probe

    (B,U=A_tail,C=AB)=(B₀,t U₀,t² s Z)

for positive parameters t and s along countable null sequences. For each fixed s>0 the probability of infinitely many successes along t is at least p; that event is measured over the same seed. The decreasing-union argument a second time gives probability at least p of infinitely many s with this property. Fubini over B₀,U₀,Z applies because tests, seeds and these countable events are measurable. No claim of independent successes at different scales is required.

For each fixed seed, first take t→0 in the chart with general C=t²D₀. As in the adaptive proof, signs of all visited nonidentically-zero comparisons stabilize according to their rational leading coefficients g_j(B,U,D₀), with fixed Laurent orders ν_j. A tie identically zero is fixed; a genuinely undefined branch or a path whose output t^-2 F diverges generically cannot contribute. For finite slope paths write G(B,U,D₀) for the limiting output map. Now substitute D₀=sZ and take s→0. For every nonidentically-zero first-stage g_j, write

    s^-d_j g_j(B,U,sZ) → h_j(B,U,Z),

where d_j is its generic integer Laurent order and h_j is rational, nonzero generically and homogeneous of degree d_j in Z. All signs stabilize again for s positive. The eventual path is decided by these same signs h_j of its own visited tests; generic exceptions are algebraic null sets for each seed's finite tree. The finite limit

    s^-1 G_π(B,U,sZ) → G_π^*(B,U,Z)

is rational homogeneous degree one. If it diverges or vanishes identically, the path cannot contribute infinitely-often success for 0≤ε<1 and Z≠0. Finite-dimensional norm equivalence is used here solely to rule out divergence at each fixed size, with no numerical comparison constants in any probability or rate inequality. Iterated infinite success therefore gives at least p mass on the stabilized sign pieces with

    ||G_π^*(Z)−Z|| ≤ ε ||Z||.

All charts and limits refer to actual reachable paths on generic regular bases. Exceptional zero sets can be discarded once seedwise by a finite union for the tree and a countable union for the sequences. Fix generic B₀,U₀ below and suppress them.

## 2. Homogenize tests and group whole radial classes

On any piece with nonzero G^* choose one of its nonidentically-zero components G^*_j0; discard its null zero set. Split its two sign regions, set g=±G^*_j0>0, and let

    	ilde h_j = g^(1−d_j) h_j,
    H̃ = (G^*, 	ilde h_1,…,	ilde h_b),
    Ψ̃=(H̃, DH̃^T λ)

for fixed generic dual λ. All H̃ coordinates are rational degree one on the half-region, and the signs of the normalized tests equal those of the original tests. The g coordinate is, up to sign, an existing coordinate of H̃. Let e=generic rank d_ZΨ̃. The affine-gradient-fiber calculation of the adaptive Frobenius proof applies unchanged to H̃.

We spell out the radial conditional law (the norm-uniform observation was developed jointly in the interactive rational communication proof). Write

    R=(H̃/g, DH̃^T λ).

Then (g,R) is an invertible recoding of Ψ̃, g has degree one, R degree zero. Because dg[Z]=g and dR[Z]=0, rank R=e−1 on the generic open. The smooth section g=1 is transverse to rays. Its (g,R)-fibers, on regular local charts and after rational extension, are entire affine planes of dimension h=D−e. A normalized plane does not pass through zero: otherwise its generic points and their doubles would both satisfy the rational identity g=1, impossible.

Write the normalized plane q(u)+N(u)v with q perpendicular to the plane directions, N orthonormal, and u an (e−1)-dimensional parameter. Let W(u)=span(q,N), of dimension h+1. The radial family fills the halfspace of W with positive q coefficient, except algebraic null sets. In coordinates

    Z=ρ q(u)+N(u)w,   ρ>0,

g(Z)=ρ and H̃(Z)=ρ H̃₀(u). Thus G^* is rank-one linear on that halfspace, and EVERY test sign is constant throughout it. Membership in the original branch and the gauge sign region is saturated by these entire radial classes. This is the crucial adaptivity guard, even when the branch is described by many tests of different homogeneity.

The distinct normalized planes cannot intersect at regular points of g=1 except to coincide (their tangent kernels agree), and distinct radial families likewise cannot meet at regular points after rescaling to g=1. Use countably many charts and a first-chart convention for planes, with Borel restrictions via the affine Grassmannian and the Lusin–Souslin theorem as in the affine-fiber proof. The ρ,w columns give the factor ||q||; the transverse derivative columns after projection perpendicular to W are those of ρ∂_u q+(∂_u N)w. The absolute determinant is a nonzero homogeneous polynomial |P_u(ρ,w)| of degree e−1. Conditional uniform K probability on that class is therefore uniform Lebesgue measure on the convex half-body

    K ∩ W ∩ {ρ>0}

tilted by the absolute value of this polynomial. The measure-zero regularity exceptions do not truncate the body, because the rational identities extend along the whole plane and all radial directions on the indicated side. If e=0, degree-one homogeneity would force G^*=0; such a piece was discarded.

Since the original eventual branch region and the chosen gauge sign are saturated, conditioning on them does not further truncate this half-body. The argument works with any number of disjoint regions, regardless of their Gaussian or convex-body probabilities.

## 3. Shape-free probability bound

For one radial class fix U=im N and let T>0 be the largest ρ on the compact symmetric K∩W. Convex combinations of a point with ρ=T and the central section K∩U show that the h-dimensional section at ρ∈[0,T] has volume at least (1−ρ/T)^h times the central section volume.

At fixed ρ, on the unit ball a successful point must lie in the translate of the ambient norm ball of radius ε around the fixed value ρ G₀^*. Its slice parallel to U has volume at most ε^h times the central section volume, by symmetry and Brunn–Minkowski, even if G₀^* has output coordinates outside the active subspace. Integrating gives unweighted successful fraction at most (h+1)ε^h. This argument uses the norm itself, no Euclidean distortion factor.

For uniform measure on a convex body, the polynomial norm comparison of [Carbery–Wright, Theorem 1](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/2001/0008/0003/MRL-2001-0008-0003-a001.pdf) gives ||P||₂/||P||₁≤C₀^q with universal C₀≥1 for a nonzero polynomial of degree at most q. To verify the degree dependence directly, apply their comparison to |P|^(1/q) at exponents 2q and q. With body dimension d, the 2q-th power of the displayed beta-factor ratio is

    binom(d+q,q)^2 / binom(d+2q,2q)
    = binom(2q,q) ∏_(i=1)^q (d+i)/(d+q+i) ≤4^q,

so that ratio is at most 2. Raising to q gives C₀^q; for q=0 the ratio is one. Cauchy–Schwarz bounds the weighted successful fraction by

    C₀^(e−1) sqrt((h+1) ε^h).

For 0<ε<1 put a=−log ε, c_ε=min(1/4,a/[16(1+log C₀)]). If e≤c_εD, the fraction is at most sqrt(D+1) exp(−aD/4). This bound holds conditionally on each saturated piece and each gauge sign; multiply by their actual probabilities and sum, with no factor for the number of paths. For ε=0 use any positive tolerance. Therefore for fixed p>0 and sufficiently large D some reachable piece has either DH̃ rank≥c_εD/2 or Hess_Z(λ·H̃) rank≥c_εD/2 at an appropriate generic regular base. This is the all-output-norm branch-saturated rank test.

## 4. Remove the common gauge from the rank witness

Let H=(G^*,h_1,…,h_b) be the actual two-stage leading readout vector. All its coordinates are computed as limits of the original path readouts, without normalization by g. For a test with a_j=1−d_j, at the selected point Z₀ with g>0,

    D(g^a_j h_j) = g^a_j Dh_j + a_j g^(a_j−1)h_j Dg.

Because g is an existing signed output coordinate, all rows of DH̃ lie in the row-span of DH. Thus its first rank alternative certifies DH rank at least as large. Moreover

    Hess(g^a_j h_j)
      = g^a_j Hess h_j + a_j g^(a_j−1) h_j Hess g
        + a_j g^(a_j−1) [Dg⊗Dh_j + Dh_j⊗Dg]
        + a_j(a_j−1)g^(a_j−2) h_j Dg⊗Dg.

For any fixed λ the sum of the last two types of terms has rank at most two: it is Dg⊗v+v⊗Dg for one vector v (absorb half the coefficient of Dg⊗Dg into v). The first two types constitute the Hessian at Z₀ of a constant linear combination of components of the ORIGINAL H (coefficients frozen at Z₀). This remains true for positive, zero or negative a_j; output components themselves need no normalization. Hence if Hess_Z(λ·H̃) has rank ≥δD, a scalar constant contraction of H has Hessian rank ≥δD−2, still a constant fraction for large D. No physical computation of normalized tests, and no storing every test until the gauge output is available, is necessary. For the DH alternative take at most D independent rows of DH and the previous streamed centered-square scalarization; its Hessian is their Gram of equal rank. The unrestricted arithmetic reduction can instead use the direct DH filter with no squares, as before.

To extract the actual leading readout jets, modify the one-sided affine raw probe to

    X=x X', Y=s y Y',
    A=t(X₀+X)+t²(s Z₀+s w W'−X₀Y)S,  B=B₀+tY.

Here X₀B₀=X'B₀=0, SB₀=1, SY'=0, S supported on pivot. Then

    AB=t² s(Z₀+wW'+xy X'_tail Y'_tail),
    A_tail=t(U₀+x X'_tail).

At fixed regular t,s all raw variables are jointly affine in the three direction banks; they contain no xy term. At test events scale h_j,raw by t^−ν_j s^−d_j, at output events use t^−2 s^−1. Take t→0 first, then s→0. For each fixed regular base the nonzero leading denominators allow the finite nilpotent jets to commute with these iterated limits. The U shift cannot enter xy or xyw again because y occurs only as xy in the normalized chart. The vector xy jet and the scalar xyw jet thus produce exactly DH_Z(X'Y') and the chosen original Hessian pairing, respectively. Within each original epoch evaluate the fixed scalar weighted stream or the at-most-D centered selected squares when their data are already resident. The analogue of §4 of the adaptive Frobenius proof now applies literally: only O(1) extra real temporary words, O(M) forward/reverse ports, scalarization squares cost at most D in total, and no extra slow transfers. Numerical upper exponents of original path resources remain the same.

Finally the rank stack of O_ε(log D) signed permutations has ITERATED rational (t then s) limit exactly the active product. The exact finite-field transfer extends to two parameters without invoking continuity. Clear common denominators in t,s; remove the smallest t order and let N(s) be the polynomial t^0 coefficient. Its first nonzero s coefficient, after the scalar normalization of the leading denominator, is precisely the exact MM target. On the h-th tensor power take coefficient t^0 s^(b h), with b the smallest s order of N(s), using interpolation in the two parameters at O(h²) regular evaluations. A grid avoiding the finite exceptional rational zeros is obtained by first choosing distinct s nodes for which the denominators are not identically zero in t, then distinct regular t nodes for each s. Nested univariate interpolation recovers the stated coefficient exactly. The regular evaluations have tensor-power covers with the same per-source budgets, and the exact polynomial identities are specialized to finite fields with all needed inverse constants included, as in the prior proof. Taking h-th roots discards the polynomial overhead. Thus all the same arithmetic, cache and joint exponent lower bounds follow with logarithmic overhead, uniformly for the prescribed norm.

## 5. Prior and replay

The proof of radial affine fibers and convex-section Carbery–Wright control was developed in the earlier interactive rational split-owner norm-uniform result; it is credited explicitly, rather than claimed as a new independent probability inequality. The new contributions are the two-stage adaptive leading coefficient reduction, branch-saturated radial classes with tests of differing degrees, and the rank-two gauge removal compatible with the original memory chronology.

Fresh Dec24 arXiv/GitHub/2025–26 checks repeated the direct [output-relative AMM](https://arxiv.org/abs/2602.04386v1), [December 21 APA](https://arxiv.org/abs/2610.13905v2), and [adaptive continuous measurement](https://arxiv.org/abs/2610.33781v1) gates. None supplies this adaptive, all-output-norm exact-epoch transfer; the last is a relevant counterwarning to purely topological adaptive dimension counts. Earlier numeric exact spectral inputs remain assumptions. No actual hardware, no all-input bit precision, and no unconstrained branching primitive is claimed.

The exact replay verifies mixed-degree gauge Hessian identities including negative powers, rank at most two for the residual, and coefficient recovery for literal two-parameter polynomial tensor powers. The probability argument uses the stated classical inequalities, not simulations.
