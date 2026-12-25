# Quantitative weak-barrier diameter obstruction in symmetric matrix geometry and bounded noncompact projection

Part of the [barrier classification and obstruction packet](../README.md). Cross-references by proof name: [foundation](../foundation/PROOF.md), [sharp-inradius](../sharp-inradius/PROOF.md), [hyperbolic-existence](../hyperbolic-existence/PROOF.md), [curved-projection](../curved-projection/PROOF.md), [invariant-spd](../invariant-spd/PROOF.md), [invariant-symmetric](../invariant-symmetric/PROOF.md), [kempf-ness](../kempf-ness/PROOF.md).

December 25, 2026. **A quantitative extension of the negative-curvature barrier obstruction to all noncompact-type Hadamard symmetric spaces, with explicit dimension dependence for determinant-one SPD.** Every finite weak self-concordant barrier on an arbitrary open convex domain in the full affine-invariant PD(n) has bounded determinant-normalized projection. On determinant-one PD(n) this forbids every unbounded convex domain. Moreover even very thin but very long convex domains have a nearly-linear lower bound on the barrier parameter in terms of actual distance from an included-ball center. This is general numerical matrix optimization geometry; no ordinary matrix multiplication exponent, iteration lower bound for all algorithms, or hardware claim.

## Results and prior scope

Write M_N for a fixed finite-dimensional noncompact-type Hadamard symmetric space (no Euclidean factor), with its invariant metric. For every nonempty open geodesically convex domain D in M_N, every included ball B(o,r0) and every p in D with L=d(o,p), any theta-barrier even in the weak all-diagonal third-derivative convention obeys
    theta+1 >= c_M L / log(2+L/min(1,r0)).                              (A)
Here c_M>0 depends only on M_N with its chosen metric, not D, o, p, theta. For determinant-one real or complex PD(n), n>=2, with affine-invariant Frobenius metric, one can take
    theta+1 >= c L / [sqrt(n) log(2+L/min(1,r0))]                        (B)
with absolute c>0. For a fixed included radius every unbounded convex domain is thus excluded, not just domains with unbounded inradius.

If M=R^d x M_N, a domain carrying a finite weak barrier cannot have an infinite interior ray whose M_N velocity is nonzero. For full real or complex PD(n), the Euclidean factor is exactly the one-dimensional log-determinant coordinate. In that case the stronger statement holds:
    any geodesically convex D carrying a finite weak barrier has bounded
    determinant-normalized projection { X/det(X)^(1/n) : X in D }.      (C)
It also cannot contain a complete scalar-multiplication line (whole real parameter), by the one-dimensional gradient condition. The noncompact-projection boundedness in (C) does not assume conjugation invariance. We do not assert existence for arbitrary domains satisfying these necessary conditions here. The accompanying separate constructive spectral-domain theorem addresses the important invariant class.

Direct primary comparator: Criscitiello--Nieuwboer--Walter, *Negative curvature obstructs the existence of good barriers for interior-point methods*, https://arxiv.org/html/2604.07319v1 (April 2026), Corollaries 1.4 and 1.6 had sqrt(radius) for hyperbolic balls/horospherically convex domains, Section 5 explicitly asks for good barriers for bounded-below Kempf--Ness sublevels and discusses their potentially exponentially large diameters. Their extensions to higher-dimensional symmetric spaces use actual hyperbolic planes and ball-like domains; the present argument starts with an arbitrary long geodesic in a potentially very thin convex domain and a single local included ball. Our result is a barrier-parameter obstruction, not a lower bound on every scaling algorithm or every realized IPM iteration count. For a bounded-below Kempf--Ness sublevel whose actual determinant-normalized projection is unbounded, (C) rules out a finite theta barrier on the ENTIRE open sublevel; it does not rule out barriers on bounded restricted domains. Direct HNW FoCM July2026 DOI 10.1007/s10208-026-09756-8 Theorem1.8, Section6.1 uses ball-restricted noncommutative optimization and explicitly requests smaller-barrier-parameter mechanisms. The Oct14 2026 AIM/Jin full-tensor hyperbolic BALL bound is separately credited in foundation; it does not supply the almost-linear thin-domain result or the SPD projection statement. Fresh arXiv/GitHub/2025--26 primary screening Dec25 for unbounded determinant-one SPD barriers and quantitative thin-domain symmetric-space bounds found no equal-scope theorem; not proof of absence.

Use independently exact-hostile-audited companion foundation, Theorem A: weak theta-barrier in H²(-1) on ANY proper convex domain containing a ball of radius rho has theta>=c rho²/log(2+rho) for sufficiently large rho. Also hyperbolic-existence, §§1--3 for Dikin property, general interior ray existence and asymptotic-ray flow. Both use the same conventions: F C³, positive definite H=Hess F, finite-boundary closed epigraph, |dF(v)|²<=theta H(v,v), weak SC |T(v,v,v)|<=2 H(v,v)^(3/2), T=nabla H derivative first. Unit metric tangent vectors unless otherwise stated. The theta bound implies along every complete geodesic line f'=0, impossible positive Hessian; thus D=M never qualifies.

## 1. General bounded-curvature transverse estimate, over finite segments

Let gamma be any unit geodesic segment in D, e its parallel unit velocity, g=F'(t), a=F''(t)>0. For any parallel unit z along gamma set b_z(t)=H(z,z)>0 (no need z perpendicular e), B(t)=max over unit z H(z,z), Q(t)=sqrt(B(t)). Ricci commutator
    T(z,e,z)-T(e,z,z)= +/- dF(R(z,e)z)
makes Sym T(e,z,z)=b_z'+(2/3)(commutator). Weak cubic polarization as in foundation gives |Sym T(e,z,z)|<=6 sqrt(a)b_z; normalize both vectors in H even if cross Hessian nonzero, expand the two ± cubic powers. With -kappa<=sec<=0, the Jacobi operator at any unit z has norm <=kappa, so |R(z,e)z|<=kappa. The barrier gradient inequality bounds its F-differential magnitude by kappa sqrt(theta B(t)). Thus
    b_z'<=6 sqrt(a)b_z+(2/3)kappa sqrt(theta B).                       (1)
Max over unit parallel z. B is locally Lipschitz since the covariant Hessian is C¹ in a parallel frame, and the one-sided upper envelope derivative bound at a maximizing direction follows from compactness and uniform derivative continuity, or the largest-eigenvalue directional derivative formula. It follows almost everywhere that
    B'<=6 sqrt(a)B+(2/3)kappa sqrt(theta B),
    Q'<=3 sqrt(a)Q+(kappa/3)sqrt(theta).
Integrating factor gives the uniform transverse (indeed all-directions) bound
    Q(t) <= (Q(0)+(kappa/3)sqrt(theta)t) exp(3 integral_0^t sqrt(a)).   (2)
No claim of controlling full T by weak SC without its curvature commutator; here the extra gradient term is explicitly charged.

Take now B(o,r0)⊂D, r=min(1,r0), p∈D at distance L>=4 (small lengths can be absorbed in constant A). Extend its ray from o backward a distance r inside ball (endpoint as limit), forward to p. On gamma between 0 and L, the scalar gradient/decrement inequality implies
    -theta/(t+r) <= g(t) <= theta/(L-t).                              (3)
This is exactly companion §1 reciprocal-derivative argument, using both directions that lie in D. No analytic center needed. At t∈[L/4,L/2], integrate a=g' over interval: increase <=2theta/L+4theta/L=6theta/L. Hence some t_* in that interval has
    a(t_*)<=24theta/L².                                               (4)

Initial Q(0) upper from the included ball itself: for every unit v at o consider its geodesic [-r/2,r/2]. Endpoint gradient magnitudes <=2theta/r, so integral of second derivative across length r <=4theta/r. The Dikin lower Hessian inequality, in both directions, gives
    integral h >= h(0)r/(1+(r/2)sqrt(h(0))).
If y=r sqrt(h(0))>=2, y²/(1+y/2)>=y, so y<=4theta; otherwise y<2. Thus
    Q(0)<=6(theta+1)/r.                                               (5)

Improved finite-time square-root energy bound: partition [0,L/2] into [0,min(r,L/2)], then [2^j r,2^(j+1)r] up to L/2 (partial last interval). For any such [u,v] the length <=u+r and <=L/2, and (3) implies
    integral_u^v a <=theta/(u+r)+2theta/L.
Hence Cauchy gives integral_u^v sqrt(a)<=sqrt(2theta). Number of intervals O(1+log(2+L/r)), so
    integral_0^(L/2) sqrt(a)<=C sqrt(theta) log(2+L/r).                (6)
This is important: the crude bound O(sqrt(L theta/r)) would lose a power of length.

Put Theta=theta+1. If theta>=L, desired lower automatic upon weakening absolute constants. Otherwise use theta<=L, r<=1 in (2), (5), (6); with fixed kappa this yields
    log(1+Q(t_*)) <=C_kappa sqrt(Theta) log(2+L/r).                    (7)
For affine-invariant PD(n) kappa<=1 absolutely, so constants here absolute independent n. At gamma(t_*) the Dikin cone of radial length
    ell=L/(32 sqrt(Theta)),  delta=min(1/10,1/[4 ell Q(t_*)])
lies in D: any initial unit tangent v angle phi<=delta about e obeys
    ||ell v||_H<=ell sqrt(a(t_*))+ell delta Q(t_*)<=sqrt(24)/32+1/4<1/2.
At any first finite exit within length ell, the restricted barrier property plus 1D Dikin bound would force that norm >=1. Thus ALL the small-angle rays of length <=ell are in D. From (7)
    log(2/delta) <= C_kappa sqrt(Theta) log(2+L/r).                    (8)
The segment need not actually continue in its original direction beyond p; ell is much smaller than the available length and the cone argument uses the Dikin property, not new geometric inclusion assumptions.

## 2. Hyperbolic-root plane crossed with a commuting flat ray

We use standard symmetric-space structural facts, stated with their precise role. For noncompact-type symmetric M_N, at any base point identify tangent with p of Cartan decomposition g=k+p under involution sigma, choose a maximal abelian a in p containing the unit tangent e (isotropy conjugation allowed). Restricted roots span a*: a vector in a annihilating all roots commutes g and is zero on noncompact semisimple factors. Choose root alpha with alpha(e)!=0. Let X nonzero in g_alpha, then sigma X in g_-alpha. The bracket [X,sigma X] is in g_0, and sigma sends it to minus itself, thus in p intersect g_0=a. By invariance of Killing form it is nonzero and proportional to the root dual H_alpha: for h∈a, B([X,sigma X],h)=alpha(h) B(X,sigma X) with fixed sign conventions, and B(X,sigma X)<0. This verifies the root Lie algebra without assuming multiplicity one. The vectors H_alpha, U=X-sigma X in p and V=X+sigma X in k form the usual sigma-stable sl2 triple after scaling: brackets of H_alpha with U,V are multiples of V,U, and [U,V]=2[X,sigma X] is multiple of H_alpha. Their p-span is a two-dimensional Lie triple system of nonzero negative constant curvature, hence a complete totally geodesic hyperbolic plane (classical Cartan/Lie triple system theorem for symmetric spaces). Normalized H_alpha and U are orthogonal; this follows from a and p-root orthogonality under invariant metric. 

Decompose e=e0+lambda h where h=H_alpha/||H_alpha||, e0 perpendicular in a and alpha(e0)=0. Thus e0 commutes with the entire sl2 triple and is orthogonal to its tangent plane. The enlarged Lie triple system p_alpha plus R e0 yields a complete totally geodesic product H²(-k_alpha) x R (omit flat factor if e0=0). This follows either from commuting isometry subgroups or curvature and parallel product decomposition; in the simply connected noncompact symmetric ambient, exp is global diffeomorphism and the Lie triple submanifold is complete simply connected, no quotient. The ray from e is a product ray with hyperbolic speed |lambda|>0 and flat speed ||e0||. For product invariant metric use the particular simple factor carrying alpha; Euclidean factors, if any, commute. Root set is finite and spans a*, so for every unit e in noncompact-type factor one can choose alpha such that
    sqrt(k_alpha) |lambda| >= c_M0>0
uniformly over e (compactness of unit sphere in a and positivity of one root at each e). No such uniform constant when e may approach a purely Euclidean direction. The structural facts are classical (Cartan decomposition, root decomposition, Lie triple systems; see Helgason's Differential Geometry, Lie Groups and Symmetric Spaces). We gave the bracket and product checks needed, not a new structural theorem.

PD(n) exact explicit instance avoids abstract constants. At initial P apply congruence by P^-1/2 (affine-invariant isometry), diagonalize normalized Hermitian or real symmetric unit direction H at I. In determinant-one PD trace H=0. Pick maximum and minimum eigenvalues h_i,h_j, whose gap is >=2/sqrt(n) by range variance bound (sum h_k=0, sum h_k²=1). Let J=diag(1,-1) in those two slots, zero rest, divided by sqrt2. Decompose H=H0+lambda J; lambda=(h_i-h_j)/sqrt2, H0 equal on the two slots, trace orthogonal to J. Embedded determinant-one real symmetric 2×2 SPD block (also inside complex PD) times exp(t H0) commuting block scale is totally geodesic by direct affine-invariant geodesic formula: block diagonals remain block diagonal, the two-block determinant-one part stays determinant one, commuting scalar scales interpolate geometrically. Frobenius trace metric restricts to product since trace X^-1 dX=0 on the two-block and H0 scalar there; flat metric scaled by ||H0||. det-one PD2 real is H² of curvature -1/2 (standard commutator curvature formula, or HNW explicit embedding). Thus sqrt(k_alpha)|lambda|>=1/sqrt(n) absolutely. Sectional curvature of all PD(n) between -1 and 0 in same normalization (commutator Frobenius bound); constants in (2)--(8) absolute. For any nonscalar unit direction in full PD, the same construction picks a nonzero pair gap, though no uniform positive gap near pure scalar.

## 3. Fixed-flat cap, large included hyperbolic ball and diameter lower

Apply root-plane product at Dikin-cone vertex p_* and along forward direction e. On H² factor choose hyperbolic-coordinate radius s=|lambda| ell/2, centered at its coordinate of p_*. Select every endpoint whose hyperbolic polar angle is within delta about the ray direction, and whose flat coordinate is fixed at the actual ray value at time ell/2, independent of angle. All these points are in D: product geodesic from p_* has length ell/2 (unit product speed), with cosine of its initial angle to e equal to lambda² cos(phi)+||e0||²>=cos(phi), hence angle<=phi<=delta. This FIXED distance/FLAT slice construction is crucial: a whole hyperbolic ball at the same flat coordinate would not directly lie inside the small-angle ambient cone because its speed ratios can differ.

By geodesic convexity, their entire intrinsic H² convex hull at that flat coordinate is in D. Rescale lengths in this H² to curvature -1, write sbar=sqrt(k_alpha)s. Klein chart centered at p_H maps the arc to circular arc of radius tanh(sbar) with angle <=delta. Its convex hull is exactly the circular disk cap
    { |x|<=tanh(sbar), x_1>=tanh(sbar) cos(delta)} .
Indeed each contained vertical chord joins two arc points. The supporting line's distance from origin is
    dbar=artanh(tanh(sbar)cos(delta))
         <= artanh(cos(delta))=log cot(delta/2)<=log(2/delta).
If sbar>=4 dbar (and sbar large), a hyperbolic ball of radius sbar/4 about the point on central axis at radius sbar/2 lies in the cap: distance to outer sphere >=sbar/2; distance to supporting line =sbar/2-dbar>=sbar/4 (orthogonal axis). All these balls are within the actual totally geodesic copy at fixed flat coordinate, which inherits the original barrier restrictions and same theta. The relative boundary blow requirement is preserved because any finite boundary point of D intersect this complete submanifold lies in ambient boundary D. If that intersection is the whole plane, whole-geodesic gradient contradiction already excludes it.

Now sbar>=c_M0 ell/2=c_M0 L/(64sqrt(Theta)) (also sbar<=C_M L). If sbar<4 dbar, (8) already gives
    Theta >= c_M L/log(2+L/r).
If sbar>=4dbar and large enough, restrict to actual H² and apply companion foundation Theorem A after curvature normalization:
    theta >= c sbar²/log(2+sbar)
          >= c_M L²/[Theta log(2+L)].
Hence Theta>=c_M L/sqrt(log(2+L)), stronger than A. If sbar below the absolute large-radius threshold, sbar lower directly gives Theta>=c_M L²; absorb bounded lengths. In PD explicit c_M0>=1/sqrt(n), so first alternative gives c L/[sqrt(n)log(2+L/r)], second gives c L/[sqrt(n)sqrt(log(2+L))], and bounded sbar gives Theta>=c L²/n. When L/sqrt(n) small the desired inequality is trivial since Theta>=1; otherwise L²/n>=L/sqrt(n). Curvature kappa absolute, sbar<=C L absolute in PD. This proves B with absolute c as stated. For a general noncompact symmetric space without Euclidean factor, A follows since c_M0 uniform. For an infinite interior ray with nonzero noncompact component in any M_N x R^d, keep its one fixed direction and its corresponding positive c for the whole arbitrarily long segment from its initial point. Same proof makes fixed theta impossible. No assertion for purely Euclidean infinite rays.

## 4. Full PD projection bounded even when the scalar factor is unbounded

Full affine-invariant PD(n) is isometric to R x det-one PD(n). Explicitly coordinate s=(log det X)/sqrt(n), Y=e^(-s/sqrt(n))X, with ||dX|| metric²=ds²+||dY||_Y² by trace-zero tangent. Suppose D carries finite weak theta barrier but projection to determinant-one factor is unbounded. Fix interior point (s0,Y0) with an included product ball of radius r0>0. Choose (s_j,Y_j) in D with d_N(Y_j,Y0)->infinity.

If s_j stays bounded along a subsequence, diverging unit segment directions at the fixed point converge to a direction with nonzero noncompact component (indeed pure noncompact). Compactness, convexity and the interior-ray argument of hyperbolic-existence §1 give corresponding interior infinite ray, contradiction to §3. Hence along subsequence s_j->+infty or -infty. Choose subsequential limit of unit product directions from (s0,Y0) toward (s_j,Y_j); again gives interior infinite ray. Since §3 rules out nonzero noncompact component, that ray is purely scalar, with the sign chosen. By convexity, the same forward scalar ray from EVERY point x in D lies in D: this is the asymptotic-ray flow fact proved in hyperbolic-existence §1 (segments toward the given ray lie in closure; the shift map sends an open initial ball to open subset of closure, hence interior). In this product case the flow is literally isometric translation in scalar coordinate, with noncompact point fixed. Thus D invariant under forward translations in that chosen scalar direction.

For all sufficiently large j, translate the original included ball by s_j-s0 (same sign). The slice of D at scalar coordinate exactly s_j contains the same noncompact ball B_N(Y0,r0) and also Y_j. This slice is open geodesically convex in the totally geodesic determinant-one copy and the restricted barrier has the SAME finite theta. Apply B with identical r0, n, theta and L=d_N(Y0,Y_j)->infinity. Contradiction. Thus projection bounded, proving C, even if D itself unbounded. A complete scalar line is separately impossible by scalar derivative argument; only one-sided raw scalar rays can persist. This proof genuinely needs the quantitative finite-segment bound, not only the no-unbounded-domain version, since each slice could be bounded separately. The additional multidimensional flat-factor synchronization argument is in [curved-projection](../curved-projection/PROOF.md), §3; that proof supplies the general bounded-projection statement.

## 5. Exact controls

The checker performs rational controls of Ricci/gradient scalar budgets, interval square-root-energy Cauchy bounds, radius and cone scales, explicit SPD block product trace and eigen-range inequality, and Klein chord/cap visual algebra. General analytic proof is above; controls are not numerical evidence substituting for it. No hardware or actual-bit performance claim. The upper/necessity classification for invariant SPD domains is a separate companion proof, no denied work.

