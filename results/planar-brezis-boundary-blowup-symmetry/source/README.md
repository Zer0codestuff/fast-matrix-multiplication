# The planar Brezis boundary-blow-up symmetry conjecture

**Theorem.** Let f∈C¹(R) be eventually nonnegative and let its primitive F be eventually positive with Keller–Osserman condition ∫^∞dt/sqrt(F(t))<∞. Every classical solution of Δu=f(u) in the unit disk with u→+∞ at every boundary point is radial about its center and has strictly positive radial derivative at each noncentral point.

There is no eventual monotonicity or convexity requirement on f, no bound on f′, and no additional growth-ratio assumption. This is the entire planar slice of Brezis's Conjecture 1.6 in Costin–Dupaigne [arXiv:1003.3578v1](https://arxiv.org/pdf/1003.3578) (2010 separately posted v3; earlier 0901.4324v2 Conj. 1.5). It is not a claim for dimension N≥3.

The original bridge is nondegenerate planar affine C¹ compactness for arbitrary nonnegative reactions with small primitive oscillation. The exact complex pseudo-gradient has positive oriented Jacobian away from zero. A target one-form integration and degree argument eliminate small hidden regions of degenerate gradient. Keller–Osserman alone supplies controlled-primitive annuli sufficient for finite-ball moving planes.

## 1. Planar affine-gradient compactness

**Lemma.** On an open planar domain Ω let u_j be classical C² solutions Δu_j=f_j(u_j) with f_j locally C¹ and nonnegative on the attained values. Suppose on every compact subdomain the oscillation of the primitive F_j on the attained values tends to zero, and u_j converges locally uniformly to a nonconstant affine function ℓ(x)=p·x+c. Then ∇u_j→p locally uniformly.

Work on a disk with closure contained in a slightly larger disk in Ω; shrink within it as needed. Normalize F_j by subtracting constants so 0≤F_j≤ε_j→0 on the attained range of the larger disk. With δ_j the uniform approximation error there, w_j=u_j−ℓ+δ_j satisfies 0≤w_j≤2δ_j and Δw_j≥0. Testing by χ²w_j for compact smooth χ and integrating gives
    ∫χ²|∇w_j|² ≤ 4∫|∇χ|²w_j².
Thus ∇u_j→p strongly in L² locally.

For a single u write q=|∇u|, n=∇u/q when q>0,
    a=sqrt(max(q²−2F(u),0)),   G=a(n₁−i n₂) on a>0, and G=0 otherwise.
This conjugate complex pseudo-gradient is continuous everywhere and
    |G−(u₁−iu₂)|≤sqrt(2ε).
Indeed if q²≥2F the squared difference (q−a)²≤q²−a²=2F; otherwise G=0 and q≤sqrt(2F). In particular G_j→P=p₁−ip₂ in L² locally. No prior uniform gradient bound is used.

On a>0 put k=2F(u)/q²∈[0,1). Direct differentiation gives
    ∇a=(q/a)(∇q−fn),   div n=(f−n·∇q)/q.
Also curl n=−(∂₁q n₂−∂₂q n₁)/q. Hence the real vector a n satisfies
    div(a n)=k n·∇a,
    curl(a n)=k(∂₁a n₂−∂₂a n₁).
With complex derivative conventions ∂_z=(∂₁−i∂₂)/2 and ∂_barz=(∂₁+i∂₂)/2, this says G_barz=k(G/a)a_barz. From a²=G barG,
    a_barz=(barG G_barz+G overline(G_z))/(2a).
Therefore the exact relation is
    (1−k/2)G_barz=(k/2)(G/a)² overline(G_z).                 (1)
The oriented Jacobian J=|G_z|²−|G_barz|² is nonnegative, and if a≥c₀>0, then k≤2ε/c₀²→0. On this set for all large j, |DG_j|²≤3J_j because |G_barz|/|G_z|≤1/3 and |DG|²=2(|G_z|²+|G_barz|²). Nonzero derivative there implies strictly positive Jacobian. G is C¹ on a>0.

We now prove a target-truncated local energy estimate without any regularity assumption at a=0. Set c₀=|P|/8. Choose a smooth nondecreasing f₀(r) in [0,1] which vanishes for r≤c₀ and equals one for r≥2c₀. On the two-dimensional target y=(y₁,y₂), r=|y|, define the one-form
    η₀= [r^(−2)∫₀^r t f₀(t)dt](y₁ dy₂−y₂ dy₁),
extending it by zero on r≤c₀. By direct differentiation dη₀=f₀(r)dy₁∧dy₂. Let ζ be a smooth compactly supported scalar in a small ball about P wholly contained in r>2c₀, with dζ(P)=η₀(P) (multiply the corresponding linear function by a bump equal to1 near P). Put η=η₀−dζ. Consequently dη=f₀ dy₁∧dy₂, η=0 for r≤c₀, and η(P)=0. The function Q(y)=|η(y)|²/f₀(r), defined as zero where f₀ vanishes, is continuous, nonnegative, vanishes at P, and Q(y)≤C(1+|y|²). To see the bound near the cutoff, monotonicity of f₀ gives |η₀|≤(r−c₀)f₀(r) when r>c₀; the correction is supported in f₀=1. The same bound handles infinity.

For compact smooth χ, the pullback G_j^*η is continuous and vanishes on a neighborhood of {a=0}. On the nonzero set G_j is C¹; the pullback chain rule and Stokes hold weakly by C¹ local mollification there (both forms vanish near the remaining set). Thus
    I_j=∫χ² f₀(|G_j|)J_j=−2∫χ dχ∧G_j^*η.
The integrand is zero where a≤c₀, so J need not be defined there. By (1), on the support of η we have |DG_j|²≤3J_j. Cauchy–Schwarz gives
    0≤I_j≤C sqrt(I_j) [∫|∇χ|²Q(G_j)]^(1/2).
L² convergence G_j→P gives uniform integrability of |G_j|²; Q is continuous with quadratic growth and Q(P)=0. Hence the last integral tends to zero and I_j→0. On every smaller compact disk this proves
    ∫_{|G_j|≥2c₀}|DG_j|²→0.                              (2)

Choose a circle with radius in any fixed annulus [r,2r] contained in the disk, by averaging the integrals of |G_j−P|² and the nonnegative energy in (2). Both circle integrals tend to zero. A point on that circle has |G_j−P|→0. If there is a point with |G_j−P|≥δ for fixed 0<δ<|P|−2c₀, follow an arc from the good point until the first such crossing. Throughout the arc |G_j|≥2c₀, so the fundamental theorem and Cauchy–Schwarz bound total change by the square root of the arc length times the vanishing derivative integral. Contradiction. The whole circle thus converges uniformly to P.

We transfer this to its interior by degree, without uniform ellipticity near G=0. Fix 0<δ<|P|/4 and suppose some point in the enclosed disk has |G_j−P|≥δ while the boundary norm is <δ/4. Along a straight segment to the boundary, a subinterval crosses the target annulus δ/3<|G_j−P|<2δ/3. There G_j is C¹ and a≥|P|−2δ/3>0. The change forces DG_j≠0 somewhere in the annulus and hence J_j>0. The local inverse function theorem gives an open image neighborhood inside that target annulus. Choose within it a regular value y for G_j by Sard on the open set a>0 (C¹ suffices for equal finite dimensions). Since y is nonzero and away from the boundary image, all preimages inside the circle are contained in a compact interior subset of a>0, and are finite by regularity. At each the Jacobian is positive, so the Brouwer degree is at least one. Yet the boundary image lies in |G_j−P|<δ/4 and its straight homotopy to P avoids y. Its degree at y is zero. Contradiction.

Thus the pseudo-gradient converges uniformly inside that circle, and |G_j−conjugate ∇u_j|≤sqrt(2ε_j) proves the lemma on smaller disks and hence locally on Ω.

## 2. Broad controlled-primitive annuli from the Keller–Osserman condition

Let u be our large solution. Costin–Dupaigne 1003.3578v1 Remark 2.1 and Lemma 2.4 give radial large solutions U≤u≤V; the modification of f below min u is harmless. Their Lemma 3.4 gives U,V increasing on the outer collar, with U'(r)~sqrt(2F(U(r))) and V' similarly. Define H(s)=∫_s^∞F(t)^(−3/2)dt, and let R_U=U⁻¹ in the increasing collar. Their actual proof Eq. (41) gives the needed sharper inverse-radius estimate:
    0≤R_U(V(r))−r≤C H(V(r))≤C H(U(r)).
Consequently 0≤R_U(u(x))−|x|≤C H(U(|x|)). The radial squeeze and estimate are credited prior results.

Here is also a self-contained two-norm Volterra derivation of this particular difference estimate, using the prior radial derivative asymptotics. For two increasing radial solutions U_i put r_i(t)=U_i⁻¹(t), v_i(t)=U_i'(r_i(t)), g_i(t)=F(t)−v_i(t)²/2. Then g_i=o(F), v_i~sqrt(2F), r_i→1 by Lemma 3.4. Set w=g₂−g₁, ρ=r₁−r₂. From g_i'=(N−1)v_i/r_i, r_i'=1/v_i we have
    w'=−a w+bρ,  ρ'=−c w,
    a=2(N−1)/[r₂(v₁+v₂)], b=(N−1)v₁/(r₁r₂),
    c=2/[v₁ v₂(v₁+v₂)].
All coefficients positive, b≤C sqrt(F), c≤C F^(−3/2). Since w=o(F), ∫_t^∞ c w converges absolutely by KO and equals ρ(t) from ρ(∞)=0. Thus
    w(t)=w(T)exp(−∫_T^t a)+(Kw)(t),
    (Kw)(t)=∫_T^t exp(−∫_s^t a)b(s)∫_s^∞ c(v)w(v)dv ds.
This operator has norm at most C(∫_T^∞ F^(-1/2))² in BOTH ordinary bounded sup norm and weighted norm sup|w|/F. In the first use sqrt(F(s))F(v)^(-3/2)≤1/[sqrt(F(s))sqrt(F(v))] for s≤v. In the second use sqrt(F(s))/[F(t)sqrt(F(v))]≤1/[sqrt(F(s))sqrt(F(v))] for s≤t. Choose T so the common bound <1. The source is bounded; its ordinary sup Neumann solution also belongs to the weighted space. By uniqueness on the latter it equals the actual w. Thus w is bounded and |ρ(t)|≤CH(t). At t=V(r), r₂(t)=r and r₁(t)=R_U(V(r)), proving the credited shift estimate without identifying the two inverse radii.

Now F is continuous, nondecreasing and unbounded eventually. Let t_m be its first hitting height of 4^m, and ℓ_m=t_{m+1}−t_m>0. KO implies ∑_{m≫1}ℓ_m2^(−m)<∞ because on that interval F≤4^(m+1). There are arbitrarily large tail-record indices m at which b_m=ℓ_m2^(−m)≥b_l for all l≥m: the positive tail tends to zero and therefore attains a maximum. At such indices
    H(t_m)≤∑_{l≥m}ℓ_l8^(−l)≤(4/3)ℓ_m8^(−m).
Let N_m=2^ceil(m/2). Use first hitting heights of the N_m equal increments in F between 4^m and 4^(m+1) to divide the height interval. Some consecutive subinterval [A_m,B_m] has width W_m≥ℓ_m/N_m. Throughout it F varies by at most 3·4^m/N_m, hence by relative o(1). Flat parts of F are harmless because of continuity and the first hitting convention.

Let S_m=(A_m+B_m)/2, r_m=R_U(S_m), v_m=U'(r_m), h_m=sqrt(H(t_m) W_m/v_m). We have v_m~sqrt(2F(S_m))≍2^m and
    H(t_m)/(W_m/v_m)≤C N_m4^(−m)→0.
Therefore H(t_m)≪h_m≪W_m/v_m. Also 1−r_m≥c W_m/v_m from integrating the inverse U speed for the upper half of the same controlled interval; in particular h_m=o(1−r_m) and r_m→1.

For every fixed L, throughout |r−r_m|≤L h_m the radial U stays in the middle part of [A_m,B_m], since U' is uniformly comparable to v_m until those endpoints and h_m≪W_m/v_m. Moreover U'=v_m(1+o(1)) there by small relative oscillation of F and the prior uniform tail asymptotic. The inverse shift R_U(V(r))−r≤CH(t_m)=o(h_m) therefore keeps V in that same controlled interval and gives |u(x)−U(|x|)|=o(v_m h_m) uniformly on the radial window.

For any x_m on the sphere of radius r_m, rotate the radial normal to a fixed unit e and rescale
    U_m(y)=[u(x_m+h_m y)−S_m]/(v_m h_m).
It converges uniformly to y·e on each fixed ball by the preceding bounds and the elementary radius expansion. The reaction is f_m(z)=(h_m/v_m) f(S_m+v_m h_m z), nonnegative for attained values, and its primitive F(S_m+v_m h_m z)/v_m² has oscillation o(1) over attained values on every fixed ball by the controlled interval. The planar Lemma from Section 1 applies. By contradiction at moving centers, we obtain the uniform good-annulus estimate
    sup_{||x|−r_m|≤h_m/2}|∇u(x)/v_m−x/|x||→0.             (3)
Indeed a failing point of the annulus is within h_m/2 of its concentric point on the sphere; apply local uniform gradient compactness on a fixed rescaled disk containing these points. No assertion about all radii is needed.

## 3. Finite-ball moving planes

Fix a direction e₁ and any 0<λ₀<1. For large m every plane x₁=λ with λ₀≤λ<r_m has strictly positive reflection difference u(x)−u(x^λ) at x on the spherical part of the reflected cap (|x|=r_m, x₁>λ). Here x^λ has first coordinate 2λ−x₁, other coordinates unchanged.

If |x^λ|≤r_m−h_m/2 then V(|x^λ|)≤V(r_m−h_m/2)<U(r_m)≤u(x) for all large m. The outer collar V is increasing and inner compact values are bounded; the strict comparison at r_m−h_m/2 follows from the uniform radial speed and o(h_m) inverse shift just proved. Otherwise
    r_m²−|x^λ|²=4λ(x₁−λ),
so x₁−λ=O(h_m/λ₀). Thus every point along the segment from x^λ to x has first coordinate at least λ₀/2 for large m, with radius between the two endpoint radii, throughout the controlled annulus. By (3), ∂₁u>0 all along the segment. This yields strict sphere-boundary comparison uniformly in λ≥λ₀.

Work now in the finite disk B_{r_m}. The cap difference w_λ=u(x)−u(x^λ) satisfies Δw_λ=c_λ(x)w_λ and vanishes on the seam; c_λ is uniformly bounded for λ∈[λ₀,r_m) by the Lipschitz bound of f on the compact attained range of u in this finite disk. The bound may depend on m; that is immaterial. Narrow-domain maximum principle starts as λ approaches r_m from below, and classical sliding reaches λ₀. Explicitly at a hypothetical first stopping plane above λ₀ we have w≥0, not identically zero by strict spherical boundary comparison, hence w>0 interior by strong maximum principle. Choose a compact subset of positive minimum with complement small enough for the negative-part Poincaré (small-domain maximum principle), and retain its positivity at nearby planes. Sphere/seam boundary order is still valid, so the small-domain maximum principle gives nonnegativity on the rest. This contradicts stopping.

Let m→∞, with arbitrary positive λ₀ and direction, to deduce u(x)≥u(x^λ) on every interior cap at positive λ. Let λ↓0, then reverse direction. Thus u is invariant under every diameter reflection, hence radial about the center. For strict radial increase fix λ>0: the difference on the original cap is nonnegative and not identically zero since at a strictly outer spherical boundary point u blows up while its reflected interior value stays finite. Strong maximum principle gives w_λ>0 on the cap. Hopf's lemma at any interior point on the seam x₁=λ yields ∂₁u>0 there (∂₁w=2∂₁u). With each radial direction this is strict radial increase. The proof never starts moving planes on a singular cap.

## 4. Prior art and verification

Costin–Dupaigne [1003.3578v1](https://arxiv.org/pdf/1003.3578v1), Conjecture 1.6, Remark 2.1, Lemmas 2.4, 3.4, 3.5 and Eq. (41) are the credited radial squeeze/inverse asymptotics. Their Corollary 1.7 requires eventual monotonicity up to a linear perturbation; the remark explicitly poses highly oscillatory nonlinearities. Porretta–Véron [0805.2535](https://arxiv.org/abs/0805.2535) proves eventual convexity and gradient-criterion results. Cortázar–Elgueta–García-Melián [1704.02127](https://arxiv.org/abs/1704.02127) allows a power perturbation with additional integral condition (Theorem 1 and Corollary 2). August 2026 [2608.17186](https://arxiv.org/abs/2608.17186) treats nonnegative nondecreasing f/minimal solution, distinct. Targeted current primary searches through December 2026 found no equal unrestricted two-dimensional theorem. We credit all prior ordinary radial asymptotics and the moving-plane principle; the new bridge is the exact pseudo-gradient and controlled annular selection. The two-norm proof of the prior inverse shift is included for clarity.

The original sustained five-checkpoint Mac research branch is preserved, including FIFTH-PLANAR-PROOF.md SHA256 c4b5f58b147ff8c17fe61720aa308ba41390fe42246b9af583adab69aa16d411, independently proof-screened by a peer. This is a new complete standalone source written from that proof and the peer's explicit Stokes and inverse-radius clarifications, not a reconstruction of a missing file. The Mac disconnected before this new source could be created there.

The finite deterministic standard-library fixture checks exact scalar identities in the pseudo-gradient calculation, target one-form differential and cutoff bound, inverse-radius system and both Volterra norm inequalities, geometric height-record arithmetic and reflection gap. It is not a substitute for the analysis (degree, compactness or moving planes). The dimension ≥3 proof remains open: the exact div-curl identities generalize but the positive oriented planar Jacobian argument does not. No actual numerical PDE, geometry/optimizer, GPU/LLM or measured performance claim.
