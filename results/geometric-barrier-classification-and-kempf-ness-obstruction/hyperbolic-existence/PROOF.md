# Complete barrier-existence characterization in hyperbolic geometry: bounded domains and only bounded domains

Part of the [barrier classification and obstruction packet](../README.md). Cross-references by proof name: [foundation](../foundation/PROOF.md), [sharp-inradius](../sharp-inradius/PROOF.md), [thin-diameter](../thin-diameter/PROOF.md), [curved-projection](../curved-projection/PROOF.md), [invariant-spd](../invariant-spd/PROOF.md), [invariant-symmetric](../invariant-symmetric/PROOF.md), [kempf-ness](../kempf-ness/PROOF.md).

December 25, 2026. **Resolves the further explicit open question after Corollary 1.2 of Criscitiello--Nieuwboer--Walter, arXiv:2604.07319v1 (April 2026), asking which geodesically convex hyperbolic domains admit a finite-parameter self-concordant barrier.** It also gives a no-unbounded-domain full-tensor obstruction in arbitrary negatively pinched Hadamard manifolds. The proof uses the companion nearly quadratic weak inradius lower (foundation), not the older lower restricted to horospherically convex domains. This is general numerical optimization geometry, not an ordinary MM exponent or practical runtime result.

## Theorem

Let D be a nonempty open geodesically convex domain in hyperbolic n-space of curvature -1 with n>=2. The following three conditions are equivalent:
1. D is bounded in hyperbolic distance.
2. D admits a finite-parameter full-tensor self-concordant barrier.
3. D admits a finite-parameter barrier in the weaker along-geodesics self-concordance convention.

The lower excludes **every unbounded geodesically convex domain**, including finite-inradius tapering cusps, not just halfspaces, horoballs, or domains already known to contain arbitrarily large balls. For bounded arbitrary-shaped convex domains the constructive existence proof uses a Euclidean universal barrier in Klein coordinates and a metric strongly convex correction. The resulting parameter is finite; no optimal dependence on hyperbolic diameter or a universal efficient barrier-evaluation oracle is asserted.

More generally if M is Hadamard of dimension >=2 with -K<=sec<=-k<0, an unbounded nonempty open geodesically convex D never admits a finite FULL-tensor barrier. For the latter we use only the general full-tensor inradius lower of the companion, not rotational symmetry and not a curvature derivative bound. The sharp-inradius companion §4 extends this obstruction to weak barriers in arbitrary negative pinching. Conversely construction for all bounded domains in a general variable-curvature manifold is NOT asserted, as the projective Klein connection need not exist.

## 0. Prior gate and precise interface

Direct primary Criscitiello--Nieuwboer--Walter, *Negative curvature obstructs the existence of good barriers for interior-point methods*, https://arxiv.org/html/2604.07319v1, immediately after Corollary 1.2, states it is open to characterize geodesically convex sets admitting a theta-barrier. Their Corollary 1.2 rules out hyperbolic halfspaces, Corollary 1.5 rules out horoballs, and Corollary 1.6 rules out domains with unbounded inradius in the stated horospherically convex class; the next sentence asks about general geodesically convex sets. They explicitly permit the weak along-geodesics convention. These are narrower than the present result. The companion foundation §§1--4, answers the latter question and bounds theta below by c R^2/log(2+R) for general convex domains of included radius R, even weak, and by k^2 R^2/(512K) for full on general pinched Hadamard. The present argument upgrades any surviving candidate unbounded domain, even one whose actual cross sections taper to finite inradius, to infinite included radius using its own self-concordance along a ray.

Credit Hirai--Nieuwboer--Walter, *Interior-Point Methods on Manifolds: Theory and Applications*, FoCM July 2026 DOI 10.1007/s10208-026-09756-8, https://link.springer.com/article/10.1007/s10208-026-09756-8, for the framework, third-derivative Ricci identity and Dikin property. Their Theorem 1.6 constructs barriers from squared-distance epigraphs, including balls, not the general convex-domain existence characterization. Credit the Oct14 2026 Jin full-tensor hyperbolic BALL quadratic lower manuscript, AIM problem 540 and https://clopen.solutions/OP-00354/, which does not establish a general weak unbounded-domain classification. Credit the classical Euclidean universal barrier theorem of Nesterov--Nemirovski and sharp Lee--Yue, *Universal Barrier is n-Self-Concordant*, Math. Oper. Res. 46(3), 2021, 1129--1148 DOI 10.1287/moor.2020.1113, https://arxiv.org/abs/1809.03011, for the positive direction. Classical projective Klein model and CAT(-k) triangle/angle comparison are used as such. Aggressive arXiv/GitHub/2025--26 primary screening Dec25 for weak hyperbolic unbounded domains and Klein pullback barriers found no equal-scope classification; direct named source remains open. This credits rather than reproves the Euclidean universal barrier and prior curved ball results.

Convention: F is C^3 on D with positive definite H=Hess F, closed epigraph in M times R (divergence at every finite boundary point), and |dF(v)|^2<=theta H(v,v). Write T=nabla H, derivative first. Weak SC is |T(v,v,v)|<=2 H(v,v)^(3/2); full SC bounds arbitrary three directions by 2 times product of H-norms. Scaling F by a positive constant changes these parameters in the usual direction. These are mathematical existence claims; no runtime claim for evaluating a Euclidean universal barrier of arbitrary oracle-defined domain.

## 1. Existence of an interior infinite ray in any unbounded convex domain

For hyperbolic space a direct Klein-model argument is sufficient: its image is an ordinary open convex subset of the Euclidean open unit ball. An unbounded hyperbolic sequence in D has a subsequence converging in the closed Klein ball to an ideal point z. Choose interior x0 and a Euclidean ball B(x0,delta) contained in D. For any fixed 0<=s<1, the Euclidean balls of radius (1-s)delta about (1-s)x0+s x_j are contained in D by convexity. For all sufficiently large j these contain a neighborhood of (1-s)x0+s z. Thus the entire straight segment to the ideal point, excluding endpoint, lies in D. This is the infinite hyperbolic geodesic ray (unit speed after reparametrization).

The corresponding statement holds in any finite-dimensional Hadamard manifold. To make clear why an interior ray rather than merely a ray in the closure exists, write C=closure(D), a closed convex set, and fix x in D. Compactness of the unit tangent sphere gives a ray gamma in C starting at x as a subsequential limit of segments to a diverging sequence in D. Let zeta be its forward ideal endpoint. For every y in a small ball about x contained in D, the ray toward zeta from y is in C: segments from y to gamma(t_j) are in C and converge locally to that asymptotic ray. Use the standard Hadamard asymptotic-ray continuity fact (unique rays to a fixed ideal endpoint from every start, continuous in the start). For fixed time t, the asymptotic flow map is a homeomorphism of M; inverse follows the unique complete geodesic toward zeta backward by t. Continuity of the inverse also follows from the continuity of forward directions and ordinary geodesic flow. Thus the image of the small open ball is an open neighborhood of gamma(t) in C. Finally interior(C)=D for open geodesically convex D: if p is interior to C, choose a tiny Euclidean-coordinate simplex surrounding p in a normal chart with all vertices in interior(C), then perturb them into D by o(simplex scale). Nested geodesic barycentric interpolation of these vertices is a continuous map from the ordinary simplex with image in D, uniformly differing from Euclidean interpolation by o(simplex scale) in that chart (geodesic equation with bounded smooth connection on the small compact coordinate set). The boundary map retains degree one about p because p has a fixed fractional margin from the Euclidean simplex boundary. Consequently p lies in the interpolation image, hence in D. This proves interior(C)=D and gamma(t) in D. The hyperbolic case uses only the simpler literal Klein proof above; the general Hadamard argument is needed only for the additional full-tensor pinched theorem.

## 2. Along an unbounded ray, transverse Hessian cannot grow fast enough

Let gamma(t), t>=0, be any interior unit-speed infinite ray. Put e=gamma', a=H(e,e)>0 and g=dF(e). By the gradient inequality (companion §1), a positive g at any point would force the reciprocal 1/g to hit zero at finite forward t; on an infinite ray impossible. Since g'=a>0, actually g<0 at every point. Set p=-g>0. Then
    p'=-a,    p^2<=theta a,   p(t)<=theta/t for t>0,
by integrating (1/p)'=a/p^2>=1/theta. In particular integral_t^(2t) a <=p(t)<=theta/t. Choose t_j in [2^j,2^(j+1)] with
    a(t_j)<=theta/2^(2j)<=4theta/t_j^2.                               (1)
Existence by integration and continuity. Also integral_0^infty a<=p(0)<infty.

In H^n take any parallel unit vector z perpendicular to e along gamma, and set b(t)=H(z,z)>0. The tensor identities of companion §2 hold along this arbitrary geodesic as identities in the constant-curvature tensor; no polar-coordinate special origin needed:
    T(e,z,z)=b', T(z,e,z)-T(e,z,z)=-g,
    Sym T(e,z,z)=b'-(2/3)g.
For any weak barrier, its diagonal cubic bounds the fully symmetric trilinear polarization by 6 sqrt(a)b on this triple (companion same exact polarization identity). Consequently
    b' <= (2/3)g+6 sqrt(a)b <=6 sqrt(a)b,                              (2)
where the sign g<0 is essential. Integrate and use Cauchy:
    b(t) <= b(0) exp(6 integral_0^t sqrt(a)) 
         <=b(0) exp(6 sqrt(t p(0))).                                 (3)
This is already subexponential in t. Indeed p(t)<=theta/t and a dyadic interval Cauchy bound even gives polynomial b(t)<=C t^(6sqrt(theta)/log 2), but the weaker explicit subexponential bound suffices.

For a FULL barrier in any Hadamard manifold, no curvature identity needed: T(e,z,z)=b' and full SC immediately gives b'<=2 sqrt(a)b. Hence (3) holds with constant 2 instead of 6, regardless of curvature sign. Uniformity over transverse unit vectors z follows by parallel transport and b(0)<=B0=||H_{gamma(0)}|| in the Riemannian operator norm. We use this uniform B0 because the forthcoming cone contains every small angular direction, not just one fixed plane.

## 3. Dikin cone forces unbounded inradius, contradiction

At p_j=gamma(t_j) take
    L_j=t_j/[8 sqrt(theta+1)],
    delta_j=min(1/10, 1/[4 L_j sqrt(B0 exp(6 sqrt(t_j p(0))))]).
For every unit tangent v making angle phi<=delta_j with e, decompose v=cos(phi)e+sin(phi)z with unit z perpendicular to e. Triangle inequality in H-norm, (1), (3) give
    ||L_j v||_H <= L_j sqrt(a)+L_j phi sqrt(b) <=1/4+1/4=1/2.
(The full case replace exponent constant 6 by 2 if desired, or keep upper 6.) Thus the entire closed radial cone at p_j of radius L_j and angular aperture delta_j lies in D. Indeed any first exit at distance d<=L_j would be a finite boundary point where the restricted barrier diverges; the one-dimensional Dikin inequality in companion §1 would force d sqrt(H(v,v))>=1, a contradiction. This argument uses only the geodesic SC of the barrier, not a local Euclidean shape assumption. We have L_j growing linearly in t_j, while log(1/delta_j)=O(sqrt(t_j)+log(t_j)).

Such a cone contains a large metric ball. In curvature -1 put q_j=gamma(t_j+L_j/2). For any x with d(q_j,x)<L_j/4, one has d(p_j,x) between L_j/4 and 3L_j/4 and angle alpha between ray to x and gamma at p_j at most pi/2. For the angular bound use hyperbolic law of cosines: for fixed alpha, the minimum distance from q at radial distance ell to a radial ray at angle alpha satisfies sinh(d_min)=sinh(ell) sin(alpha) if alpha<pi/2; if alpha>=pi/2, d_min>=ell. This follows directly by minimizing cosh(ell)cosh(s)-sinh(ell)sinh(s)cos(alpha) over s>=0. Hence here
    sin(alpha) <= sinh(L_j/4)/sinh(L_j/2) <=2 exp(-L_j/4)
for large L_j. Since alpha<=pi/2, alpha<=2 sin(alpha), so alpha<=4 exp(-L_j/4)<delta_j eventually. Thus B(q_j,L_j/4) is contained in the Dikin cone and in D. In a Hadamard manifold with sec<=-k<0, CAT(-k) comparison gives actual angle at p_j at most that of the constant-curvature -k triangle of the same side lengths. Rescale lengths by sqrt(k), yielding <=4 exp(-sqrt(k)L_j/4), which also beats delta_j. The same cone-to-ball argument applies.

Therefore an unbounded domain carrying such a barrier necessarily contains balls of arbitrarily large radii. For hyperbolic space, companion Theorem A prohibits fixed finite theta in ANY proper such domain even weak (and D=M itself is impossible by whole geodesic lines). For arbitrary negatively pinched Hadamard, companion Theorem B prohibits it for the full convention. This proves both obstruction claims. Not a claim that infinite-inradius domains exhaust all unbounded convex domains geometrically: the inclusion of balls was deduced from the barrier assumptions, so it also rejects unbounded thin cusps.

## 4. Every bounded convex domain in hyperbolic space has a full barrier

Let D be bounded in hyperbolic distance, with closure contained in a finite hyperbolic ball about a chosen point o. Use the Klein projective chart centered at o; D becomes an ordinary bounded open convex domain K in Euclidean unit ball, whose closure lies within |x|<=s<1. Credit its Euclidean universal barrier f, positive Hessian A=D^2 f, Euclidean mixed self-concordance, gradient |df(v)|<=sqrt(n) sqrt(A(v,v)) and divergence at Euclidean boundary. This is the classical n-parameter theorem of Lee--Yue (or any finite Euclidean SC parameter suffices). No assumption on smoothness of boundary K. The barrier is smooth inside K.

The Klein metric and Christoffel connection for curvature -1 are
    G_ij=delta_ij/(1-|x|^2)+x_i x_j/(1-|x|^2)^2,
    Gamma(w,v)=ell_x(w)v+ell_x(v)w,   ell_x(v)=<x,v>/(1-|x|^2).       (4)
These are literal formulas; direct Christoffel verification in the exact checker. On |x|<=s, ||ell||<=L=s/(1-s^2), ||D ell||<=L1 a finite constant depending only on s. In particular G dominates Euclidean metric. Regard f as function in hyperbolic chart. Its covariant Hessian is
    H_f(u,v)=A(u,v)-ell(u)df(v)-ell(v)df(u).                          (5)
Simply pulling back Euclidean barrier need not be geodesically convex: we add a quantified correction. In a Hadamard manifold q=d(o,x)^2 is smooth geodesically convex with Hess q>=2G. From (5) and Euclidean gradient condition, for any u
    H_f(u,u)>=A(u,u)-2 L sqrt(n) |u| sqrt(A(u,u))
            >= A(u,u)/2 -2 n L^2 |u|^2.
Set beta=n L^2+1 and F0=f+beta q. Then H0=Hess F0 is positive definite with
    H0(u,u)>= A(u,u)/2 + 2 |u|^2.                                   (6)
Here |u| is Euclidean coordinate norm. q and its first/third derivatives are bounded in coordinate norm on the compact |x|<=s, since q smooth up to and including origin and chart smooth everywhere there. Let N(u)=sqrt(H0(u,u)). In all remaining estimates use |u|<=N(u), sqrt(A(u,u))<=sqrt(2)N(u), and |df(u)|<=sqrt(2n)N(u).

Compute the covariant third derivative of f via (5) on constant-coordinate vector fields:
    T_f(w,u,v)=D_w H_f(u,v)-H_f(Gamma(w,u),v)-H_f(u,Gamma(w,v)),
    D_w H_f(u,v)=D^3 f(w,u,v) 
       -(D_w ell)(u)df(v)-(D_w ell)(v)df(u)
       -ell(u) A(w,v)-ell(v) A(w,u).                                (7)
Because the connection has the projective special form (4), for P=Gamma(w,u) one has
    |P|<=2L N(w)N(u),
    sqrt(A(P,P))<=|ell(w)| sqrt(A(u,u))+|ell(u)| sqrt(A(w,w))
                  <=2 sqrt(2)L N(w)N(u).
Thus by (5), Cauchy for A, gradient condition, and (6),
    |H_f(P,v)| <= C(n,L) N(w)N(u)N(v).
Same for the other correction. Every term of D_w H_f in (7) is likewise bounded by C(n,L,L1) times product N using Euclidean mixed SC and (6). DO NOT bound arbitrary Gamma by its Euclidean magnitude alone and then assume a uniform upper of A near boundary; the projective formula is what closes this potential instability. Adding beta T_q contributes only beta times compact uniform coordinate bound, again <= constant product N. Thus some finite explicit C3(n,s) gives |T_F0(w,u,v)|<=C3 N(w)N(u)N(v) on whole D, for arbitrary three directions. Similarly |dF0(v)|<=C1(n,s) N(v) by Euclidean gradient condition and compact dq. Set lambda=max(1,C3^2/4), F=lambda F0. Its covariant third derivative normalized by Hessian norm has coefficient <=2, and squared decrement <=theta=lambda C1^2. It is a FULL barrier. The Euclidean f diverges at every finite boundary point and bounded q cannot cancel it, so epigraph is closed. No ordinary coordinate precision assumption, no free evaluation algorithm for f. This construction establishes existence on every bounded convex D, and completes the equivalence because full implies weak and weak cannot exist on any unbounded D by §§1--3.

Hyperbolic positive curvature scale other than -1 follows by constant metric rescaling, with the same connection and self-concordance/decrement norms. No general variable-curvature bounded-domain existence claim is implied by (4).

## 5. Exact controls

The companion exact fixture already covers mixed polar/Ricci algebra, angular doubling lower, and full-tensor radius bounds. Here the exact checker additionally verifies the literal Klein Christoffels from metric differentiation and inverse, covariant Hessian and third formulas including projective correction terms, gradient absorption inequalities, rational Dikin cone and hyperbolic visual-angle bounds via exact integer/exponential-coordinate hyperbolic identities. These are exact local proof controls, not finite numerical substitutes for the analytic ray, ODE, or universal-barrier theorem. No hardware/timing claim, and the general unbounded full lower follows from the independently audited foundation theorem §§1--4.

