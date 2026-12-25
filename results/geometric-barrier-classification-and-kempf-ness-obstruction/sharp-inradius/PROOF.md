# Sharp quadratic weak self-concordant barrier obstruction in pinched negative curvature

Part of the [barrier classification and obstruction packet](../README.md). Cross-references by proof name: [foundation](../foundation/PROOF.md), [hyperbolic-existence](../hyperbolic-existence/PROOF.md), [thin-diameter](../thin-diameter/PROOF.md), [curved-projection](../curved-projection/PROOF.md), [invariant-spd](../invariant-spd/PROOF.md), [invariant-symmetric](../invariant-symmetric/PROOF.md), [kempf-ness](../kempf-ness/PROOF.md).

December 25, 2026. **Removes the remaining logarithmic gap for weak along-geodesics self-concordance, for every proper geodesically convex domain in every negatively pinched Hadamard manifold.** This strengthens the April 2026 open-question resolution in the companion foundation (which gave R²/log R for hyperbolic domains), goes beyond the October 2026 Jin full-tensor-only hyperbolic-ball result, and gives optimal radius order even when only diagonal third derivatives are assumed. No symmetry of barrier, domain or ambient metric is needed. It also excludes all unbounded convex domains carrying finite WEAK barriers in general negatively pinched Hadamard manifolds, including thin cusps. General numerical optimization geometry, not an ordinary matrix multiplication exponent, all-algorithm iteration lower bound, or hardware claim.

## Results and exact literature scope

Let M be a finite-dimensional Hadamard manifold of dimension at least two with -K<=sec<=-k<0, and let D be nonempty proper open geodesically convex. Suppose F is C³ with positive definite H=Hess F and closed epigraph in M times R (diverges at any finite boundary point). T=nabla H in derivative-first slot. Assume ONLY
    |T(v,v,v)|<=2 H(v,v)^(3/2),     |dF(v)|²<=theta H(v,v).            (SCg)
Then for ANY radius R of a ball included in D,
    theta >= c(k,K) R²,                                              (A)
with c(k,K)>0 independent dimension, manifold, domain, ball center and barrier. For hyperbolic constant curvature -k this is theta>=c k R² with absolute c>0 by rescaling metric. No absolute covariant curvature derivative bound, outer radius, origin analytic-center or rotational symmetry required. For hyperbolic balls the older full upper O(1+R²) at curvature -1 gives exact quadratic asymptotic order even in this weaker notion. With strict negative pinching and bounded first covariant curvature derivative, the previously published Jacobi-energy repair gives O_{k,K,L}(1+R²) full barriers on metric balls, so radius exponent 2 is optimal there too. No optimal pinching dependence asserted.

B. No unbounded nonempty open geodesically convex domain in such negatively pinched Hadamard manifold admits any finite weak theta barrier. In hyperbolic space this is consistent with the previously proved complete iff bounded existence characterization. In general nonconstant curvature we still do not assert sufficiency on all bounded domains.

Prior gate direct Dec25: Criscitiello--Nieuwboer--Walter, *Negative curvature obstructs the existence of good barriers for interior-point methods*, https://arxiv.org/html/2604.07319v1 April2026 Corollary1.4 and following question, Corollary1.6 and following arbitrary geodesically convex question; their lower sqrt(R) applies weak SC. Their domain-shape extension via horoball intersections does not apply arbitrary convex sets. October14 2026 Kaiwen Jin, *Quadratic barrier parameters for hyperbolic balls*, AIM problem 540, https://github.com/MColbrook/AIM/blob/main/problems/540-hyperbolic-ball-barrier-parameter.md and https://clopen.solutions/OP-00354/, gives the FULL TENSOR hyperbolic-ball case; see the [October 14 manuscript](https://github.com/MColbrook/AIM/blob/24edaadc6bb272737d8da0745c662c992db07b22/research/solutions/540-hyperbolic-ball-barrier-parameter/paper/hyperbolic_ball_barriers.pdf). We credit that prior; this theorem proves the stronger weak arbitrary-domain quadratic order, on all negatively pinched Hadamard manifolds, by a different maximum-envelope slope growth argument. Fresh arXiv/GitHub/2025--26 primary search for weak quadratic hyperbolic barrier bound did not find a matching result; registry records full-only scope. HNW, *Interior-Point Methods on Manifolds: Theory and Applications*, FoCM July2026 DOI 10.1007/s10208-026-09756-8 Theorems1.4/1.6 gives existing hyperbolic ball upper. Their Ricci identity §3 and 1D Dikin/SC inequalities are credited, not new. Classical Hessian comparison, Cartan--Hadamard, and CAT(-k) angles used. Use independently audited foundation §§1/2 for scalar gradient, Dikin and cubic polarization (not its logarithmic lower); hyperbolic-existence §1 for interior-ray existence, §§2–3 for Dikin visual cone; thin-diameter §1 for the all-directions bounded-curvature Ricci estimate. The previously published [Hadamard distance-epigraph proof §5](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/ba344bfde0868325c5b87c7c216a8aab513aeef8/results/high-accuracy-matrix-means-and-geometric-optimization/hadamard/PROOF.md) provides pinched ball upper with bounded first derivative. These are geometric oracle statements only.

New key observation: a radial maximum envelope whose slope is not growing sufficiently over one CONSTANT length interval forces all points of its old maximizing ray to stay near the envelope. By convexity and Hessian comparison this bounds their tangential gradient, so curvature's Ricci term is dominated by the positive radial slope even in variable curvature (not only in constant-curvature model). The weak diagonal SC then forces tangential Hessian to grow. Tangential 1D Dikin lower at the midpoint violates the near-linear radial maximum envelope. It gives a constant relative slope increase when slope <1 and constant absolute increase thereafter, eliminating the logarithmic loss of angular average doubling intervals.

## 1. Interior gradient and Hessian estimates, maximum-envelope regularity

Fix o in D, choose actual R=dist(o,M\D)>0, finite since proper. Completeness and finite-dimensional metric properness give a nearest complement point p0 at distance R, and open B(o,R)⊂D. Proving bound at actual R suffices for any requested included radius. We treat R large enough for asymptotic argument (all small R absorbed in c(k,K) below).

First along a unit geodesic restriction f, h=f''>0, the gradient inequality gives |f'| <=theta divided by remaining length in the direction of sign f'. For positive f', integrate (1/f')'=-h/(f')²<=-1/theta forward; negative sign reverse. Thus inside B(o,R/2) every directional derivative in absolute <=2theta/R. Weak SC gives |(h^-1/2)'|<=1, hence h(t)>=h(0)/(1+|t|sqrt(h(0)))². In particular at any start of a geodesic with first finite boundary at distance R', h(0)>=(R')^-2, else derivative bound from below on h^-1/2 would keep f finite to boundary, contradicting divergence. This is the standard 1D Dikin fact. Integrating Hessian lower twice gives, along any unit direction and length l with local Dikin z=l sqrt(h(0)),
    f(l)>=f(0)+l f'(0)+omega(z),   omega(z)=z-log(1+z).
For 0<=z<=1, omega(z)=integral_0^z t/(1+t)dt>=z²/4. The same holds for opposite direction with opposite linear term. These are valid regardless of actual first derivative sign; only along-geodesic SC needed.

Define m(rho)=max_{|v|=1 at o} F(exp_o(rho v)), 0<=rho<R. The sphere compact and radial restrictions are C³ strictly convex, so m continuous and convex (maximum of convex radial functions). For any rho>0 it exceeds F(o), since choose radial direction with nonnegative initial derivative and use positive Hessian. Thus its right derivative m'_+(rho)>0 by convex secant inequality. At any rho>0 the right derivative is exactly the maximum radial derivative among radial directions maximizing F on the sphere. Elementary proof: choose any active direction for a matching lower bound on right difference quotient; for upper bound choose an active direction at rho+h, extract convergent subsequence as h->0, compactness and continuity make its limit active at rho, and bound the quotient above by that direction's own smooth radial difference quotient. Uniform first derivative continuity on compact radial annulus proves the formula. Thus one may pick an active radial direction with derivative exactly g=m'_+(rho); no differentiability of a maximum selector or even of m is imposed. All later bounds on m increments use convex one-sided slopes.

There is an initial slope lower independent of the location of minimizer: along radial ray to actual finite boundary p0, H_o(e0,e0)>=R^-2 by Dikin. Take either sign of e0 so initial F derivative nonnegative; inside B(o,R) both signs valid. For R>=2, along that sign up to t=1, h(t)>=R^-2/(1+t/R)^2>=1/(4R²) (monotonicity in initial h). Hence m(1)-m(0)>=1/(8R²), so convexity gives
    m'_+(1)>=1/(8R²).                                                (1)
No symmetrizing D or assuming dF(o)=0 is necessary.

For tangent geodesic starting at x of radius rho>=1 with direction z perpendicular to outward radial velocity e, its radial distance rho(l) obeys
    rho <= rho(±l) <= rho + C l² for |l|<=1,                           (2)
where C=max(1,(sqrt(K)coth(sqrt(K)))/2). Indeed distance is geodesically convex off o, radial derivative initially zero, and Hessian comparison gives Hess rho <=sqrt(K)coth(sqrt(K)rho) g_metric on tangent subspace (and zero radial slot). Along tangent geodesic radius never decreases from rho, so second derivative bounded by sqrt(K)coth(sqrt(K)). Integrate on both signs. No exact angular equal-radius relation in variable curvature is used.

## 2. A constant step forces radial maximum slope growth, even only SCg

Fix the constants
    Hlen=max(2C+2,384 C/k,2),
    eps0=min(1/(1024 Hlen), k²/(128 K² C Hlen)).
Here k,K are fixed curvature bounds, C as in (2), and Hlen is numeric geodesic length; eps0 is an absolute positive slope-increase coefficient depending only on pinching. We claim for every s>=1 with s+Hlen<=R/2,
    m'_+(s+Hlen) > m'_+(s) + eps0 min(m'_+(s),1).                    (3)

Suppose not, set g=m'_+(s)>0, q=eps0 min(g,1)>0. Then all slopes of m on [s,s+Hlen] are in [g,g+q]. Pick the active radial direction at s with derivative exactly g using §1, and continue the fixed radial ray. Write f(rho) for its restriction. Convexity of f and envelope comparison yield for 0<=t<=Hlen:
    f(s)+g t<= f(s+t)<=m(s+t)<=m(s)+(g+q)t,
    0<=m(s+t)-f(s+t)<=qHlen.                                        (4)
Moreover for t=Hlen/2 the forward radial secant to s+Hlen shows
    f'(s+t)<=(f(s+Hlen)-f(s+t))/(Hlen-t)<=g+2q.
Writing a=f'', fixed radial derivative g_t=f'(s+t)>=g and integrating up to midpoint gives
    integral_0^(Hlen/2) a <=2q,   integral sqrt(a)<=sqrt(Hlen q).    (5)
No bound on any single radial Hessian spike required.

**Tangential gradient control, valid in general variable curvature.** At any point x on fixed ray with t∈[0,Hlen/2], radius rho=s+t, take ANY unit tangential z (perpendicular to radial e). Follow geodesic in the sign of z giving positive derivative |dF(z)| for length l<=1. Convexity gives F(endpoint)>=F(x)+l|dF(z)|. By (2) endpoint radius <=rho+C l²<=s+Hlen, and (4) and m slope bound therefore imply
    l |dF(z)| <= q Hlen + C(g+q) l².
Choose l=sqrt(q Hlen/[C(g+q)])<=1 (q<=eps0 g). Then
    |dF(z)| <=2 sqrt(C q Hlen (g+q))
             <=2 sqrt(2 C eps0 Hlen) g <= (k/(4K)) g.               (6)
The last step uses definition eps0. This same bound holds for every unit tangential z, hence for the norm of the transverse component of gradient itself. This is why the argument is not limited to two-dimensional constant curvature, where the curvature commutator is automatically purely radial. We have controlled transverse gradient by proximity to the maximum envelope, not by an unjustified angular differentiation of a selector.

Fix any parallel unit z perpendicular to e along this radial ray segment, and b(t)=H(z,z)>0. Ricci identity in conventional Riemannian sign R(X,Y) Z=... with sectional <R(X,Y)Y,X>=sec gives
    T(z,e,z)-T(e,z,z) = - dF(R(z,e)z).
The radial component of -R(z,e)z is sec(z,e)*e. Its total norm is <=K (Jacobi operator of unit z on z⊥ selfadjoint with curvature bounds). Therefore the right-hand side <= -k g_t+K||grad_perp F|| <= -(k/2)g by (6) (in fact -3k/4). Also T(e,z,z)=b'(t) by parallelism. Fully symmetric part S of T has S(e,z,z)=b'+(2/3)(commutator), last two slots already symmetric. The weak diagonal cubic controls
    |S(e,z,z)| <=6 sqrt(a)b.
Proof: normalize e and z in positive H, use exact cubic polarization 6 S(x,y,y)=S(x+y)^3+S(x-y)^3-2S(x)^3 and H norms <=2 for sums, no H-cross orthogonality assumption. Hence on t∈[0,Hlen/2],
    b' >= (k/3)g-6 sqrt(a)b.                                       (7)
Integrate scalar linear inequality, discard positive initial b, and use (5):
    b(Hlen/2) >= (k g Hlen/6) exp(-6 sqrt(Hlen q))
                 >= (k Hlen/12)g >=32 C g.                          (8)
Here Hlen q<=Hlen eps0<=1/1024, exponent absolute <=6/32<log2, and Hlen>=384 C/k. This is forced transverse Hessian growth on a ray nearly tracking the envelope.

**Contradiction via an actual tangent geodesic at midpoint.** At x of radius rho=s+Hlen/2 choose that parallel z, b=b(Hlen/2), and length l=min(1,1/sqrt b). Its normalized tangential Dikin length is <=1. Both endpoints ±l lie in B(o,R) by (2). The scalar Taylor/Dikin lower of §1 at ±l, then average to cancel the initial linear derivative:
    [F(endpoint+)+F(endpoint-)]/2 >= F(x)+ b l²/4.
On the other hand both endpoint radii <=rho+C l²<=s+Hlen, and radial envelope monotone (indeed slopes in [g,g+q]), so each endpoint value <=m(rho)+C(g+q)l². Using gap m(rho)-F(x)<=qHlen, and (8) with q<=g:
    b l²/4 <=q Hlen+C(g+q)l² <=q Hlen+(b/16)l²,
hence
    (3/16)min(b,1)<=(3/16) b l² <=q Hlen.
But b>=32 C g>=g, so left >=(3/16)min(g,1), and q Hlen=eps0 Hlen min(g,1)<= (1/1024)min(g,1). Contradiction. This proves (3). No full-tensor SC bound, no angular average of self-concordant functions, no smooth maximum branch, no radial symmetry of metric, and no numerical approximations.

## 3. Multiplicative-then-additive slope growth implies quadratic parameter

Iterate (3) on s_j=1+j Hlen up to s_j<=R/2. Start from (1), g_0>=1/(8R²). While g_j<1, (3) multiplies by at least 1+eps0, so g_j reaches 1 after at most O_{k,K}(log R) steps. Explicitly J=ceil(1/eps0) gives by Bernoulli (1+eps0)^J>=2; hence at most J ceil(log2(8R²)) steps. Thereafter every step increases by eps0. Total number of steps floor((R/2-1)/Hlen) is linear in R, so for sufficiently large R (threshold depending only on k,K), at least half the steps remain after first reaching 1. Thus
    m'_+(s_last) >= c(k,K) R.
Every active radial derivative in B(o,R/2) is <=2theta/R by §1, and the derivative formula for m transfers this upper. It follows theta>=c'(k,K) R². For bounded R below the fixed threshold, we can adjust constant using theta>=1 on any proper domain: along actual nearest-boundary ray, at radius t Dikin h(t)>=(R-t)^-2; integrate f'(t)>=f'(0)+1/(R-t)-1/R, compare positive f'<=theta/(R-t) and send t to R. This proves A for all R>0 with small enough c(k,K). For constant curvature -k, rescale metric by k so curvature -1 and included radius sqrt(k)R; SC/decrement inequalities invariant (same connection), giving absolute c k R². No optimal k/K ratio claimed for general pinching.

The crucial distinction from foundation is that slope growth now uses the MAXIMUM envelope and tangential finite displacement rather than average slope-doubling intervals with an integrated logarithmic loss. The argument is weak along-geodesics throughout, including full non-radial metrics via (6). In particular all earlier invariant symmetric-domain necessity obtained by restricting to negative-curvature root H² now enjoys exactly quadratic weak shape obstruction, complementing the constructive quadratic upper at each fixed symmetric space.

## 4. Every unbounded domain in arbitrary negative pinching is impossible, even weak

The hyperbolic-existence classification proved no unbounded weak barrier in hyperbolic space, and no unbounded FULL in general pinched Hadamard. Combine new A with the already audited thin-diameter general Ricci Hessian estimate to obtain no unbounded WEAK in every pinched Hadamard.

Indeed unbounded open convex D contains an interior infinite ray (hyperbolic-existence §1 asymptotic flow). On it g=F'<0, p=-g<=theta/t, a=F''>0, integral_0^infty a<=p(0), as in hyperbolic-existence. Choose t_j∈[2^j,2^(j+1)] with a(t_j)<=4theta/t_j². Let B(t)=max unit z H(z,z), Q(t)=sqrt B. Along any parallel unit z weak cubic polarization and general Ricci identity give b_z'<=6 sqrt(a)b_z+(2/3)K sqrt(theta B) by the curvature norm and gradient condition. Max envelope therefore Q'<=3 sqrt(a)Q+(K/3)sqrt(theta) a.e.; integrate
    Q(t)<=(Q(0)+(K/3)sqrt(theta)t) exp(3 sqrt(t p(0))).
This is thin-diameter §1 exact bound; no sign bound on transverse curvature commutator needed on arbitrary ray here. At t_j choose radial cone length L=t_j/[8sqrt(theta+1)], angle delta=min(1/10,1/[4LQ(t_j)]); H norm of L times its unit directions <=1/2, so whole cone inside D by Dikin. Log(1/delta)=O(sqrt(t_j)+log t_j)=o(L). In curvature <=-k the CAT(-k) visual angle of ball B(gamma(t_j+L/2),L/4) seen from gamma(t_j) is <=4 exp(-sqrt(k)L/4), exactly the comparison in hyperbolic-existence §3, so this ball fits in cone for large j. Thus D contains balls of unbounded radius. New A contradicts finite theta. If D were entire M, already impossible because of complete lines. This proves B. In general pinched curvature we still do NOT infer all bounded domains have barriers (existence positive only proved in our projective hyperbolic argument and various symmetric invariant classes).

## 5. Exact controls

The fixture verifies rational pinching Ricci sign/tangential-error budgets, optimized near-envelope tangent gradient algebra, tangent SC integral via certified log bounds, constant-step contradiction for arbitrary g and valid b, and initial/doubling/additive slope growth with exact integer envelopes at large radii. Existing foundation and hyperbolic-existence/thin-diameter controls cover 1D Dikin, polar Ricci identity and Dikin cone geometry. Tests are finite exact algebraic controls accompanying continuous proof, not sample-based assertions. The proof has received independent hostile review.

