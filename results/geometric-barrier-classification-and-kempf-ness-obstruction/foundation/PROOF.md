# Nearly quadratic lower bounds for geodesic self-concordant barriers on every convex hyperbolic domain

Part of the [barrier classification and obstruction packet](../README.md). Cross-references by proof name: [sharp-inradius](../sharp-inradius/PROOF.md), [hyperbolic-existence](../hyperbolic-existence/PROOF.md), [thin-diameter](../thin-diameter/PROOF.md), [curved-projection](../curved-projection/PROOF.md), [invariant-spd](../invariant-spd/PROOF.md), [invariant-symmetric](../invariant-symmetric/PROOF.md), [kempf-ness](../kempf-ness/PROOF.md).

December 25, 2026. **Resolves the explicit question following Corollary 1.6 of Criscitiello--Nieuwboer--Walter (arXiv:2604.07319v1, April 2026) extending their barrier obstruction from horospherically convex domains to arbitrary proper geodesically convex domains.** Moreover the parameter lower bound improves from order sqrt(radius) to radius squared divided by log(radius), even for the weaker geodesic-only self-concordance requirement. The logarithmic gap of this foundational proof is removed by [sharp-inradius](../sharp-inradius/PROOF.md); the earlier estimates and scalar/Ricci lemmas are retained here for the other proofs. A complementary full-tensor argument extends the October 2026 full-tensor hyperbolic ball result to arbitrary negatively pinched Hadamard manifolds and arbitrary convex domains. General numerical optimization geometry, not an ordinary matrix multiplication exponent or practical runtime claim.

## Theorems and equal-scope literature

Let a theta-barrier mean a C^3 function F on an open geodesically convex domain D, with positive definite Hessian H=Hess F, closed epigraph in the ambient manifold times R, and
    |dF(v)|^2 <= theta H(v,v).                                         (G)
The WEAK self-concordance convention requires
    |T(v,v,v)| <= 2 H(v,v)^(3/2),  T= nabla H.                         (SCg)
The FULL convention requires |T(u,v,w)|<=2 sqrt(H(u,u)H(v,v)H(w,w)). The covariant derivative is first slot. We prove:

A. For hyperbolic n-space of curvature -1, n>=2, any proper open geodesically convex D containing a ball of radius R has
    theta >= c R^2 / log(2+R)                                         (A)
for all sufficiently large R, with absolute c>0, even under (SCg). It is enough for the domain to have an interior point with distance at least R to its complement. No assumptions of bounded domain, horospherical convexity, rotational symmetry of the barrier, or analytic center at the ball center. In particular NO such barrier with finite theta exists on a domain of infinite inradius. The argument also covers rotationally symmetric negatively pinched Hadamard surfaces about the inner-ball center, with constant depending only on the two curvature bounds. The known full-tensor O(R^2) barrier for a hyperbolic ball is also a weak barrier, so (A) is a nearly sharp lower in the weaker class even for balls.

B. Suppose a finite-dimensional Hadamard manifold of dimension at least two has sectional curvature -K<=sec<=-k<0, and D contains a ball of radius R. Every FULL barrier on D satisfies
    theta >= k^2 R^2/(512 K),      R>=4/sqrt(K).                       (B)
No symmetry, outer radius, analytic center, or curvature-derivative hypothesis for this lower. In fact only positive Hessian, full SC and the gradient bound on the ball itself are needed, without boundary divergence. For fixed negative pinching and bounded first covariant curvature derivative, the independently established Jacobi-energy repair provides matching order R^2 ball upper; in constant curvature the upper is HNW's original construction. For symmetric spaces containing a totally geodesic copy of scaled hyperbolic plane through the interior ball center, both results transfer by restriction.

Literature checked directly Dec25: Criscitiello--Nieuwboer--Walter, *Negative curvature obstructs the existence of good barriers for interior-point methods*, https://arxiv.org/html/2604.07319v1, Sections 1.1, 2.3 and 4.1. Their Theorem 1.3 gives sqrt(r)*r/R for a ball-like domain between inner/outer balls about analytic center; Corollary 1.4 gives order sqrt(r) for a ball, Corollary 1.6 gives order sqrt(r) for any proper HOROSPHERICALLY convex domain containing an inner ball, and the next sentence explicitly asks whether the last extends to geodesically convex sets. Their results use the weak convention (SCg), as explicitly stated. Their symmetric-horoball intersection proof cannot replace horoballs with arbitrary supporting halfspaces while preserving a bounded comparable outer radius with a bounded number of reflections; distant supporting hyperplanes can leave ideal directions uncovered.

Aggressive search also found a newer directly relevant claimed resolution, Kaiwen Jin, *Quadratic barrier parameters for hyperbolic balls*, Oct14 2026 manuscript at AIM commit 24edaadc6bb272737d8da0745c662c992db07b22, https://github.com/MColbrook/AIM/blob/24edaadc6bb272737d8da0745c662c992db07b22/research/solutions/540-hyperbolic-ball-barrier-parameter/paper/hyperbolic_ball_barriers.pdf, AIM problem 540 status reviewed Oct15, https://github.com/MColbrook/AIM/blob/main/problems/540-hyperbolic-ball-barrier-parameter.md, and registry https://clopen.solutions/OP-00354/. The explicit scope is quadratic growth for FULL tensor SC on hyperbolic balls, without symmetry; the recorded proof synopsis uses a maximum on a geodesic circle and curvature-forced radial Hessian. This prior, though not a human-refereed paper, must be credited. Result B generalizes that mechanism and is NOT claimed as the original full-tensor hyperbolic ball solution. Result A is genuinely about the harder weaker lower and complete absence of domain-shape restrictions, not a renaming of the newer full-tensor bound. Direct primary and GitHub/arXiv/2025--26 searches for that general weak bound or arbitrary convex domain extension found no matching resolution, and the original source still explicitly has the open question. The quadratic upper is Hirai--Nieuwboer--Walter, *Interior-Point Methods on Manifolds: Theory and Applications*, FoCM July 2026 DOI 10.1007/s10208-026-09756-8, https://link.springer.com/article/10.1007/s10208-026-09756-8, Theorems 1.4 and 1.6. Use their exact derivative convention, Ricci identity (§3), and classical one-dimensional self-concordance inequalities. A perfect quadratic lower in the weak convention is NOT asserted, nor a new general curvature-only SC theorem.

## 1. Local one-dimensional consequences and no outer-ball requirement

Restrict F to any unit geodesic line segment, obtaining f with f''>0 and (f')^2<=theta f''. If f'(x)>0 and the interval extends at least d in that direction, monotonicity of f' and
    (1/f')' = -f''/(f')^2 <= -1/theta
show f'(x)<=theta/d by integrating up to distance d (as limit if its endpoint not in D). Negative signs follow by reversing the line. In particular if a ball of radius R about o is contained in D, then at any x of radius rho<=R/2 all geodesic directions have |dF(v)|<=2theta/R for unit v. This fact needs no analytic center or outer-ball bound.

Under (SCg) on the line, |(f''^-1/2)'|<=1. Thus
    f''(t) >= f''(0)/(1+t sqrt(f''(0)))^2,  t>=0.                      (1)
If a finite forward boundary lies at R with f(t)->+infinity as t->R, then f''(0)>=R^-2: otherwise f''^-1/2(t)>=f''^-1/2(0)-t gives a uniform finite upper bound on f'' up to R, contradicting divergence. This is the one-dimensional Dikin argument, credited.

Sum of two weak theta-barriers on their open intersection is a weak 2theta-barrier: diagonal third derivatives add, H1^(3/2)+H2^(3/2)<=(H1+H2)^(3/2) for each direction, and scalar gradient inequality by Cauchy. The epigraph is closed because each original function is bounded below on any bounded subset of its domain by the geodesic supporting-plane inequality at an interior point, so a summand diverging at a finite boundary cannot be canceled by the other. The same holds for full barriers if needed.

For Result A, initially let o be a center of an included ball of radius R_req. On H^2, the maximum radius R of centered open balls lying in D equals dist(o,M\D), finite since D is proper; completeness and proper metric compactness ensure a nearest complement point q actually exists. Then R>=R_req. For n>=2 restrict first to a totally geodesic plane through o and q (n=2 is literal), where the centered ball radius and nearest boundary remain exactly R and restricted F obeys identical assumptions and theta. Hyperbolic central inversion I about o is an isometry. On D0=D intersect I(D) use F0=F+F composed I. D0 is geodesically convex, proper, still contains B(o,R) and q is still a limit boundary along its original radial geodesic. F0 is a weak Theta=2theta barrier with dF0(o)=0. This single reflection does NOT claim an outer radius bound; the proof only uses B(o,R) and q. We henceforth work with F0 in Sections 2--3 and use Theta.

## 2. Polar covariant identity controlling weak SC

Write rho=d(o,x) and angular coordinate phi in H^2, metric d rho^2+sinh(rho)^2 d phi^2. Let e=partial_rho and z=sinh(rho)^-1 partial_phi be the orthonormal frame. e and z are parallel along radial rays. Put
    g= e F0,    a=H(e,e)=partial_rho g,    b=H(z,z).
For rho>0, g>0 since g(0,phi)=0 and a>0 on each ray. Write c_r=coth(rho). Covariant Hessian is
    b=c_r g+ F0_(phi phi)/sinh(rho)^2.                                (2)
Consequently angular averages (normalized uniform measure, indicated by bar) obey
    B(rho)=bar b=c_r bar g=c_r G(rho),
    G'=bar a>0.                                                       (3)
In particular B<=2G on rho>=1. All averages are at a fixed rho inside the complete centered ball. No attempt to average self-concordant barriers and preserve their SC constant is made; instead we average exact scalar inequalities below.

In this frame the Ricci identity, using sectional curvature -1, is
    T(z,e,z)-T(e,z,z)=-g,
    T(e,z,z)=partial_rho b.                                           (4)
For an explicit verification without sign conventions, write a general rotational polar metric d rho^2+S(rho)^2 d phi^2, with c=S'/S and K_sec=-S''/S. Then coordinate Christoffel symbols Gamma^rho_(phi phi)=-S S', Gamma^phi_(rho phi)=c. The coordinate Hessians are H_rr=F_rr, H_rphi=F_rphi-c F_phi, H_phiphi=F_phiphi+S S' F_r. The orthonormal T_rphiphi emerges by taking partial_rho H_phiphi-2c H_phiphi and dividing by S^2. The orthonormal T_phirphi is (partial_phi H_rphi-c H_phiphi+S S' H_rr)/S^2. Their difference is exactly (-S''/S)g. Thus (4) holds for the stated hyperbolic curvature and extends to rotational pinching.

Let Sym T be its fully symmetric trilinear polarization; last two slots of T already agree. At each point SCg bounds the diagonal polynomial of Sym T. Normalize x=e/sqrt(a), y=z/sqrt(b) in the metric H. Each of x+y and x-y has H-norm <=2, even if the H-cross term is nonzero. The exact cubic identity
    6 Sym T(x,y,y)=Sym T(x+y)^3+Sym T(x-y)^3-2 Sym T(x)^3
has total absolute bound 16+16+4=36 by (SCg). Therefore |Sym T(e,z,z)|<=6 sqrt(a)b. By (4), Sym T(e,z,z)=partial_rho b-(2/3)g, whence
    partial_rho b >= (2/3)g-6 sqrt(a)b.                               (5)
This uses only diagonal SC, and recognizes rather than suppresses the non-symmetric Ricci term. In particular it must NOT substitute the full-tensor commutator bound for the weak model.

For each fixed angle u=b/g>0 and a=partial_rho g, (5) gives the scalar ODE inequality
    u'+alpha u >= 2/3,     alpha=6 sqrt(a)+a/g >=0.                   (6)
The ratio u has angular g-weighted mean exactly c_r by (2)--(3): bar(g u)/G=B/G=c_r<=2. This weighted identity, unlike unweighted averaging of SC functions, is the key.

## 3. Slope-doubling time bound, quadratic up to a single log

Assume R>=4. By Section 1 gradient inequality, at rho<=R/2,
    0<g(rho,phi)<=M=2 Theta/R.                                      (7)
At rho=1 we have an unconditional slope lower from the actual finite boundary q at R. The Hessian at o has some eigenvalue >=R^-2, by the Dikin argument on the ray to q. Thus for an angle phi measured from a largest-eigenvector, radial h_v(0)>=R^-2 cos(phi)^2. Equation (1) integrated to t=1 gives
    g(1,phi)>= h_v(0)/(1+sqrt(h_v(0)))
              >= cos(phi)^2/[R^2(1+1/R)].
The last expression uses monotonicity of h/(1+sqrt(h)). Hence G(1)>=1/(4R^2). Positivity and finite radius make all ratios well-defined.

Consider ANY interval [s,t] within [1,R/2], L=t-s>0, on which the average slope does not grow by more than two:
    G(t)<=2G(s).                                                     (8)
The initial angular mass is weighted by g(s,phi). Call angles good when g(t,phi)<=3g(s,phi). Since slopes are nondecreasing pointwise, bad angles have g(t)-g(s)>2g(s), so the total weight of good angles is at least G(s)/2 from (8). This does not claim uniform pointwise slope comparability.

For a good angle, Cauchy and (7) bound the integrated alpha in (6) by
    A= integral_s^t alpha
      <=6 sqrt(L(g(t)-g(s)))+log(g(t)/g(s))
      <=6 sqrt(2 L M)+log 3.                                         (9)
We use a simple integral lower bound for any positive u satisfying (6). Partition the interval into p<=1+A consecutive subintervals each of alpha-integral at most one (take p=max(1,ceil A)). On any piece [l,r], integrate the linear inequality:
    u(x)>=u(l)e^(-integral_l^x alpha)+(2/3) integral_l^x e^(-integral_y^x alpha)dy
         >= (2/3)e^-1(x-l).
It follows by Cauchy on the piece lengths that
    integral_s^t u >= sum (r-l)^2/(3e) >= L^2/[3e(1+A)].             (10)
No constant-coefficient approximation, independence of alpha, or stochastic assumption used.

Average only these good angles using b=g u>=g(s)u. With (3), (8), (9), (10) this gives
    G(s) L^2/[6e(1+log3+6 sqrt(2 L M))]
        <= integral_s^t B(rho)d rho
        <= 2 L G(t) <= 4 L G(s).
Cancel G(s)L>0:
    L <=24 e(1+log3+6 sqrt(2LM))
      <=216+648 sqrt(L M)
      <=216+L/2+(648^2/2) M.
We used e<3, log3<2, sqrt2<3/2. In particular L<=2^19(1+M). Every slope-doubling interval obeys this uniform length bound, though the good sets may differ between intervals.

Greedily partition [1,R/2] into intervals ending when G first doubles, or at R/2 if sooner. Continuity and strict monotonicity give at most
    J<=1+log2(G(R/2)/G(1))<=1+log2(8 Theta R)
intervals (including the possibly partial last interval). If Theta>=R^2 the desired bound is already proved. Otherwise J<=4+3log2 R<=7 log2 R. As R>=4, R/2-1>=R/4. The uniform interval bound therefore gives
    R/4 <= 7 log2 R * 2^19(1+2 Theta/R).
For sufficiently large R (absolute threshold), this implies
    Theta >= c R^2/log(2+R),
and theta=Theta/2, proving A. The function R^2/log(2+R) increases for R>=1, so the estimate at actual nearest-boundary radius R transfers to any requested included radius R_req. If a proper domain contains arbitrary large balls, apply this to each: no fixed finite theta works. If D were the whole space, the gradient inequality alone on every complete line forces f'=0, impossible with positive f''. Thus no overlooked infinite outer domain or unbounded inradius case.

For a rotationally symmetric surface about o under -K<=sec<=-k<0, central angular shift by pi is an isometry. The same proof applies with S(rho), K_sec in (4), b'= partial_rho b, and sym inequality b'>=(2k/3)g-6sqrt(a)b. Hessian comparison gives S'/S<=sqrt(K)coth(sqrt(K)rho), uniformly bounded by a fixed constant for rho>=1. Thus the coefficient 2/3 in (6), angular factor 2 and numerical constants in (9)--(10) change only by factors depending on k,K. All Dikin, gradient and doubling estimates then give c(k,K) R^2/log(2+R), with no separate curvature derivative bound. Higher-dimensional rotationally symmetric analogues follow by meridian-plane restriction when these are totally geodesic. Scaling curvature -1 to -k gives the corresponding radius in curvature units.

## 4. Sharp full-tensor lower on any pinched Hadamard manifold

This section explicitly generalizes the maximum-circle commutator mechanism of Jin's October 2026 full-tensor H^2-ball solution (not claiming the ball special case as new).

Let o be the center of any included B(o,R), in a general Hadamard manifold with sec between -K and -k<0, dimension>=2. No symmetrization, minimum, or closed boundary needed in this local argument. Set m(rho)=max over unit directions v at o of F(exp_o(rho v)), rho>=0, well-defined and continuous by compactness of the sphere. Each radial restriction is strictly convex, so their upper envelope is convex. For rho>0, m(rho)>F(o) (choose an initial direction with nonnegative derivative and use positive Hessian). At any maximizing point x of radius rho, the outward radial derivative g=dF(e_r)>0 by the radial convex secant inequality, and all spherical tangential derivatives vanish. With an arbitrary unit tangential z, the Hessian of the restriction of F to the geodesic sphere is nonpositive on z. The second fundamental form of the sphere equals Hess rho, so
    b=H_F(z,z)<=g Hess rho(z,z)<=g sqrt(K)coth(sqrt(K)rho)              (11)
by the usual Hessian comparison. Put a=H_F(e_r,e_r)>0. Since the actual gradient of F is purely radial at x, the covariant commutator pairing R(z,e_r)z with dF has magnitude |sec(z,e_r)|g>=k g. FULL SC bounds each term by 2 sqrt(a)b. It follows
    k g <=4 sqrt(a)b <=4 sqrt(a)g sqrt(K)coth(sqrt(K)rho).
For rho>=rho0=1/sqrt(K), coth(sqrt(K)rho)<=2, hence every maximizing radial restriction has a>=a0=k^2/(64 K).

This forces the envelope m itself a0-strongly convex on [rho0,R/2], even with arbitrary changes of maximizing directions. For any a'<a0, if m(rho)-a' rho^2/2 were not convex on this interval, it would exceed a secant at an interior point; subtract that secant and choose an interior maximum. A fixed maximizing radial function at this point, minus the same quadratic and secant, lies below the envelope and touches at the local maximum. Its second derivative there would be <=0, contrary to a>=a0>a'. Let a' increase to a0. This proves convexity after subtracting the quadratic and does not assume differentiability of a maximum selector.

Since m is convex, m(rho0)>m(0) implies its right derivative at rho0 is nonnegative. Strong convexity gives later one-sided slopes >=a0(rho-rho0). On the entire interval, the radial gradient bound of Section 1 gives each radial restriction Lipschitz constant <=2theta/R and hence also the maximum. Sending rho to R/2 proves
    2 theta/R >= a0(R/2-rho0) >= a0 R/4
for R>=4rho0. Therefore theta>= k^2 R^2/(512K), as asserted.

For curvature -1 this quadratic lower has the known H^2-ball optimal order, and extends to ALL proper geodesically convex domains by a genuinely local mechanism: no finite outer-ball comparison required. It even extends to all pinched Hadamard manifolds as above. Independently of this lower, for fixed k,K and bounded first curvature derivative L the preceding Jacobi-energy estimate (verified public release https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/ba344bfde0868325c5b87c7c216a8aab513aeef8, Hadamard proof Section 5) constructs full barriers for balls with parameter O(1+R^2) at fixed k,K,L. Thus radius exponent 2 is optimal in that matched class; this is a geometric oracle result, not a bit-work assertion for arbitrary metric inputs.

Restriction to an actual totally geodesic H^2 of fixed curvature through o preserves Hessian, third covariant derivative in tangent directions, gradient condition and closed epigraph relative to that plane. If the intersection domain contains a full plane, its restriction is impossible by the first-derivative bound on whole lines. Otherwise use actual nearest boundary in the plane for A, at least R_req, or directly B. This is also a route to matrix geometric domains with known such plane; no arbitrary flat-only Hadamard obstruction claimed.

## 5. Exact controls and limits

The accompanying checker uses only rational arithmetic for the Ricci commutator from literal Christoffel and Hessian terms on generic rotational polar jets, angular averaging of independent Fourier coefficients, exact cubic symmetrization, Dikin initial slope guard, weighted good-angle estimates, partition and linear ODE integral comparators, and final Young inequality/length ledger. It also checks full-tensor constants and the strong-convex envelope mechanism on finite families of exact quadratics. These controls are reproducible algebraic tests accompanying the analytic proofs, not discrete substitutes for the continuous differential inequalities or an implementation solving arbitrary smooth geometry.

The new nearly quadratic weak bound is stronger than the original sqrt-radius lower and closes the requested extension to arbitrary convex domain shape. This foundational argument leaves a logarithmic gap to the full-barrier O(R^2) upper for balls; the sharp-inradius companion closes that gap by a different weak-SC argument. The strong case has quadratic order matched in hyperbolic space and fixed negatively pinched bounded-first-derivative ball class, with credit to the newer Oct14 full-ball result. The proof has received independent hostile review; see the sharp-inradius companion for the stronger removal of the logarithmic gap.

