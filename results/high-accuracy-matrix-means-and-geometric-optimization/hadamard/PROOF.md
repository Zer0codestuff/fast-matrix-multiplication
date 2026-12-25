# Curvature alone cannot imply self-concordance of squared distance: a dimension-free Jacobi-energy repair and high-precision geometric algorithms

December 25, 2026. **Answers negatively the other explicit self-concordance question in Hirai--Nieuwboer--Walter's July 2026 FoCM paper (Footnote 8, Section 1.3), even in dimension two, and establishes the complementary positive radial compatibility theorem under first-order curvature control.** The new criterion enables the geometric-median distance-epigraph barrier and compatible barycenter path-following throughout variable-curvature Hadamard geometry. The result complements the [PD(n) compatibility and compact Karcher theorem](../positive-definite/PROOF.md). This is a geometric oracle iteration result, not a new ordinary MM exponent or practical runtime measurement.

Let M be a finite-dimensional complete simply connected smooth Riemannian manifold of nonpositive sectional curvature, p0 a point, r=d(x,p0), f=d(.,p0)^2, g=d(.,p0), H=Hess f, T=nabla³ f (derivative direction first). At r>0 put A_u=H(u,u)-2 dg(u)^2>=0. We prove:

**Negative boundary.** There is a smooth complete simply connected surface with sectional curvature in [-3/8,-1/8] for which no alpha>0 makes f alpha-self-concordant, EVEN ALONG GEODESICS, for a fixed base point. Already across metrics in this curvature interval the normalized diagonal third derivative can be made arbitrarily large at a fixed finite radius. Thus the proposed curvature-only C/kappa assertion is false, not merely an unknown constant or dimension factor. There is also one smooth complete nonpositively curved surface with uniformly bounded curvature AND uniformly bounded covariant curvature derivative, for which the normalized diagonal third derivative grows at least c r² along a sequence r→infty. A further variant has bounded geometry of EVERY derivative order and still no global SC; with first m curvature derivatives bounded the coefficient can grow at least r^(2/m) (§2.3). Uniform negative pinching or some other structure is necessary for a general global theorem with only first-order bounded geometry; flat directions themselves are not claimed an obstruction.

**Positive repair.** Suppose -kappa<=sec<=-k<=0 and let L bound the multilinear operator norm of nabla Rm, i.e. |(nabla_v Rm)(x,y,z,w)|<=L |v||x||y||z||w|. If k>0 set rho=min(r,1/sqrt(k)); otherwise rho=r. Then, in every dimension,
    |T(w,u,u)| <= (8 kappa rho+L rho²) |w| A_u
                 +20 kappa rho |u| sqrt(A_u A_w).                 (R)
At p0, T=0. With globally bounded second curvature derivative L2, the L rho² term can also be replaced by sqrt(2L2) rho, a sharp radius-linear repair under second-order bounds (§4.2). In particular with k>0 a global dimension-independent radial compatibility constant O(kappa/sqrt(k)+L/k) holds, yielding squared-distance self-concordance and a distance-epigraph barrier. For k=0 the uniform radius-D coefficient is O(kappa D+L D²); the r² order of its L term is unavoidable in general, as the second counterexample proves at fixed absolute kappa,L. At fixed pinching the dependence on L cannot be uniformly sublinear; the first family has derivative-norm bound O(N) and normalized third derivative Omega(N). No exact optimal numerical constants asserted. The estimates use the residual radial Hessian (not just a metric third-derivative bound), which is the form needed for HNW's distance epigraph barrier.

**Pinching-free global positive repair.** If the curvature operator is nonpositive and sectional curvature derivatives obey the relative potential bound (RD) in §4.1 with constant L_rel, then (R') holds with global coefficients 2 sqrt(kappa)+L_rel and 6 sqrt(kappa). No positive lower curvature magnitude required, covers locally symmetric Hadamard spaces intrinsically, including flat directions. This is stronger than absolute derivative control in weak pinching and not contradicted by §2.2.

**Optimization.** For a data set of m points in M, a>=max(1,diameter), let D=2a and q=min(D,1/sqrt(k)) for k>0, q=D otherwise. Put beta=(28 kappa q+L q²)^2+a^-2. Then a smooth explicit barrier on each distance epigraph (in the domain r<2a) is
    B_beta(x,R,S)=-log(RS-d(x,p0)^2)+beta d(x,p0)^2.
It is strongly 1/256-self-concordant and has uniformly bounded scaled decrement squared O(1+beta a²) on that distance range. Thus the weighted geometric median to additive eps can be computed with O(m(1+beta a²)) initial damped-Newton iterations and O(sqrt(m(1+beta a²)) log(m a(1+beta a²)/eps+2)) path-following iterations. The barycenter has analogous compatible central-path complexity on a known ball, with beta chosen using a bound on distances to all input points. In particular logarithmic dependence on requested objective accuracy and polynomial on the numeric radius, first-order curvature and pinching constants, without assuming constant curvature or symmetric-space embedding. These are geometric oracle iteration bounds (gradient/Hessian/exp/parallel-frame operations), not a universal finite-bit representation of an arbitrary smooth manifold. The separate prior PD(n) theorem supplies actual matrix finite-bit computation in its declared inputs.

## 0. Literature gate

Hirai--Nieuwboer--Walter, *Interior-Point Methods on Manifolds: Theory and Applications*, FoCM version of record July 7, 2026, DOI 10.1007/s10208-026-09756-8, https://link.springer.com/article/10.1007/s10208-026-09756-8; arXiv:2303.04771v2, FOCS23. Their Section 1.3, Footnote 8 in the actual 2026 final paper (and the corresponding discussion near pp.8--9 of the primary preprint) explicitly asks for a universal C/kappa self-concordance of squared distance on every Hadamard manifold with sectional curvature in [-kappa,0]. They prove self-concordance on PD(n) and Hadamard symmetric spaces (Thm5.15, Cor1.5) and stronger radial estimates in constant curvature (Thm5.16(iii)), and leave extending the distance-epigraph and barycenter compatibility beyond these settings for future work (§1.6 and §6.4). The Newton and path-following algorithmic framework is their work. The [positive-definite proof](../positive-definite/PROOF.md) addresses the PD(n) extensions using exact matrix-log frame identities; this theorem gives a different general-geometric obstruction and repaired curvature-based sufficient hypothesis.

Credit classical geodesic index form, second variation, Jacobi fields and sectional comparison. Lezcano-Casado, Oxford thesis *Geometric Optimisation on Manifolds with Applications to Deep Learning*, arXiv:2203.04794, Example 5.4.2 (a rotational metric on a cylinder with bounded zeroth-order and unbounded first-order curvature) and Theorems 5.4.13--14 (second differential of exp with derivative-curvature guard). That known curvature derivative obstruction is NOT a squared-distance SC counterexample on a complete strictly negatively curved simply connected surface, and does not provide our uniform radial-Hessian mixed estimate from endpoint index energy. Rentmeesters--Absil EUSIPCO11 Hessian of squared distance via endpoint Jacobi; Pennec, *Computing the differential of the Riemannian logarithm* (AOS DiffRiemannianLog), standard Hessian formula. Park--You, J Multivariate Analysis 2026 DOI 10.1016/j.jmva.2026.105653, product-manifold geometric medians and statistical stability, not these barriers. Criscitiello--Nieuwboer--Walter, *Negative curvature obstructs the existence of good barriers for interior-point methods*, [arXiv:2604.07319v1](https://arxiv.org/abs/2604.07319v1), Theorem 1.3 and Corollary 1.4, give radius-dependent lower bounds for barriers of geodesic balls, with a related pinched-curvature extension in Remark 4.1. Our bounds do not remove radius dependence or optimize that barrier parameter. Primary arXiv/GitHub/2025--26 searches for curvature-only squared-distance SC counterexamples and derivative-curvature radial compatibility found no equal-scope resolution; direct published open statement rechecked December 25. No priority claim solely from search. Not claiming the classical curvature-derivative obstruction itself is new. No hidden exact geometric oracle is used to infer finite-bit costs on an unspecified manifold.

## 1. Anisotropic polar metric: literal curvature and third derivative

On R² use global polar coordinates (r,theta) off origin and metric
    ds²=dr²+G(r,theta)^2 dtheta²,
where G>0 for r>0, smooth 2pi-periodic theta, and near origin use a smooth rotational metric with G'(0)=1 and G/r smooth even. The radial path length from the origin to (r,theta) is r, and every path length is >= the absolute radial change r, so d(origin,(r,theta))=r exactly. Any closed distance ball is in a bounded compact Euclidean-coordinate ball; since the metric extends smoothly positive definite at origin, completeness follows by Hopf--Rinow. Under K<=0 the simply connected surface is Hadamard. We do not merely give a local incomplete metric or presume the polar coordinates are a valid distance gauge.

The nonzero Christoffel symbols off origin are Gamma^r_{theta theta}=-G G_r, Gamma^theta_{r theta}=Gamma^theta_{theta r}=G_r/G, Gamma^theta_{theta theta}=G_theta/G. In particular the Gaussian curvature is
    K = -G_rr/G.                                                 (1)
Angular derivatives cancel exactly; this holds also for genuine theta dependence, not only a warped product. One can verify directly R^r_{theta r theta}=-(G_r²+G G_rr)+G_r². In orthonormal frame e_r=partial_r, e_theta=G^-1 partial_theta, with B=G_r/G, the connection along e_theta sends e_theta to -B e_r and e_r to B e_theta. The Hessian of f=r² is diagonal entries 2,2r B, and zero cross. Therefore
    H(e_theta,e_theta)=2r B,
    T(e_theta,e_theta,e_theta)=2r/G * partial_theta B.             (2)
Both directions equal and unit length, so this is a violation even for the definition along geodesics (the covariant derivative along an actual geodesic agrees at its initial tangent). Formula (2) also follows from the coordinate tensor derivative: before dividing by G³, T_theta theta theta=2r(G G_{r theta}-G_theta G_r). No θ-derivative bound on H follows from (1) alone.

For explicit uniform smooth perturbations, take q(x)=x phi(x), phi=exp(1-1/(1-16x²)) on |x|<1/4 and zero outside. This is C-infinity, q(0)=0, q'(0)=1, q''(0)=0. Global derivative bounds may be taken as
    |q|<=1, |q'|<=30, |q''|<=30000, |q'''|<=3*10^8.              (3)
For example with t=1-16x², h=1-1/t, one has |h'|<=8/t², |h''|<=160/t³, |h'''|<=4608/t⁴, and exp(-1/t)t^-j<=j^j. Use e<3, the first three exponential derivative product identities and |x|<=1/4. The resulting rational inequalities are replayed. Fix the literal epsilon0=2^-30. At any center R with shape a(r)=q(r-R) or q((r-R)/R), write G=S(r)(1+epsilon0 a(r) sin(N theta)), and b=S'/S. Then
    G_rr/G=S''/S + epsilon0 sin(N theta)(a''+2b a')/(1+epsilon0 a sin(N theta)).
    partial_theta B at theta=0 = epsilon0 N a'(r).               (4)
All metrics use ordinary smooth functions with positive G, explicit base and literal integer frequencies.

## 2. Two counterexamples, including bounded first-order curvature

### 2.1 Strict negative pinching; curvature-only SC fails even at fixed finite radius

Take S(r)=2sinh(r/2), which has derivative 1 at origin and equals the constant-curvature -1/4 model near origin. On any perturbation support r>=1, b<=2. By (3),(4) the perturbing curvature ratio lies within epsilon0(30000+120)/(1-epsilon0)<1/8 of 1/4. Hence uniformly K in [-3/8,-1/8], independent of N or center. First take a single annulus a=q(r-R), R=2 log 2>1. At its center and theta=0,
    H(e_theta,e_theta)=2R S'(R)/S(R),
    T(e_theta,e_theta,e_theta)=2R epsilon0 N / S(R).
The Hessian is fixed strictly positive, while T grows linearly with N. Thus no universal C/kappa self-concordance parameter at kappa=3/8, not even if one bounds the radial distance by this fixed R. For each fixed N all curvature derivatives are bounded; the global gradient norm of K on the annulus is O(N), with radial derivative bounded and all factors fixed. Consequently linear dependence of any valid normalized bound on a supplied L cannot generally be improved to sublinear at fixed pinching.

For the stronger single-manifold counterexample choose centers R_j=2j log 2, integers N_j=2^(8j), j>=1. The supports q(r-R_j) are pairwise disjoint, locally finite (spacing >1), and outside them use S. Define
    G(r,theta)=S(r)(1+epsilon0 sum_j q(r-R_j) sin(N_j theta)).
This is globally smooth and complete as §1. Curvature remains in the same interval. At each center theta=0, b<=1.5, S(R_j)<=exp(R_j/2)=2^j. Thus
    |T|/H^(3/2)>= 2 epsilon0 N_j/(3^(3/2) S(R_j) sqrt(R_j))
                       >= c epsilon0 2^(7j)/sqrt(j) -> infinity.
So even allowing alpha to depend on this fixed manifold cannot give a global positive SC constant for f based at origin. Both examples answer the exact HNW question negatively. The origin uses the correctly smooth derivative-1 hyperbolic radial factor, not a cone point.

### 2.2 Bounded curvature derivative is not sufficient for GLOBAL uniformity without strict negative pinching

Use S(r)=r+r³, which defines a smooth positive rotational metric at origin: in Cartesian coordinates the extra angular coefficient over Euclidean is ((S/r)^2-1)/r²=2+r² multiplying (-y dx+x dy)^2. Base curvature is -6/(1+r²). Choose radii R_j=4^j, j>=1 and frequencies N_j=R_j^5, integer. Use
    G(r,theta)=S(r)(1+epsilon0 sum_j q((r-R_j)/R_j) sin(N_j theta)).
Supports r in [.75R_j,1.25R_j] are disjoint, locally finite. On such an annulus with R=R_j>=4, derivative bounds |a^(h)|<=Q_h/R^h with Q from (3). Base b<=3/r<=4/R, |b'|<=6/r²+9/r²<30/R², and
    3/R² < S''/S=6/(1+r²) < 11/R².
Thus perturb correction has abs <=epsilon0 (30000+8*30)/(1-epsilon0)/R² <1/R². Curvature stays strictly negative, globally -6<=K<=0. In the annulus the radial derivative of base curvature has abs <=30/R³. Define F=a''+2b a'. Then |F|<=A/R², |F'|<=B/R³ where A=30240 and B=3*10^8+2*30*30+8*30000. Differentiate (4) exactly:
    |partial_r perturb| <= [epsilon0 B/(1-epsilon0)
                             +epsilon0² A*30/(1-epsilon0)^2] /R³ <1/R³,
    |partial_theta K| <= epsilon0 N A/((1-epsilon0)^2 R²).
Since G>=(1-epsilon0)(.75R)^3, the angular unit derivative has magnitude <=epsilon0 A*(64/27)/(1-epsilon0)^3 * N/R^5 <1. Outside annuli |grad K|<=12. Hence the covariant curvature tensor derivative has a fixed absolute bound, for example 20 in the multilinear unit-vector norm (in dimension two Rm=K times the parallel unit constant-curvature tensor). Every geometric assumption is literal on a single complete Hadamard surface. This avoids an argument that merely lets the curvature-derivative constant increase with the requested SC bound.

At each center theta=0, a'(R)=1/R, so by (2),(4),
    T(e_theta,e_theta,e_theta)=2 epsilon0 N/S(R)
                  =2 epsilon0 R^4/(1+R²) >=epsilon0 R²,
    H(e_theta,e_theta)=2(1+3R²)/(1+R²)<=6.
Thus the normalized diagonal third derivative grows at least epsilon0 R²/6^(3/2). At constant bounds kappa=6 and L=20 this establishes an Omega(r²) local necessary coefficient. In particular even bounded first-order curvature plus K<=0 is insufficient to imply *global* uniform squared-distance SC. This example does not have strict negative pinching, and is consistent with the positive theorem below.

### 2.3 Even bounded geometry of EVERY derivative order is not enough for global uniformity

There is a further strong distinction from the strict-pinching repair. In §2.2 use the SAME base S=r+r³, bump and disjoint radii R_j=4^j, but now N_j=j R_j³. On each annulus write s=(r-R_j)/R_j, phi=N_j theta. Then
    G=R_j³ m(s,phi,R_j^-2),
    m=((1+s)^3+R_j^-2(1+s))(1+epsilon0 q(s) sin(phi)).
On the compact domain |s|<=1/4, phi a circle, R_j^-2 in [0,1/16], m has uniformly positive lower bound and all partial derivative bounds of every fixed order. The connection coefficient b=R_j^-1 m_s/m and K=-R_j^-2 m_ss/m. In orthonormal frame the actual derivatives are R_j^-1 partial_s and (N_j/R_j³) m^-1 partial_phi=j m^-1 partial_phi. The only connection terms in tensor derivatives multiply by b. By induction on the derivative order h, each component of the h-th covariant derivative of K is bounded by
    C_h R_j^-2 (1+j)^h,
where C_h independent of j: coefficient functions are smooth uniformly bounded derivatives on the same compact set, each derivative or connection multiplication adds at most one factor O(1+j), and leaves the original R_j^-2 factor. In dimension two Rm=K times the parallel constant-sectional-curvature tensor, so the same bounds give every order of covariant derivative of Rm in metric norms. They are uniformly finite over j, for EACH fixed h. Outside annuli the base metric is smooth near origin and has rational decaying curvature/connection derivatives at infinity; all derivative bounds there are finite. The same negative curvature, origin and completeness arguments apply. By Cartan--Hadamard every injectivity radius is infinite. Thus this is a single Hadamard manifold of bounded geometry to all orders in the usual derivative/injectivity sense. Yet at annulus centers, (2) gives
    T(e_theta,e_theta,e_theta)=2 epsilon0 N_j/S(R_j)>=epsilon0 j -> infinity,
while the Hessian remains <=6. Even this strong bounded-geometry assumption does not replace pinching or another relative-curvature condition for a uniform SC constant. This does not claim uniform constants over the infinitely many derivative orders.

More quantitatively, for any FIXED integer m>=1, use R_j=4^(m j), N_j=R_j^(3+2/m) (literal integer powers). The same scaled-frame induction bounds each curvature derivative up to order m by C_h R_j^-2(1+R_j^(2/m))^h, uniformly for h<=m. The normalized diagonal third derivative grows Omega(R_j^(2/m)). For m=1 this is §2.2; for m=2 it proves sharp radius-linear lower even with a uniform second curvature derivative, matching the alternate upper in §4.2 below. This is not a claim that the radius exponent 2/m is a universal upper for m>2.

## 3. Exact endpoint third variation: keep endpoint residual energy, not radius-dependent norm comparison

Use convention R(X,Y)Z= nabla_X nabla_Y Z - nabla_Y nabla_X Z - nabla_[X,Y] Z, sectional R(X,Y,Y,X). Write f0=f/2 so H0 is Hess f0. Away from the basepoint take the unique geodesic gamma from p0 to x with unit tangent T along arc-length s in [0,r]. Endpoint Jacobi field J_u satisfies J_u(0)=0, J_u(r)=u, covariant equation J_u''+R(J_u,T)T=0. In fixed parameter t=s/r in [0,1] the speed is r. The classical index form gives
    H0(u,u)=r integral_0^r (|J_u'|²-<R(J_u,T)T,J_u>) ds.         (5)
Here and below prime means arc-length covariant derivative in an integral expressed with ds. The same identity with bilinear arguments follows by polarization.

We differentiate (5) at its endpoint in direction w, extending u by parallel transport along the endpoint variation and assigning geodesics from p0 to that varying endpoint. Use FIXED parameter t in [0,1] during differentiation; thus there is no moving-interval endpoint term or spurious derivative of r. Then the variation field along the geodesic is J_w. The covariant variation of dot gamma equals D_t J_w, and commuting derivatives yields
    nabla_variation D_t J_u = D_t nabla_variation J_u
                              +R(J_w,dot gamma)J_u.
All terms containing nabla_variation J_u cancel by the Jacobi equation in the index form: this variation is zero at both endpoints (p0 fixed, u transported parallel) and integration by parts kills the interior stationary variation. The remaining explicit product terms give, after conversion to s at the base geodesic,
    T0(w,u,u)= r integral_0^r [
        2<J_u',R(J_w,T)J_u>
        - <(nabla_(J_w) R)(J_u,T)T,J_u>
        - <R(J_u,J_w') T,J_u>
        - <R(J_u,T) J_w',J_u>
    ] ds.                                                       (6)
The signs correspond to the displayed curvature convention; absolute coefficient bound below would be unchanged by simultaneous curvature convention signs. We emphasize (6) is the true mixed covariant derivative: endpoint variation direction w need not equal u, and u is parallel at the endpoint. This variation is explicitly bounded via index energy rather than solving a perturbed Jacobi ODE with possibly exponential radius sensitivity.

Decompose into radial and transverse parts
    u=u_r T(r)+u_perp, J_u=(s/r) u_r T+U(s),
    w=w_r T(r)+w_perp, J_w=(s/r) w_r T+W(s).
The radial parts follow by Jacobi equation projected onto T and geodesic parallel transport; U,W and derivatives remain perpendicular to T. Put A0_u=H0(u,u)-dg(u)^2, and A0_w similarly. By (5) the transverse index energy is EXACT:
    A0_u/r = integral (|U'|² - R(U,T,T,U)) ds.
Consequently
    ||U'||_2 <= sqrt(A0_u/r),
    ||U||_2 <= rho sqrt(A0_u/r), rho=min(r,1/sqrt(k)) if k>0, else r,
and likewise for W. The second follows either from the lower curvature potential k|U|² or Poincare starting at U(0)=0, Cauchy and integration (constant at most r). In particular rho<=r. Also ||U||_infty<=|u_perp|<=|u| and ||W||_infty<=|w| by convexity of squared Jacobi norm in nonpositive curvature, since (|U|²)''=2|U'|²-2 R(U,T,T,U)>=0. These bounds are dimension-free and uniform in numerical curvature radius.

For use in (6), the multilinear operator norm of R is <=2 kappa from its sectional bound. One elementary polarization: B_y(x,z)=R(x,y,y,z) is a symmetric bilinear form with norm <=kappa |y|², by sectional bound. For unit x,y,w,z polarization in y,w bounds S1=R(x,y,w,z)+R(x,w,y,z) by 2kappa. Similarly S2=R(y,x,w,z)+R(y,w,x,z) bounded by 2kappa. First Bianchi and pair symmetries imply S1-S2=3R(x,y,w,z), so absolute <=4kappa/3<2kappa. This avoids an uncharged dimension factor in a tensor component estimate. Use c=2kappa below.

## 4. Term-by-term radial bound (R), no eigenframe or strict pinching needed for local radius bound

We bound (6) with the transverse energy. Every radial-only product listed as zero vanishes by ordinary curvature antisymmetries in the first or last slots. A radial Jacobi factor and its derivative have norms <=|u| and |u|/r (similar w). All L2 norms below are in arc-length ds.

First integrand 2<J'_u,R(J_w,T)J_u>. Radial part of J_w vanishes. When J'_u and J_u are both transverse, the integral after multiplying 2r has bound
    2r c |w| ||U'||_2 ||U||_2 <= 2c rho |w| A0_u.
When J_u is radial and J'_u transverse the bound is
    2r c |u| ||U'||_2 ||W||_2 <=2c rho |u| sqrt(A0_u A0_w).
When J'_u radial and J_u transverse the bound is
    2r c |u|/r ||U||_2 ||W||_2 <=2c (rho²/r) |u| sqrt(A0_u A0_w)
and rho²/r<=rho. Both radial vanish. This gives first coefficients 2c rho and 4c rho.

Curvature derivative term: both J_u slots must be transverse since nabla R retains algebraic curvature symmetries and the other slots are T. J_w may be radial but its sup <=|w| by Jacobi norm convexity. Hence bound
    r L |w| ||U||_2² <= L rho² |w| A0_u.
No hidden curvature derivative estimate inferred from sectional curvature.

Each of the last two integrands has one J_w' and two J_u slots. If J_w' radial, both J_u slots transverse (any other radial slot annihilates curvature), giving bound
    r c |w|/r ||U||_2² <= c rho |w| A0_u.
If J_w' transverse, both J_u radial vanish. In each of the at most three other terms, bound one J_u factor by |u| and the other TRANSVERSE factor by ||U||_2; W' by its L2 bound. Each costs
    r c |u| ||U||_2 ||W'||_2 <= c rho |u| sqrt(A0_u A0_w).
The two integrands together contribute at most 2c rho to first coefficient and 6c rho to second. Combining yields
    |T0(w,u,u)| <= (4c rho+L rho²)|w| A0_u
                          +10c rho |u| sqrt(A0_u A0_w).
Multiply f0,H0,T0,A0 by two to obtain (R) for f=d². At basepoint, f0 in normal coordinates centered there is exactly |v|²/2, gradient zero and connection Christoffels zero at the origin, hence third covariant derivative zero. No derivative regularity of distance itself is asserted at the basepoint; f is smooth and A residual may be omitted there since T=0.

Because A_u<=H(u,u) and H>=2 metric, (R) also gives the uniform SC bound whenever rho is bounded. In pinched case rho<=1/sqrt(k), coefficient has appropriate metric scaling: kappa ->kappa/c0, k->k/c0, L->L/c0^(3/2) after multiplying metric by c0. For k=0 and r<=D, the first-order derivative contribution L D² has the unavoidable radius order by §2.2. The proof does not assert every manifold without strict pinching fails (PD(n) and Euclidean special structure are important positive counterexamples) or that every choice of curvature norms is sharp in its constants. It supplies a general sufficient quantitative repair of the false curvature-only question and a radial estimate strong enough for optimizers.

### 4.1 A second, pinching-free GLOBAL repair using relative curvature energy

A complementary uniform estimate handles flat directions. In addition to sec in [-kappa,0], assume the curvature OPERATOR is nonpositive, meaning the bilinear form Q(x wedge y,z wedge w)=-R(x,y,w,z) is PSD on all two-forms (sectional nonpositivity alone is not this assumption). Assume the relative sectional-derivative bound for all tangent vectors
    |(nabla_v R)(x,y,y,x)| <= L_rel |v| Q(x wedge y,x wedge y).    (RD)
Here L_rel is inverse-length scale and (RD) is required even for zero sectional planes (no division by a zero curvature). Parallel curvature has L_rel=0. Then no strict negative pinching is needed; the GLOBAL dimension-independent radial estimate is
    |T(w,u,u)| <= (2 sqrt(kappa)+L_rel)|w| A_u
                      +6 sqrt(kappa)|u| sqrt(A_u A_w).             (R')
This repairs a different aspect of the weak-pinch example: absolute bounded derivative alone fails, but relative derivative with nonpositive operator suffices. We do not silently assume that every nonpositively curved manifold has nonpositive curvature operator.

Proof again from the exact mixed variation (6). For transverse Jacobi U,W write P_U=-R(J_u,T,T,J_u)=Q(U wedge T,U wedge T)>=0, and similarly P_W. By exact (5),
    ||sqrt(P_U)||_2 <= sqrt(A0_u/r),  ||U'||_2 <= sqrt(A0_u/r),  ||U||_2/r <= sqrt(A0_u/r),
with last by Poincare, and similarly W. For arbitrary wedge a wedge b, sqrt Q(a wedge b,a wedge b)<=sqrt(kappa)|a||b|. PSD Q now gives curvature Cauchy on the two wedge pairs, unlike the mere sectional bound used before.

For first term in (6) use its curvature pair (J_w,T), with sqrt Q=sqrt(P_W). Split J'_u=U'+(u_r/r)T. In the U' part, other wedge (J_u,U') has Q-root at most sqrt(kappa)|u||U'| by Jacobi sup. Integral bound 2sqrt(kappa)|u|sqrt(A0_u A0_w). In the radial derivative part, the radial component of J_u drops from the wedge, leaving Q-root <=sqrt(kappa)|u| |U|/r; Poincare gives the same bound. Thus first term contributes only 4sqrt(kappa)|u|sqrt(A0_u A0_w).

For the derivative-curvature term in (6), (RD) on pair (J_u,T) gives absolute <=r L_rel |w| integral P_U <= L_rel |w| A0_u.

Each of last two curvature terms contains pair (J_u,T), with root sqrt(P_U). If J'_w is transverse, bound other wedge root by sqrt(kappa)|u||W'|, integral cost sqrt(kappa)|u|sqrt(A0_u A0_w). If J'_w radial, the integrand is exactly up to sign (w_r/r)P_U. Thus its cost <=|w| integral P_U, and integral P_U<=min(A0_u/r,kappa r A0_u) by the energy and Poincare. Their minimum <=sqrt(kappa) A0_u even for r near 0 or infinity. Combining the two last terms proves coefficients 2sqrt(kappa) and 2sqrt(kappa); adding earlier terms yields (R'). Multiplication by two for f as in §4. No inverse curvature lower bound or distance radius enters this estimate.

This gives the same explicit barriers and logarithmic-precision geometric algorithms in §5 with C1=2sqrt(kappa)+L_rel, C2=6sqrt(kappa), wherever this alternate criterion holds. In particular every Hadamard symmetric space of noncompact type with its invariant metric has Q>=0 and parallel curvature. The standard Cartan bracket formula on m=k+p, R(X,Y)Z=-[[X,Y],Z] for tangent X,Y,Z in p and invariant metric yields Q(X wedge Y,Z wedge W)=< [X,Y],[Z,W]>_k with the positive metric on the compact algebra (minus Killing form, with compatible positive scale on each irreducible factor); hence Q is a Gram form. Euclidean factors have R=0 and products preserve this PSD curvature operator and parallelism. Thus (R') provides an intrinsic curvature-scale radial-corrected extension to the entire finite-dimensional Hadamard symmetric class, without requiring an embedding or strict negative pinching. The classical squared-distance SC theorem of HNW already addresses those symmetric spaces; the stronger residual estimate and distance-epigraph compatibility are the new contributions. The 2D weak-pinching example of §2.2 has Q>=0 but violates (RD) with a uniform L_rel, so it remains consistent with (R').

### 4.2 Sharper radius scale with two curvature derivatives (sharp in nonpositive curvature)

Suppose also the global multilinear norm of nabla² Rm is bounded by L2>=0. Curvature is nonpositive but may degenerate. Along a COMPLETE unit-speed geodesic with parallel unit x,y, the function p(t)=-R(x(t),y(t),y(t),x(t)) is nonnegative for all real t and |p''|<=L2. The classical Glaeser quadratic inequality follows here directly: the upper Taylor bound with t=-p'(0)/L2 gives |p'(0)|²<=2 L2 p(0). For L2=0 a nonnegative affine function on the whole line has zero derivative. Scaling all arguments gives
    |(nabla_v R)(x,y,y,x)| <= sqrt(2 L2) |v||x||y| sqrt(-R(x,y,y,x)).
Only global derivative bound along each complete geodesic is used; local truncated geodesics might not permit that Taylor step. Apply to the already derived term (6), with x=U transverse, y=T, v=J_w. The factor involving curvature derivative becomes
    r sqrt(2 L2) |w| integral |U| sqrt(P_U) ds
       <= sqrt(2 L2) rho |w| A0_u.
Here P_U=-R(U,T,T,U)>=0, its integrated bound is part of EXACT index energy (5), and ||U||_2<=rho sqrt(A0_u/r). Hence in (R) the coefficient L rho² can be replaced by min(L rho², sqrt(2L2) rho), when both derivatives available, or just sqrt(2L2) rho. The second coefficient unchanged. In k=0 case this gives O((kappa+sqrt(L2))D) local radial compatibility and the corresponding barrier bound §5. The second-order bounded example in §2.3 proves the order D necessary at fixed curvature/derivative constants. If using the nonpositive-operator alternate bound §4.1 but only an absolute second derivative, the same replacement bounds the derivative term while retaining the two sqrt(kappa) coefficients. This gives a continuous interpolation of the positive criteria; full bounded geometry alone still cannot yield global uniformity, by §2.3.

## 5. Explicit variable-curvature distance-epigraph barrier and compatible path following

For given bounded distance range 0<=r<=D, take uniform C1=8kappa q+L q² and C2=20kappa q with q=min(D,1/sqrt(k)) if k>0, else D. Take beta>0 with sqrt(beta)>=C1+C2 (e.g. beta=(C1+C2)^2+a^-2 for an outer radius a>=1). In pinched case one can also take uniform q=1/sqrt(k) for all r. Under §4.2 one can tighten C1 by the second derivative estimate, if available. Under §4.1 alternatively choose global C1=2sqrt(kappa)+L_rel and C2=6sqrt(kappa), hence beta=(8sqrt(kappa)+L_rel)^2+a^-2. More generally one needs a constant beta on the domain; do NOT differentiate a beta depending on the point.

Let scalar R,S>0, RS>f=d², Psi=R-f/S. Its negative Hessian is positive:
    -Hess Psi[u,u]=S^-1 [A_(u_X)+2(dg(u_X)-g u_S/S)^2],
with the smooth original expression in f at g=0. Hence epigraph domain geodesically convex and
    B_beta=-log Psi-log S+beta f,
    Hess B_beta[u,u]=A_u'²+B_u'²+C_u²+D_u²
where A'_u=dPsi/Psi, B'_u²=-HessPsi[u,u]/Psi, C_u=u_S/S, D_u²=beta H_f[u_X,u_X]. (A'_u and B'_u are not the radial Hessian residual A_u of (R).) Positive definiteness follows from beta>0 as before, and the barrier blows up on each finite boundary of its epigraph. If curvature assumptions are imposed only on a bounded geodesic domain, additional domain boundaries require their own barrier and/or affine restriction.

The same elementary product-rule estimate as for PD(n) applies, but we include constants explicitly. The third derivative of -log Psi in w,u,u is bounded by the sum of
    2|A'_w|A'_u²+|A'_w|B'_u²+2|A'_u|B'_w B'_u
    +|C_w|B'_u²+2|C_u|B'_w B'_u+|T_f|/(S Psi).
The -log S contribution is 2|C_w|C_u². From (R) and H_f>=2 metric, using B'_u²>=A_(u_X)/(S Psi), we get
    |T_f|/(S Psi) <= C1/sqrt(2 beta) D_w B'_u²
                        + C2/sqrt(2 beta) D_u B'_w B'_u,
    beta |T_f| <= (C1+C2)/sqrt(2 beta) D_w D_u².
Each resulting product of a single w-component and two u-components is bounded by sqrt(Hess B_beta[w,w]) Hess B_beta[u,u]. Sum of coefficients <32 by the choice of beta. Thus B_beta has the strong alpha=1/256 self-concordance inequality on the declared distance range. It is a strongly self-concordant barrier on the full epigraph when the estimate is global, and on the fixed-radius ball or bounded median domain after their declared restrictions/added barriers. Its differential has
    |dB_beta(u)|<=|A'_u|+|C_u|+sqrt(2 beta f) D_u
                  <=sqrt(2+2 beta f) sqrt(Hess B_beta[u,u]).
Therefore the 1-self-concordant scaled barrier B_beta/alpha has squared decrement <=512(1+beta f). Restrict S=R for a distance epigraph, or scalar R=S=a constant for ball barrier with known analytic center p0, using the induced geodesic connection (affine scalar restriction). These are explicit barriers in general variable-curvature geometry, not only a proof that some finite-radius Hessian bound exists.

Apply HNW's Theorems 3.18 and 4.17 as in the [PD(n) proof](../positive-definite/PROOF.md); briefly, for positive normalized weights, median domain d(x,p_i)<R_i<2a, a>=max(1,diameter). A minimizer can be taken in the closed convex hull, by Hadamard metric projection, and this hull lies in every closed radius-a ball around p_i. Hence the domain epigraph inf of c(x,R)=sum w_i R_i equals median inf. Sum the scaled restricted B_beta barriers for all input points and -log(2a-R_i) for their upper constraints. Uniform parameter theta=O(m(1+beta a²)), since all distances <2a; use beta from q=min(2a,k^-1/2) or 2a. A starting point (p_1,1.5a,...,1.5a) is strictly feasible, with distance-square slack >=1.25a² and upper slack a/2. Comparing its barrier value to the lower bound given by maximum slack and nonnegative beta f shows gap O(m(1+beta a²)), giving initialization iterations as in HNW. c linear, bounded range <=2a, so HNW Lemma 4.18 and Theorem 4.17 yield O(sqrt(theta) log((1+theta)a/eps+2)) path-following, in addition to the initialization. Unweighted version rescales eps and the objective simply.

For barycenter on known radius-a ball about anchor (a>=1) with strict slack containing the minimizer, let D>=a+max_i d(anchor,p_i). Use q from this maximum distance bound and the same beta for the ball barrier. Every summand's (R) implies the nonradial mixed compatibility of HNW Definition 4.8 with this scaled ball barrier Hessian, because Hess ball barrier >=2 beta metric times the scaling. Positive weighted sums preserve the needed inequalities by Cauchy--Schwarz. HNW Proposition 4.10 supplies uniform self-concordance of t objective + barrier, t>=0. The anchor is known center; HNW Theorem 4.17 gives O(sqrt(1+beta a²) log((1+beta a²)(1+D)^2/eps+2)) path-following iterations for objective error eps, since objective range on the ball <=D² (or D²/2). Thus even with variable curvature and no negative pinching, the method has polynomial dependence on numeric radii and logarithmic precision under first-order bounded geometry. These are oracle iteration counts only, and the [direct PD(n) compact finite-bit result](../positive-definite/PROOF.md) has its own stronger scale-independence. We make no unconditional statement for arbitrary noncomputable smooth metrics, nor for the general curvature-only class just disproven.

## 6. Exact reproduction scope

The checker performs rational arithmetic for the smooth bump derivative guards, actual polar Christoffel/Riemann/Hess/third tensor identities from generic jets, exact weak-pinching polynomial amplitude/gradient inequalities and unbounded-growth samples. Strict pinching uses centers 2j log 2 at which S,S' are exact rationals, with ln2 enclosed by a certified positive atanh-series tail. It also checks (6) against the independent direct model-space mixed Hessian derivative by exact affine-log polynomial arithmetic and proves the angular curvature-derivative term for variable polar profiles through exact polynomial integration by parts along a radial geodesic. Additional exact PSD wedge Cauchy checks and product-model radial-correction controls test §4.1 including flat directions. Literal integer exponent/frequency controls for all-order and fixed-order weak-pinch examples, and rational quadratic Glaeser bounds, test the §2.3/4.2 mechanisms. These finite exact controls complement the general analytic proof; not measurements, sampled curvature validation in place of (3),(4), or an implementation of the asymptotic geometric optimization method.
