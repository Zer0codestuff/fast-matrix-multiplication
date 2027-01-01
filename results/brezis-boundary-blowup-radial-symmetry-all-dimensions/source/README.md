# Full Brezis boundary-blow-up symmetry, all dimensions

**Theorem.** For every N≥2, let f∈C¹(R) be eventually nonnegative, F its eventually positive primitive satisfying Keller–Osserman ∫^∞ F(t)^(−1/2)dt<∞. Every classical solution Δu=f(u) in the unit ball of R^N with u→+∞ at every boundary point is radial about its center and has strictly positive radial derivative at every noncentral point.

This is the full Brezis conjecture, Costin–Dupaigne 1003.3578v1 Conjecture 1.6 (2010 separately posted v3, earlier 0901.4324v2 Conj. 1.5). No assumption on eventual f′ sign, magnitude, regularity, growth ratio or convexity besides those stated is imposed. The complete unrestricted planar slice was obtained earlier by our planar oriented-degree argument (immutable original c534658917a246afea0d99a449648d9f4884c67c2db540e4c319f8c0b359952d, published separately before this breakthrough). This new proof is dimension-free and subsumes that analytic compactness result without planar topology. Independent review pending. Pure scalar mathematical PDE, no numerical procedure or hardware claim.

The core is affine C¹ compactness for arbitrary nonnegative reactions with vanishing primitive oscillation. The exact pressure pseudo-gradient has a nonnegative div-curl compensated energy. A mixed target form with a tiny positive floor localizes this energy to large deviations. The all-scale harmonic compactness gives uniformly vanishing BMO mean oscillation; John–Nirenberg and the mixed tail energy make a harmonic correction contract the L² mean oscillation at every scale with nondegenerate mean. Summing center-mean changes rules out every hidden low-gradient pocket. Keller–Osserman then supplies a sequence of controlled-primitive annuli and finite-ball moving planes finish.

## 1. Local Lipschitz bound and harmonic compactness under small primitive

We first prove two elementary ingredients in every finite dimension. Suppose Δu=f(u), f≥0 on attained values, F'=f, normalize 0≤F≤ε on a ball B_R. Let q=|∇u|, n=∇u/q for q>0, P=q²−2F. On P>0 direct differentiation, with the convention H=D²u and Dn its ordinary derivative, yields
    ∇P=2q(∇q−fn),
    ΔP=2|H|²−2f²
        = |∇P|²/(2q²)+(2f/q)n·∇P+2q²|Dn|².             (1)
Indeed H=n⊗∇q+qDn, n·∂_i n=0 so this is a squared orthogonal decomposition. The formula can be used classically for f C¹ and u C³, or via weak second derivatives of P and smoothing. In the actual application every u is a classical solution with f C¹; interior Schauder gives C^{2,α}, then differentiate Δu=f(u) to obtain u∈W^{3,p}_loc for finite p from continuous bounded right-hand derivative. For the maximum argument P has continuous Laplacian given by (1), so the inequality at a local maximum holds by the usual mean-value formula / weak maximum principle. No f′ bound uniform in j is used.

A uniform local estimate is
    sup_{B_{R/2}} q ≤ C_N((osc_{B_R}u)/R+sqrt ε).        (2)
To see it choose M>0 at least osc u, A=min_{B_R}u−M (use the infimum if needed), v=u−A∈[M,2M]. Let η≥0 smooth cutoff supported in B_R, η=1 on B_{R/2}, with derivatives ≤C/R, C/R². At a positive maximum of η² P/v^β, β=1/4, one has
    L:=∇log P=β q n/v−2∇η/η
and by (1)
    0 ≥ (P/(2q²)−1)|L|²+(2f/q)n·L−β f/v
                       +β q²/v²+2Δlogη.
If qη≤(4/β)v|∇η| the desired bound at the maximum already holds. Otherwise the f terms equal f(β/v−4n·∇η/(qη))≥0. Since P/(2q²)−1≥−1 and |L|²≤2β² q²/v²+8|∇η|²/η², we get
    (β−2β²) q² η²/v² ≤ C(|∇η|²+η |Δη|).
Thus the maximum of η²P/v^β is ≤C M^(2−β)/R². On the half ball P≤C M²/R² and q²≤P+2ε. If no positive maximum q²≤2ε everywhere. Let M↓osc u (constant case trivial). This proves (2). All arguments localize away from q=0 where P>0.

**Harmonic compactness.** If u_j satisfy these equations with ε_j→0 on uniformly bounded attained ranges on each compact, and u_j converge locally uniformly to u, then u is harmonic. Since Δu_j≥0, u is subharmonic. For a strict lower smooth test φ at x₀ with |∇φ|≥m>0 and Δφ≥c>0 near contact, define a scalar increasing function Ψ_j by
    Ψ_j'(s)=sqrt(1+2(F_j(Ψ_j(s))−F_j(s₀))/m²),
    Ψ_j(s₀)=s₀.
Use it on a bounded interval containing all test values; for large j the displayed square root is bounded away from zero and Ψ_j→identity, Ψ_j'→1, Ψ_j''=f_j(Ψ_j)/m². If needed extend f_j≥0 from the attained closed interval to neighboring values with arbitrarily small extra primitive mass, matching continuous endpoint values (rapidly taper on a tiny width; locally C¹ extension if desired). Only equality of f_j at the actual contact value matters. Thus
    Δ[Ψ_j(φ+τ)]≥f_j(Ψ_j(φ+τ))+c/2
where tests apply. On a small closed contact ball, strict lower contact gives boundary margin. Sliding τ from a small negative parameter to a positive one gives first interior contact with u_j, impossible from the strict Laplacian inequality at equal values. This rules out every lower test of positive Laplacian and nonzero gradient. To handle zero gradient, replace a lower test locally by its strict lower quadratic with positive trace (subtract a tiny positive quadratic). It has a positive eigenvalue λ with unit direction e. Tilt by +δ e·(x−x₀) and take a minimum of the difference from u near the contact point. At this minimum xδ, necessarily e·(xδ−x₀)≥0 because original difference was nonnegative and could be zero at x₀. Hence tilted quadratic gradient in direction e is λ e·(xδ−x₀)+δ>0. Its trace stays positive, giving a forbidden lower test after a constant adjustment. Thus u is also superharmonic in viscosity sense and harmonic.

Consequently any sequence of these u_j with u_j locally uniformly tending to a nonconstant affine p·x+b has ∇u_j→p strongly locally in L²: for the nonnegative subharmonic error u_j−(p·x+b)+δ_j, multiply by cutoff squared times the error and integrate by parts. Explicitly ∫χ²|∇u_j−p|²≤4∫|∇χ|²|u_j−ℓ+δ_j|². By (2) gradients uniformly bounded on compact subdomains.

There is an important stronger all-scale consequence, used later. Fix compactly contained cube region and small r₀ whose neighboring cubes stay in a larger compact subdomain. For ALL subcubes Q_r(x) with such centers and 0<r≤r₀, their quadratic mean oscillation of ∇u_j tends uniformly to zero. If a sequence of violating cube sides stays bounded below, strong local L² convergence gives contradiction. Otherwise rescale u_j by r_j about center x_j, subtract central value and divide by r_j. Estimate (2) on the original larger domain gives uniform Lipschitz on all fixed rescaled balls. Any subsequence has an entire Lipschitz local-uniform limit. The rescaled reaction is r_j f_j(u_j(x_j)+r_j t), with primitive F_j(u_j(x_j)+r_j t), still oscillation→0. The just-proved compactness makes the entire limit harmonic; whole-space Lipschitz harmonic implies affine by standard harmonic derivative mean-value and Liouville. Strong L² gradient convergence on the fixed cube contradicts the violation. This supplies a uniform vanishing BMO seminorm; it is not itself a pointwise gradient estimate, as means may in principle drift slowly across many scales.

## 2. Exact dimension-free pressure and mixed target forms

For a single u define a=sqrt(max(q²−2F,0)) and G=a n on a>0, zero otherwise (real vector in this all-dim argument). It is continuous, |G−∇u|≤sqrt(2ε), and C¹ where a>0. Consequently G_j has the same strong local L² convergence and uniformly vanishing BMO seminorm as above. On a>0 set k=2F/q². Direct differentiation gives
    ∇a=(q/a)(∇q−fn),  div n=(f−n·∇q)/q,
    div G=k n·∇a,   ∂_i G_j−∂_j G_i=k(∂_i a n_j−∂_j a n_i).     (3)
In the identities indices i,j denote coordinates, not sequence labels.

Fix M₀>0 as the intended lower bound for a cube's mean magnitude and c₀=M₀/32. Let ρ be a smooth nondecreasing function zero on a≤c₀, one on a≥2c₀, with values in [0,1] and derivative bounded by C/c₀. Put g=aρ(a), Z=g n, extending by zero. This radial truncation is C¹ everywhere: on a≤c₀ it vanishes, and at its threshold the original a,n are smooth and the cutoff is flat. As g'=ρ+aρ'≥ρ when g>0, on this set
    div Z=k_g n·∇g,
    curl_ij Z=∂_i Z_j−∂_j Z_i=k_g(∂_i g n_j−∂_j g n_i),
    k_g=1−(1−k)g/(a g')∈[0,1).
At Z=0 all formulas with g,n are interpreted as zero energy. The exact nonnegative energy
    E=|DZ|²−(div Z)²−∑_{i<j}(curl_ij Z)²
     =(1−k_g²)|∇g|²+g²|Dn|² ≥0                              (4)
follows from |DZ|²=|∇g|²+g²|Dn|² and div/curl squared sum = k_g² |∇g|². On a≥2c₀, Z=G, k≤2ε/(2c₀)², hence E≥(1−k²)|DG|²≥0.9|DG|² for j large.

Let m be a constant vector, M₀≤|m|≤M₁ (uniform fixed upper bound). Define target distance d=|z−m|, τ=M₀/4, and choose smooth nondecreasing θ(d) zero for d≤τ/2, one for d≥τ, with |θ'|≤C/τ. For a small number 0<η≤1 put
    ψ(d)=η^(1−θ(d)),   Ψ(z)=ψ(|z−m|)(z−m).
The derivative W=DΨ is symmetric PSD with eigenvalues ψ and ψ+dψ' (radial), and 1≤||W||/ψ≤1+C log(1/η). This formula is also valid at d=0 since ψ=η constant there. Consider the flux
    T_ij=∂_i Z_j−δ_ij div Z.
Its spatial divergence is zero in distributions. Define
    E_Ψ=∑_{i,j} ∂_j[Ψ_i(Z)] T_ij.
If d≥τ then W=I and E_Ψ=E exactly by expanding squares. If d≤τ then |Z|≥|m|−τ≥3M₀/4>2c₀, so Z=G and |T−DZ|≤C_N k |DZ| by (3). Here DZ convention (DZ)_ij=∂_j Z_i. Hence
    E_Ψ = (W DZ):T
         ≥ ψ|DZ|²−C_N k(ψ+dψ')|DZ|²
         ≥ (1/2) ψ E                                             (5)
provided (ε/c₀²)(1+log(1/η)) is sufficiently small. In particular constant η=1 is admissible. Avoid taking η=0; the small floor is essential to preserve positivity in the transition.

Localize this exact energy using mixed target one-forms, not a bad-region ellipticity assumption. For i<j let
    α_ij=Ψ_i(z) dz_j−Ψ_j(z) dz_i.
Expanding coordinates shows E_Ψ=−∑_{i<j}(Z^*dα_ij)(∂_i,∂_j). Choose smooth radial χ₀(|z|), one for |z|≤2c₀, zero for |z|≥3c₀, with derivative ≤C/c₀, and replace α_ij by
    α'_ij=α_ij−d[χ₀(|z|)(−m_i z_j+m_j z_i)].
Its differential is unchanged. For |Z|≤2c₀, d=|Z−m|≥τ, Ψ=Z−m and α' pulls back to Z_i dZ_j−Z_j dZ_i. Radial terms cancel exactly in this expression; its norm is bounded by C g²|Dn|≤ C g sqrt(E)≤C |Z−m|sqrt(ψ E). For 2c₀≤|Z|≤3c₀ the truncation is identity (a=|Z|), E≥0.9|DZ|², d≥τ and the bounded correction has coefficients at most C |m| ≤C' d. For |Z|≥3c₀ the correction vanishes and |Z^*α'|≤C ψ d |DZ|≤C sqrt(ψ)d sqrt(ψ E). Combining the three regimes gives the single bound
    |Z^*α'_ij|≤C sqrt(ψ E) sqrt(ψ)|Z−m|.                (6)
The coefficient constants may depend on fixed M₀,M₁,N, not j,η. Any E at Z≤c₀ is zero as required. Integrating exact mixed minors by parts in x_i,x_j against compact cutoff ξ², or equivalently using weak pullback differentiation, gives
    ∫ξ² E_Ψ = 2∑_{i<j}∫ξ[(∂_iξ)(Z^*α'_ij)_j−(∂_jξ)(Z^*α'_ij)_i].
Only C¹ Z needed; use C¹ approximation of pullbacks and the ordinary distributional chain rule. Equations (5),(6) and Cauchy–Schwarz yield
    ∫ ξ² ψ(|Z−m|) E ≤ C∫ |∇ξ|² ψ(|Z−m|)|Z−m|².         (7)
This is the new mixed *tail-energy* mechanism, dimension-free. The exact correction is crucial near the cutoff: an uncorrected constant −m term would multiply possibly degenerate radial derivatives. Setting η=1 gives the ordinary nondegenerate energy estimate.

## 3. Quadratic relative tails and small divergence/curl

Work with a cube Q_r (side proportional to r, choice immaterial), contained in the compact region from Section 1. Write m=avg_Q G and e_r=(avg_Q |G−m|²)^(1/2), suppose |m|≥M₀. The uniform upper bound for gradients gives |m|≤M₁. For either radial cutoff at c₀ or at c₀/2 denote it by Z. Since its difference from G occurs only when a<2c₀≪|m|, pointwise |Z−m|≤C|G−m|. These two radial target functions are globally Lipschitz with fixed constants, so their BMO seminorms on all dyadic subcubes are ≤C δ_j, with δ_j→0 by Section 1. Consequently their quadratic tails have a uniformly small *relative* factor:
    ∫_Q |Z−m|² 1_{|Z−m|>t} ≤ o_j(1) |Q| e_r²         (8)
for each fixed t>0. The same holds for G. Here is why the relative, rather than absolute, estimate follows from the classical John–Nirenberg inequality. Set b=Z−m, λ=t/(4·2^N). For large j, avg_Q|b|≤C e_r<λ uniformly by vanishing mean oscillation. Take disjoint maximal dyadic subcubes Q_i with avg|b|>λ, so their averages are ≤2^N λ=t/4 and |Q_i|≤λ^(−2)∫_{Q_i}|b|² by Jensen. The set |b|>t is covered up to a null set by these cubes. On each, |avg_{Q_i}b|≤t/4, so vector John–Nirenberg (or coordinatewise scalar inequality) implies
    ∫_{Q_i∩{|b|>t}} |b|² ≤ C(t²+δ_j²) exp(−c t/δ_j)|Q_i|.
Sum and use the square Jensen bound. This proves (8), as does using the same argument for b=G−m. This is purely analytic dyadic decomposition, no actual sampling/selector procedure. Zero seminorm is constant, where the conclusion is immediate.

Choose η_j=max(ε_j,δ_j,1/j)^(1/2), truncated at one if necessary. Then η_j→0 and ε_j log(1/η_j)→0, so condition (5) holds uniformly for large j. On |Z−m|≤τ/2 ψ=η_j; elsewhere ψ≤1. By (8) and |Z−m|≤C|G−m|,
    ∫_Q ψ(|Z−m|)|Z−m|² ≤ o_j(1)|Q| e_r².
Apply (7) with cutoff one on half the cube, |∇ξ|≤C/r. First η=1, then η_j, using Z₀ with smaller cutoff c₀/2 (identity where a≥c₀). This gives
    ∫_{Q_{r/2},a≥c₀}|DG|²≤C r^(−2)|Q|e_r²,
    ∫_{Q_{r/2},a≥c₀, |G−m|≥τ}|DG|²≤o_j(1) r^(−2)|Q|e_r².      (9)
The smaller cutoff uses the same τ=M₀/4 and same low correction relative to its cutoff. On these sets Z₀=G and E controls |DG|², and ψ=1 on the asserted tail.

Now take Z₁ with cutoff c₀, identity where a≥2c₀. On a≥2c₀ its div/curl are bounded by C ε_j |DG| from (3). On c₀<a<2c₀ its derivative is bounded by C|DG| (fixed smooth radial Lipschitz cutoff) and all those target vectors have |G−m|≥M₀−2c₀>τ, so use the second bound (9). On a≤c₀ it is zero with zero derivative. Combining,
    ||div Z₁||_{L²(Q_{r/2})}+||curl Z₁||_{L²(Q_{r/2})}
        ≤ o_j(1) r^(−1)|Q|^(1/2)e_r.                          (10)
Also by (8) for G, since Z₁ differs only where a<2c₀ and there |Z₁−G|≤C|G−m| and |G−m|≥τ,
    ||G−Z₁||_{L²(Q)}≤o_j(1)|Q|^(1/2)e_r.                     (11)
All o_j(1) are uniform in cube, provided its mean magnitude is bounded below by the fixed M₀. The point of the mixed energy is (10)'s *relative* smallness in L², not a weak capacity or absolute o(1) estimate.

## 4. Affine C¹ compactness by contracting centered mean oscillations

Inside Q_{r/2}, solve for a real vector W with zero Dirichlet trace
    ΔW_i=∂_i div Z₁ + ∑_j ∂_j(∂_j Z_{1,i}−∂_i Z_{1,j}).
This is only the ordinary scalar weak Poisson problem for each component with divergence-form L² data. Standard coercive Dirichlet energy estimate (test with W) and Poincaré give
    ||W||₂ ≤ C r (||div Z₁||₂+||curl Z₁||₂)
        ≤ o_j(1)|Q|^(1/2)e_r.
No numerical PDE or solving procedure is involved. Since ΔZ₁ equals the displayed distribution, H=Z₁−W is a componentwise harmonic vector. From (11),
    ||H−m||_{L²(Q_{r/2})}≤C |Q|^(1/2)e_r,
    ||G−H||_{L²(Q_{r/2})}≤o_j(1)|Q|^(1/2)e_r.
Harmonic gradient interior estimates yield a quadratic oscillation at each concentric Q_{θr}, 0<θ<1/4, at most C θ e_r. The second bound by volume scaling then gives
    e_{θr}(G) ≤ [Cθ+Cθ^(−N/2)o_j(1)] e_r.             (12)
Choose θ>0 fixed sufficiently small, then j sufficiently large, to make this ≤e_r/2 whenever the mean on Q_r has magnitude ≥M₀. All constants depend only on fixed N, bounds M₀,M₁ and cutoffs. The adjacent mean difference satisfies |m_{θr}−m_r|≤θ^(−N/2)e_r by Cauchy–Schwarz.

Now return to u_j→nonconstant affine p·x+b and take M₀=|p|/2. Uniform over any compactly contained centers, start with a cube of fixed sufficiently small side r₀: m_{r₀}→p from local strong L² and e_{r₀}≤δ_j→0. For sufficiently large j, m_{r₀} is within |p|/8 of p, and 2 θ^(−N/2)e_{r₀}<|p|/8. Repeated (12) proves inductively at every scale θ^l r₀ both e_{θ^l r₀}≤2^(−l)e_{r₀} and |m_{θ^l r₀}−m_{r₀}|≤2 θ^(−N/2)e_{r₀}<|p|/8. Thus the mean never loses nondegeneracy and the induction is valid down to zero scale. Continuity of G gives G(x)=lim_l m_{θ^l r₀} at the center. Hence uniformly on compact sets G_j→p; |G_j−∇u_j|≤sqrt(2ε_j) gives ∇u_j→p.

This proves dimension-free affine C¹ compactness for every N≥2 with f_j≥0 and vanishing primitive oscillation. No assumption of initial gradient nonvanishing, stability, spatial monotonicity of u_j, or f_j′ bounds. All-scale harmonic compactness alone was insufficient; (7)–(12) prevent the slow logarithmic mean drift.

## 5. Broad controlled-primitive annuli from the Keller–Osserman condition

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
It converges uniformly to y·e on each fixed ball by the preceding bounds and the elementary radius expansion. The reaction is f_m(z)=(h_m/v_m) f(S_m+v_m h_m z), nonnegative for attained values, and its primitive F(S_m+v_m h_m z)/v_m² has oscillation o(1) over attained values on every fixed ball by the controlled interval. The dimension-free affine C¹ Lemma from Section 4 applies. By contradiction at moving centers, we obtain the uniform good-annulus estimate
    sup_{||x|−r_m|≤h_m/2}|∇u(x)/v_m−x/|x||→0.             (3)
Indeed a failing point of the annulus is within h_m/2 of its concentric point on the sphere; apply local uniform gradient compactness on a fixed rescaled disk containing these points. No assertion about all radii is needed.

## 6. Finite-ball moving planes

Fix a direction e₁ and any 0<λ₀<1. For large m every plane x₁=λ with λ₀≤λ<r_m has strictly positive reflection difference u(x)−u(x^λ) at x on the spherical part of the reflected cap (|x|=r_m, x₁>λ). Here x^λ has first coordinate 2λ−x₁, other coordinates unchanged.

If |x^λ|≤r_m−h_m/2 then V(|x^λ|)≤V(r_m−h_m/2)<U(r_m)≤u(x) for all large m. The outer collar V is increasing and inner compact values are bounded; the strict comparison at r_m−h_m/2 follows from the uniform radial speed and o(h_m) inverse shift just proved. Otherwise
    r_m²−|x^λ|²=4λ(x₁−λ),
so x₁−λ=O(h_m/λ₀). Thus every point along the segment from x^λ to x has first coordinate at least λ₀/2 for large m, with radius between the two endpoint radii, throughout the controlled annulus. By (3), ∂₁u>0 all along the segment. This yields strict sphere-boundary comparison uniformly in λ≥λ₀.

Work now in the finite ball B_{r_m}. The cap difference w_λ=u(x)−u(x^λ) satisfies Δw_λ=c_λ(x)w_λ and vanishes on the seam; c_λ is uniformly bounded for λ∈[λ₀,r_m) by the Lipschitz bound of f on the compact attained range of u in this finite disk. The bound may depend on m; that is immaterial. Narrow-domain maximum principle starts as λ approaches r_m from below, and classical sliding reaches λ₀. Explicitly at a hypothetical first stopping plane above λ₀ we have w≥0, not identically zero by strict spherical boundary comparison, hence w>0 interior by strong maximum principle. Choose a compact subset of positive minimum with complement small enough for the negative-part Poincaré (small-domain maximum principle), and retain its positivity at nearby planes. Sphere/seam boundary order is still valid, so the small-domain maximum principle gives nonnegativity on the rest. This contradicts stopping.

Let m→∞, with arbitrary positive λ₀ and direction, to deduce u(x)≥u(x^λ) on every interior cap at positive λ. Let λ↓0, then reverse direction. Thus u is invariant under every central hyperplane reflection, hence radial about the center. For strict radial increase fix λ>0: the difference on the original cap is nonnegative and not identically zero since at a strictly outer spherical boundary point u blows up while its reflected interior value stays finite. Strong maximum principle gives w_λ>0 on the cap. Hopf's lemma at any interior point on the seam x₁=λ yields ∂₁u>0 there (∂₁w=2∂₁u). With each radial direction this is strict radial increase. The proof never starts moving planes on a singular cap.

## 7. Priority and exact controls

Prior radial ingredients and moving planes are explicitly credited. Costin–Dupaigne [1003.3578v1](https://arxiv.org/pdf/1003.3578v1), Conjecture 1.6, Lemmas 2.4 and 3.4, Eq. (41), supersedes 0901.4324v2. Cor.1.7 requires eventual monotonicity up to a linear perturbation; their remark expressly includes oscillatory nonlinearities. Porretta–Véron [0805.2535](https://arxiv.org/abs/0805.2535) proves eventual convex and gradient-criterion cases. Cortázar–Elgueta–García-Melián [1704.02127](https://arxiv.org/abs/1704.02127) Theorem 1/Cor.2 permits a power-modified monotonicity condition with additional asymptotic ratio. August 2026 [2608.17186](https://arxiv.org/abs/2608.17186) treats nonnegative nondecreasing f/minimal solution. Current exact full-scope priority checks through December 2026 found no equal. The new mixed target-truncated energy and scale-relative perturbative contraction close the previously missing uniform gradient control. The prior planar theorem is separate and already credited. The harmonic compactness barrier and elementary Bernstein upper bound are proved above, no unsupported uniform estimates are assumed.

The accompanying exact fixture, when frozen, is supplementary algebra (pressure identity, cutoff signs, mixed-minor energy, orientation, truncation formula, contraction arithmetic, inverse radius identities), not a replacement for the continuous proof. Independent hostile review, current priority and appropriate score/faithful Lean required before any release or exceptional alert.
