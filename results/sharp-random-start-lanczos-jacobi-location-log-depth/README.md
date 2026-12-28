# Sharp logarithmic-depth universality of random-start Lanczos and an exact random outlier transition

**Theorem (December 28, 2026).** This answers the open question following Theorem 2.12 and Proposition 2.13 of Garza-Vargas and Kulkarni, [arXiv:1904.06012](https://arxiv.org/pdf/1904.06012), 2020, under their original assumptions, not a regular-density or single-interval replacement. For uniformly norm-bounded Hermitian A_n with empirical spectral measure μ_n satisfying Kol(μ_n,μ)=O(n^(−c)) for any c>0 and any limiting measure μ with nontrivial absolutely continuous part, every exact random-start Lanczos Jacobi matrix through k≤c_0 log n converges in operator norm to the actual k-by-k Jacobi matrix of μ with high probability (indeed a polynomial rate and arbitrarily high polynomial confidence). This improves the previously proved deterministic-location depth O(sqrt(log n)) to O(log n). This order is optimal under precisely the stated hypotheses: an arcsine spectral grid together with one fixed outlier has Kol distance O(1/n), yet at an explicit logarithmic depth the Jacobi coefficients have a nondegenerate random limiting law, so do not even concentrate about *any* deterministic sequence. The whole fixed-width critical window has an explicit common chi-square law. In particular no extension to every constant multiple of log n, or to a superlogarithmic uniform prefix, is possible on these assumptions.

We also prove a nonasymptotic location theorem for EVERY compactly supported spectral measure with sufficient support, in terms of actual maximum polynomial leverage and a relative Gram discrepancy, without any density hypothesis. It gives simultaneous convergence up to nearly linear depth for a pure Chebyshev spectral grid (k=o(n/log n)). All logarithmic-depth claims hold for real or complex spherical starts on arbitrary Hermitian inputs, including a real start in the physical coordinates of a complex Hermitian matrix. The sharper leverage statement below distinguishes the matched-field case. No claim about finite-precision recurrence stability, nonnormal Ritz eigenvector conditioning, extremal eigenvalue query lower bounds, or computing any inverse.

**Direct current prior gate.** Garza-Vargas–Kulkarni Theorem 2.4 and Proposition 4.14 already show concentration around medians at a logarithmic depth, but explicitly distinguish this from location around the limiting-measure Jacobi coefficients, which in Theorem 2.12/Proposition 2.13 is proved only at square-root-logarithmic depth; Remark 5.12 says controlling the location is the barrier. Their original nontrivial-ac-part condition allows singular components, densities arbitrarily close to zero, disconnected support, and vanishing-mass eigenvalues outside the limiting support. Chen–Trogdon [arXiv:2302.14842](https://arxiv.org/pdf/2302.14842), 2024, Assumption 3.4 and Section 4, obtain strong polynomial-depth results, including finite-precision analysis, under additional quantitative regularity and support conditions. Those results are credited, not contradicted; they do not prove the full original weak hypotheses and do not allow a fixed external outlier as in our sharp counterexample. Garza-Vargas–Kulkarni's Theorem 2.8 and classical Chebyshev outlier detection estimates already identify the logarithmic *order for extremal eigenvalue detection*, not the random coefficient law or deterministic Jacobi location. Gill–Pal–Pal [arXiv:2612.38839v1](https://arxiv.org/abs/2612.38839), Dec23 2026, §3.5 Eq.(3.90) directly uses the classical Uvarov coefficient formula for a deterministic fixed central atom in a different spectral model; it does not treat the finite random start, a mass vanishing with dimension, or its critical-depth coefficient law. Classical Remez inequalities, the Uvarov rank-one mass modification of orthogonal polynomials, and [Tropp, arXiv:1004.4389](https://arxiv.org/abs/1004.4389), subexponential matrix Bernstein, are standard inputs. The new mechanism is direct degree-uniform relative Gram comparison in the orthogonal polynomial basis rather than a determinant of power moments, combined with an actual random-weight outlier modification. Targeted current arXiv/GitHub/2025–26 searches before and after the proof on the named location problem, logarithmic-depth Jacobi stability, and the random one-outlier transition found no equal-scope answer. Search is bounded, not an absolute priority guarantee.

## 1. Degree-uniform Jacobi stability from relative polynomial Gram norms

For a finite positive measure μ with sufficient support in I=[−M,M], let p_j(μ) be its real orthonormal polynomials with positive leading coefficients. J_k(μ) denotes the tridiagonal matrix of multiplication by x compressed to polynomials of degree<k in this basis. Scaling the whole measure by a positive constant leaves J_k unchanged. Suppose positive measures μ,ν on I have the relative inequality for EVERY polynomial of degree≤k:

    | ||p||_ν²−||p||_μ² | ≤ ε ||p||_μ²,   ε≤1/4.             (1)

Here μ must have at least k+1 distinct support points; the inequality forces ν to have sufficient support as well. In the μ inner product the induced Hermitian Gram perturbation has norm≤ε, hence |<p,q>_ν−<p,q>_μ|≤ε||p||_μ||q||_μ on that entire polynomial space. This follows by diagonalizing the relative Gram matrix, not by entrywise bounds.

For j≤k let p_j=p_j(μ), and let q=p_j+w, where w in lower-degree polynomials is the unique correction making q orthogonal to that lower space in ν. From (1),

    (1−ε)||w||_μ² ≤ ||w||_ν² = −<p_j,w>_ν ≤ ε||w||_μ.

Thus ||w||_μ≤ε/(1−ε), and 1−ε≤||q||_ν²≤(1+ε)(1+ε²/(1−ε)²). Normalizing q gives exactly p_j(ν), since its leading coefficient is positive. Consequently

    ||p_j(ν)−p_j(μ)||_μ ≤ 4ε,   ||p_j(ν)||_μ ≤ (1−ε)^−1/2. (2)

The constant follows from the displayed bounds, including j=0 with w=0. For every j<k, compare α_j=<xp_j,p_j> and β_j=<xp_j,p_(j−1)> (j≥1). Each use of (1) involves degrees at most k; multiplication by x has norm≤M in either measure. The triangle inequality and (2) give entry errors≤12Mε, and summing the at most three entries in each row gives

    ||J_k(ν)−J_k(μ)|| ≤ 36Mε.                               (3)

This independent-of-k result is a relative-polynomial-space perturbation theorem and requires no density smoothness, no lower bound on each β, and no small coefficient in a monomial basis. By ordering the eigenvalues of the two Hermitian Jacobi matrices, Weyl also gives maximum Ritz-label error≤36Mε.

## 2. Nonasymptotic spectral discrepancy and random leverage bound

For probability μ as above put M_k=max_(x∈I) Σ_(j=0)^k |p_j(μ)(x)|². Cauchy yields sup_I |p|²≤M_k||p||_μ² for degree≤k. If ν is another probability on I and d=Kol(μ,ν), integration by parts of the signed CDF gives

    | ∫ |p|² d(ν−μ) | ≤ d ∫_I |(|p|²)'| dx
                      ≤ 2k d M_k ||p||_μ².                 (4)

The last inequality uses that the real polynomial |p(x)|² has degree≤2k, at most 2k monotonic intervals and range [0,sup |p|²]. The constant-polynomial case is zero. This also applies to complex p. No density of ν and no exclusion of exterior atoms within I is needed.

Now for a finite n-dimensional Hermitian input A let μ_n be its equally weighted empirical spectral measure. Assume enough distinct eigenvalues for polynomials through degree k. Write the row evaluation vector a_i=(p_0(μ_n)(λ_i),…,p_k(μ_n)(λ_i))/sqrt(n), so Σ_i a_i a_i^T=I_(k+1). The actual polynomial leverage is ℓ=max_i ||a_i||², in [ (k+1)/n,1]. In the eigenbasis the random start is a normalized independent Gaussian bank (real or standard proper complex). Let ξ_i be the squared modulus of an unnormalized coordinate, mean 1 (real χ²_1, complex exponential mean 1). The unnormalized actual spectral measure ν=(1/n)Σ ξ_i δ_(λ_i) gives the same Jacobi matrix as the normalized start. Its relative Gram is

    Σ_i ξ_i a_i a_i^T=I+Σ_i X_i,   X_i=(ξ_i−1)a_i a_i^T.

Each X_i is centered self-adjoint and independent. Since E exp(|ξ_i−1|/4)≤e^(1/4) E exp(ξ_i/4)<2, E|ξ_i−1|^q≤2·4^q q! for every integer q≥2. For either sign of X_i,

    E[(±X_i)^q] ≤ (q!/2)(4ℓ)^(q−2) · 64ℓ a_i a_i^T.

Here this is Loewner order: use the exact rank-one power and ||a_i||²≤ℓ, even if an odd signed moment is negative. The variance proxy matrices sum to 64ℓ I. The subexponential matrix Bernstein bound (Tropp, Theorem 6.2) and the union of both signs therefore give

    Pr(||Σ_i X_i||>t) ≤ 2(k+1) exp(−t²/[2(64ℓ+4ℓt)]).

In particular, for L=log(2(k+1)/δ), probability at least 1−δ gives (1) with

    ε_r=32(sqrt(ℓ L)+ℓ L).                                (5)

Whenever this is≤1/4, (3) compares actual Lanczos with J_k(μ_n). All smaller leading principal Jacobi matrices are simultaneously controlled. If also 2k d M_k=ε_d<1 for a reference μ, (4) implies ℓ≤M_k/[(1−ε_d)n] directly from evaluation suprema in the empirical polynomial norm. Combining (3)–(5) gives the explicit deterministic-location estimate 36M(ε_d+ε_r) whenever both errors≤1/4. This is a general nonasymptotic result; the key scale is relative evaluation leverage, not condition of the monomial Hankel matrix.

**Literal physical real starts on arbitrary complex Hermitian matrices.** The original paper defines a real unit sphere even when writing Hermitian input. The preceding independent-coordinate gamma proof is used only when the field of the isotropic start matches the eigenbasis. The full logarithmic result also holds for a real spherical start in the ORIGINAL coordinates of an arbitrary complex Hermitian matrix, without assuming its eigenbasis is real. For a real standard Gaussian physical g, use the unnormalized spectral measure with weights |v_i* g|²/n; these weights need NOT be independent. In the actual μ_n orthogonal polynomial basis its real relative Gram deviation D has, for every real unit coefficient vector y representing polynomial p, the quadratic form y^T D y=g^T R_y g−1, R_y=Re(p(A)^2)/n. The real symmetric R_y is PSD, trace 1, and ||R_y||≤ℓ by the definition of actual polynomial leverage, so ||R_y||_F²≤ℓ. Diagonalizing this real matrix and using the elementary Gaussian-square MGF gives Pr(|g^T R_y g−1|>C(sqrt(ℓ L)+ℓ L))≤2e^(−L): indeed for |t|≤1/(4ℓ), log E exp(t(g^T R_y g−1))=Σ_i[−tλ_i−(1/2)log(1−2tλ_i)]≤C t²ℓ. A real 1/4-net of the (k+1)-dimensional unit sphere of cardinal ≤9^(k+1), followed by ||D||≤2 max_net |y^T D y|, gives the same relative comparison (1) with ε_r=C(sqrt(ℓ L')+ℓ L'), L'=(k+1)log 9+log(2/δ). For logarithmic k this preserves all the claimed polynomial rates and confidence. The spike counterexample is real diagonal, so its independent real weights and laws are unchanged. The stronger near-linear-depth Chebyshev-grid example is itself a real diagonal input; for matched-field starts the sharper dimension-logarithmic bound (5) remains valid.

Example without outliers: n Chebyshev nodes x_i=cos((i−1/2)π/n), i=1,…,n. Uniform weights integrate every polynomial through degree 2n−1 exactly against the arcsine measure. This follows from the geometric sum of cos(j(i−1/2)π/n), zero for 1≤j≤2n−1. For k<n the true empirical polynomials are p_0=1,p_j=sqrt(2)T_j, and ℓ≤(2k+1)/n. Thus for k=o(n/log n) the entire leading random Jacobi matrix converges to the corresponding arcsine Jacobi matrix, at polynomial confidence for sufficiently small k/n. This special example states no necessity of its log factor.

## 3. Logarithmic depth under precisely the weak original assumptions

Let all spectra be contained in fixed I. If μ has a nonzero absolutely continuous part, some measurable E⊂I of positive Lebesgue length a>0 has density ≥b>0. For a polynomial p of degree≤k, there is a subset F⊂E of length at least 3a/4 where |p|≤2||p||_μ/sqrt(ab), by the integral of |p|² over E. A classical measurable-set Remez bound yields sup_I |p|≤C_0 C_1^k ||p||_μ, with constants dependent only on M,a,b. For completeness an elementary sufficient exponential bound follows by interpolation: choose k+1 points of F at equally spaced cumulative-length quantiles, approximated within a/(8(k+1)) in cumulative mass. Distinct indices i,j then have separation at least a|i−j|/(4(k+1)), since the cumulative Lebesgue-mass map is 1-Lipschitz. Every Lagrange denominator is at least (a/(4(k+1)))^k j!(k−j)!, while its numerator on I is at most (2M)^k. Summing the k+1 absolute basis values and using k!≥(k/e)^k proves a bound (C M/a)^k independent of k (k=0 separately). This works for complex p and arbitrary measurable F, and credits the classical Remez principle.

By the norm of the evaluation functional, M_k≤C_0² C_1^(2k); no additional k factor is needed. If d=Kol(μ_n,μ)≤C n^(−c), choose c_0 sufficiently small depending only on μ,I,c so that for all k≤c_0 log n,

    M_k ≤ O(n^min(c/2,1/2)),   ε_d=2k d M_k=o(1).

In fact ε_d is polynomially small (absorb log n in a smaller exponent). The relative Gram comparison now assures μ_n has enough distinct support points. By §2, ℓ≤2M_k/n and for δ=n^(−A), A any fixed positive constant, ε_r is also polynomially small, using L' rather than L for the arbitrary-complex-Hermitian real-start bound. Thus simultaneously over all k≤c_0 log n the exact random Lanczos Jacobi matrix differs in operator norm by O(n^−c_1) from J_k(μ) on an event of probability≥1−n^(−A), for a c_1>0 (constants may depend on A). The simultaneous statement uses one Gram event at maximal k, restricting to lower polynomial spaces and corresponding leading Jacobi matrices. Ordered Ritz labels follow by Weyl. This proves precisely the deterministic-location question of Garza-Vargas–Kulkarni 2020, rather than only concentration around medians. No density lower bound on the full support, no interval assumption on support, and no requirement all finite eigenvalues be in the limiting support.

## 4. A single physical outlier yields an exact random critical window: sharpness of the order

Fix λ>1, ρ=λ+sqrt(λ²−1)>1 and z0=sqrt(λ²−1). In dimension n take A_n diagonal on n−1 Chebyshev nodes of the previous example and the single label λ. Its empirical spectral measure differs from the arcsine μ by Kol=O(1/n), and norm λ is fixed. With independent Gaussian coordinates as in §2 the actual spectral measure can be left unnormalized as

    ν_n=(1/(n−1)) Σ_(bulk) ξ_i δ_(x_i) + t δ_λ,
    t=ξ_* /(n−1).

The genuine random weight ξ_* has mean one, distribution χ²_1 (real) or Exp(1) (complex). The bulk weights are independent of it. Put ν̄=μ+tδ_λ, retaining EXACTLY the actual random outlier weight. On degrees up to O(log n), (5) for the Chebyshev grid bounds the relative quadratic-form discrepancy between the random bulk and μ by o(1) in probability. Adding the same positive atom to both measures preserves the relative discrepancy ≤ε_r, since the base norm only increases. Thus (3) compares the actual Lanczos Jacobi matrix to J_k(ν̄) with o_P(1), uniformly to every fixed multiple of log n, despite the outlier's leverage on polynomials becoming large. This reduction never replaces the random outlier by its mean.

Let P_j be the monic orthogonal polynomial of μ, h_j=||P_j||_μ², p_j=P_j/sqrt(h_j), and K_j(x,y)=Σ_(i=0)^j p_i(x)p_i(y), with K_(−1)=0. Classical Uvarov mass modification can be obtained immediately from the reproducing identity: the monic polynomial for μ+tδ_λ is

    P̃_j(x)=P_j(x)−[t P_j(λ)/(1+tK_(j−1)(λ,λ))]K_(j−1)(x,λ).

It is monic and orthogonal to all lower polynomials for the modified measure; this is checked by expanding the modified inner product and reproducing every lower polynomial at λ. Expanding its squared norm gives

    h̃_j=h_j [1+tK_j(λ,λ)]/[1+tK_(j−1)(λ,λ)].

Indeed its μ norm is h_j plus the squared coefficient times K_(j−1), and its value at λ is P_j(λ)/(1+tK_(j−1)). The Jacobi offdiagonal joining polynomial degrees j−1 and j is therefore exactly

    β̃_j²=β_j² (1+tK_j)(1+tK_(j−2))/(1+tK_(j−1))²,   j≥1. (6)

For the arcsine measure, p_0=1,p_j=sqrt(2)T_j, β_j=1/2 for j≥2. Since T_j(λ)=(ρ^j+ρ^−j)/2,

    K_j=1+j+(1/2) Σ_(i=1)^j (ρ^(2i)+ρ^(−2i))
       ~ ρ^(2(j+1))/(2(ρ²−1)).

Choose any sequence of integer j→∞ with dimensions n_j=floor(ρ^(2j))+1; then j=log n_j/(2 log ρ)+o(1). Since t=ξ_* /(n_j−1), for each fixed integer ℓ the products tK_(j+ℓ−1) converge jointly in distribution to U ρ^(2ℓ), where U=ξ_*/[2(ρ²−1)]. The joint limit uses the SAME ξ_* in every coefficient.

The monic coefficient of degree j−1 in P_j is zero by symmetry. Its modified coefficient c̃_j equals

    c̃_j = −t β_j p_j(λ)p_(j−1)(λ)/(1+tK_(j−1)).

Here the leading coefficient of K_(j−1)(x,λ) is p_(j−1)(λ)/sqrt(h_(j−1)), and β_j=sqrt(h_j/h_(j−1)). From the monic recurrence α̃_j=c̃_j−c̃_(j+1), so the explicit joint limits at any fixed number of consecutive degrees j+ℓ are

    β_(j+ℓ)(ν_n)^2 ⇒ (1/4) (1+U ρ^(2ℓ+2))(1+U ρ^(2ℓ−2))
                              / (1+U ρ^(2ℓ))²,

    α_(j+ℓ)(ν_n) ⇒ z0 [ U ρ^(2ℓ+2)/(1+U ρ^(2ℓ+2))
                          − U ρ^(2ℓ)/(1+U ρ^(2ℓ)) ].      (7)

These follow from (6), the monic coefficient formula, p_j(λ)~ρ^j/sqrt(2), and the actual bulk-to-ν̄ comparison. In (7) α_j denotes the diagonal corresponding to degree j, β_j the offdiagonal joining j−1,j. For k≥j+ℓ+1 the coefficients are in the actual k-step output. The distributions in (7) are nonconstant: for instance the β squared rational expression is strictly above 1/4 for every U>0, but tends to 1/4 at U↓0 and U→∞; U has strictly positive density on (0,∞). Thus each coefficient at the critical degree fails to concentrate around any deterministic sequence (there are two disjoint value neighborhoods with probabilities bounded below). The reference μ has α_j=0,β_j=1/2 for all large j. Taking k=j+1 shows failure of location in operator norm at a fixed constant times log n, and any larger leading prefix includes the same failure. This does not claim that every individual coefficient at later depths remains random; it establishes the sharp worst-case PREFIX depth.

The deterministic rate dependence is also unavoidable: replace the single label λ by r_n identical copies, r_n/n→0, and let the other n−r_n nodes be the Chebyshev grid. Now dKS=Θ(r_n/n) (the mass beyond 1 alone supplies the lower), t=(Σ_(spike)ξ_i)/(n−r_n), and the same formulas apply. If r_n→∞ its relative random mass converges to its mean. At depth j with ρ^(2j) r_n/(n−r_n) bounded above and below by positive constants (choose the nearest integer to log((n−r_n)/r_n)/(2 logρ)), formula (6) gives an order-one discrepancy from β_j(μ); the relative bulk comparison is o(1) since j=O(log n). This shows that the logarithmic location depth in 1/dKS cannot be improved in order even when fluctuations of the outlier mass vanish. When r_n is fixed, the joint random law uses the corresponding sum of independent chi-squares/exponentials instead.

## 5. Scope and reproducibility

Exact controls compare actual discrete Jacobi moments and monic polynomials before/after added mass, true kernel update norms/leading coefficient, the rank-one Gaussian weight moment algebra in the matrix Bernstein hypothesis, relative polynomial-space comparison and physical Lanczos Gram pencils, and explicit rational critical-window values for admissible rational ρ. Finite checks do not prove the asymptotic statements and do not replace the probabilistic or approximation-theoretic proof.

The answer concerns actual exact arithmetic random-start ordinary Hermitian Lanczos and limiting Jacobi location. It gives the optimal universal order of the depth among the original weak hypotheses, and precise one-spike critical coefficient laws, not an exact optimal constant c_0 for every limiting irregular measure, not a claim that the first k at every later depth fail, and not a result about actual finite-rounded iterates or nonnormal compressions. For regular spectral distributions with no exterior mass the deeper theorem (5) and the known Chen–Trogdon conditions remain available.
