# Complete barrier-existence characterization for isotropy-invariant domains on Hadamard symmetric spaces

Part of the [barrier classification and obstruction packet](../README.md). Cross-references by proof name: [foundation](../foundation/PROOF.md), [sharp-inradius](../sharp-inradius/PROOF.md), [hyperbolic-existence](../hyperbolic-existence/PROOF.md), [thin-diameter](../thin-diameter/PROOF.md), [curved-projection](../curved-projection/PROOF.md), [invariant-spd](../invariant-spd/PROOF.md), [kempf-ness](../kempf-ness/PROOF.md).

December 25, 2026. **Generalizes the affine-invariant SPD spectral-barrier construction to all noncompact-type Riemannian symmetric spaces and their Euclidean products.** For an invariant geodesically convex domain, boundedness of the noncompact projection and absence of complete Euclidean lines are necessary and sufficient for finite barrier existence, even when only weak along-geodesics self-concordance is required. Explicit full-tensor barrier parameter O_M(m(1+R)^2), where m=dim M and R is the bounded noncompact radial extent; no dependence on unbounded Euclidean coordinate ranges or thickness of domain. For such domains the parameter lower is quadratic in R for full SC, also quadratic for weak by the sharp-inradius theorem and the same orbit argument. Constants in this abstract-space theorem depend on the fixed symmetric space and invariant metric; dimension-refined SPD companion invariant-spd provides absolute upper constant in matrix dimension. No evaluation runtime for general domain or ordinary MM exponent claim.

## 0. Setup and literature gate

Let M=R^d x M_N be a finite-dimensional Hadamard symmetric space, M_N of noncompact type (possibly product of irreducibles), choose o=(0,o_N). Let K_N be its connected isotropy acting on M_N and fixing Euclidean factors, and assume nonempty open geodesically convex D invariant under this K_N action. For each point write (y,p_N), define R=sup_D d(o_N,p_N). A complete Euclidean line is an entire line with nonzero direction in R^d and fixed p_N. Then equivalent: (i) R finite and no complete Euclidean line in D; (ii) D admits a finite FULL SC barrier; (iii) D admits a finite weak along-geodesics barrier. If M_N trivial this reduces to ordinary Euclidean proper-convex barrier existence. For noncompact-type M without Euclidean factor (i) is boundedness. For theta fixed, all such domains have uniformly bounded R, and the lower bound on the parameter is quadratic in R for both full and weak.

Use [foundation](../foundation/PROOF.md) §§1–4 for the original hyperbolic plane lower, and [sharp-inradius](../sharp-inradius/PROOF.md) Theorem A for theta>=c r² even weak; hyperbolic-existence and thin-diameter for additional arbitrary-domain necessity, but here the invariant-domain necessity has a simpler direct orbit argument not depending on thin-diameter. Use SPD companion invariant-spd for the concrete affine-invariant predecessor and its derivative idea. This abstract extension gives its own root proof and fixed-M constants. Full SC conventions identical; T=derivative-first covariant Hessian derivative.

Direct primary Hirai--Nieuwboer--Walter FoCM July2026 DOI 10.1007/s10208-026-09756-8 squared-distance SC on symmetric spaces and ball barrier, and Criscitiello--Nieuwboer--Walter arXiv:2604.07319v1 §5 open barrier constructions on broader curved domains, credited. Oct2026 Peña--Sendov arXiv:2610.17442 concerns arbitrary Euclidean spectral functions, not geodesic symmetric space barrier; we use already-SC Euclidean UNIVERSAL barrier on entire tangent domain and no preprint dependency. Classical Lee--Yue arXiv:1809.03011 Math OR 2021 sharp Euclidean universal dimension bound. Classical Cartan decomposition, root spaces, Lie triple systems, Weyl reflections and Kostant convexity for isotropy representation (projection of K orbit equals convex hull of Weyl orbit), see Kostant 1973 and standard Helgason, Differential Geometry, Lie Groups and Symmetric Spaces; primary exposition e.g. Pacific J Math 247(2010), 56 ff https://msp.org/pjm/2010/247-1/pjm-v247-n1-p.pdf. Aggressive arXiv/GitHub/2025–26 direct searches for Weyl/isotropy invariant SC barriers on noncompact symmetric spaces found no matching theorem, not proof of absence. No claim for arbitrary noninvariant bounded domains in a general nonprojectively-flat symmetric space. Our algorithmic statement is barrier existence and parameter, not evaluation time for arbitrary convex-set oracle.

## 1. Necessity and quadratic lower directly from orbit geometry

Any weak barrier excludes a complete Euclidean line (gradient inequality along such line forces derivative zero), as in companions. Fix any point (y,p_N) in D and conjugate its log at o_N into maximal flat a_N under K_N. Write coordinate x=(x_1,...,x_q) in the irreducible flat factors, r_j rank of factor j. The entire Weyl orbit of x in the corresponding flat at fixed y belongs to D. Flat convex hull lies there too; product Weyl group makes hull product of hulls, and all other factors' zero points in these hulls. For irreducible factor j, Weyl group is finite irreducible orthogonal group on a_j with fixed space zero. Uniform orbit of x_j has mean zero and covariance (||x_j||²/r_j) I, since covariance commutes with irreducible W_j and is symmetric, so any eigenspace is invariant. For a unit u, let random X=<u,w x_j>, max m_+=max X, X>=-||x_j||. Then E X²<=m_+ ||x_j|| because (m_+-X)(||x_j||+X)>=0 and E X=0. Thus support function m_+>=||x_j||/r_j for every unit u, proving orbit convex hull contains the Euclidean flat ball of that radius.

By K_j-invariance and polar decomposition, exp of that flat ball generates the entire metric ball of radius ||x_j||/r_j about o_j in factor j, at same Euclidean y and other noncompact factors fixed to origins. Every such ball lies in D. Choose a totally geodesic hyperbolic plane through o_j (root sl2 plane from thin-diameter §2), restrict barrier to its intersection with D. The hyperbolic radius in curvature units is a fixed positive multiple of ||x_j||/r_j. If intersection whole plane, whole-geodesic gradient contradiction. Otherwise the sharp-inradius Theorem A gives theta+1>=c_M ||x_j||² in both weak and full (adjust constants for small radius). For the largest factor norm, ||x_j||>=d(o_N,p_N)/sqrt(q). Hence
    theta+1 >= c_M R² (weak or full)
when R finite, and contradiction for R infinite. If M_N absent omit this lower. This direct lower uses ONLY invariant orbit geometry, not an outer-domain radius, analytic center or scalar-line synchronization. For PD det-normalized log eigenvalues, W=S_n on trace-free hyperplane, rank n-1, so hyperbolic ball radius at least constant R/(n-1); weak and full lower >=c (R/n)^2. The arbitrary-domain thin-diameter nearly-linear diameter result remains distinct: there no K-invariance.

## 2. Euclidean universal barrier of tangent log domain

Identify p=T_o M = R^d+a-root geometry of M_N with Cartan decomposition g_N=k+p_N. Include Euclidean factor as commuting central summand of g. Let C=exp_o^-1(D) in p. Its intersection A with a=R^d x a_N is open, ordinary convex (flat geodesics) and Weyl-invariant. K-invariance and polar decomposition give C=K A. To prove C ordinary convex: for x,y∈C rotate z=(1-t)x+t y by K into a, then z is sum of projections onto a of corresponding rotates of x,y; classical Kostant convexity puts each projection in convex hull of its Weyl orbit in A, hence z∈A. This extends trivially on fixed R^d factor. Thus C is ordinary convex and open. If noncompact log radius <=R finite, affine line in C would be purely Euclidean and give a complete Euclidean line in D. Assumption excludes this, so C is proper.

Use the Euclidean universal barrier G0 of C in full Euclidean dimension m, invariant under isotropy because polar volume invariant by orthogonal transformations. Let L=1+R, beta=L^-2, and G(X)=G0(X)+beta ||X_N||²/2. Then full Euclidean 1-SC in metric M_X=D²G, M>=beta norm on noncompact part, and |DG(v)|<=(sqrt(m)+1)||v||_M. G smooth with boundary divergence, G0 from classical theorem. No Hess lower on Euclidean center directions. Define F0(y)=G(exp_o^-1(y)). Want full covariant SC after multiply C_M L².

## 3. Root-space weights and two slope inequalities from Euclidean SC invariance

Work first at a regular x∈a, all nonzero restricted roots alpha with alpha(x)!=0. Such points dense up to K even in arbitrary open C. Positive roots label orthogonal p_alpha components; p=a + sum p_alpha. Choose normalized root basis U∈p_alpha and associated K_U∈k_alpha of same norm with [x,U]=alpha(x)K_U, [x,K_U]=alpha(x)U. This follows by X±sigma X, independent choice of x; use standard positive Cartan metric on g (plus Euclid), scaled per simple factor, for which ad_x selfadjoint for x∈p. Isotropy action preserves it and is skew at Lie algebra level. 

Euclidean isotropy invariance gives DG([K,x])=0 for any K∈k. At regular x, gradient in a. Differentiate once in direction v:
    M(v,[K,x])+DG([K,v])=0.
Take K=K_U. Since [K_U,x]=-alpha(x)U and <grad G,[K_U,v]>=alpha(grad G)<U,v> by invariant Cartan bracket form with grad G in a, obtain Euclidean Hessian decomposition
    M(v,v)=||v_a||_f² + sum_alpha A_alpha ||v_alpha||²,
    A_alpha=alpha(grad G)/alpha(x) >= beta.                          (1)
Here f=G restricted to a. All these are literal equalities at regular x. The root dual h_alpha unit in a_N gives ||h_alpha||_f <= C R_* A_alpha: move from x along h_alpha to midpoint between x and its Weyl reflection; length d=|<x,h_alpha>|<=R. Directional derivative initial magnitude d A_alpha, midpoint zero. Integrate elementary SC lower of 1D Hessian along that segment to get h0 <= A_alpha (1+d sqrt(h0)), so sqrt(h0)<=d A_alpha+sqrt(A_alpha) <=2 L A_alpha. Also |alpha(v_a)|<=||alpha|| L ||v_a||_f (alpha annihilates Euclidean factor).

A second root-product estimate requires the actual Lie bracket coefficient, not a division by an arbitrarily tiny structural number. For unit basis vectors U_beta,V_gamma in root tangent spaces and K_U of root alpha, set c=<[K_U,U_beta],V_gamma>. Isotropy Hessian invariance differentiated:
    D³G([K_U,x],U_beta,V_gamma)+M([K_U,U_beta],V_gamma)+M(U_beta,[K_U,V_gamma])=0.
The last two terms equal c(A_gamma-A_beta) since K_U action is Euclidean skew. Thus
    |c| |A_gamma-A_beta| <=2 |alpha(x)| sqrt(A_alpha A_beta A_gamma).
If A_gamma<=2 A_beta, lower A_alpha>=L^-2 gives
    |c| sqrt(A_gamma) / sqrt(A_alpha A_beta)<=sqrt(2)|c| L.
If larger, cancel A_gamma/2 to get <=4 |alpha(x)|<=C_M L. Therefore in all cases
    |c| sqrt(A_gamma) <=C_M L sqrt(A_alpha A_beta).                  (2)
This handles repeated root labels and root multiplicities; if c=0 trivial. No uniform nonzero structure-constant assumption. If the root-associated K acts in opposite ordering, swap corresponding alpha,beta, with same bound. Its role matches the concrete weighted slope lemma in SPD companion without a preprint dependency.

## 4. Radial curved Hessian and exact differential in parallel frame

At q=exp(x)K (coset notation), identify normalized tangent U at q by left exp x action. The gradient of F0 is normalized grad G(x) in a, because flats agree and F0 isotropy-invariant. Define h(t)=t coth(t) with h(0)=1 and S_x=s(ad_x), s=sqrt h even. On p_alpha, S has factor sqrt(h(alpha(x))); on a factor 1. Then
    H_F(U,V)=M_x(S_x U,S_x V).                                      (3)
For complete check, isotropy Killing field from K_U has body value at q given by p part of e^-ad_x K_U = -sinh(alpha(x))U. Along geodesic exp x exp(t V)K its normalized derivative in parallel frame is -[V,cosh(alpha(x)) K_U] (differentiate e^-t ad_V e^-ad_x K_U, project p; [p,p] in k). Since dF(Killing)=0 identically, H_F(V,-sinh(alpha(x))U)+dF(-[V,cosh(alpha(x))K_U])=0. Thus H_F(V,U)=alpha(grad G)coth(alpha(x))<U,V>. Along flat a Hess equals Euclidean flat Hess. This proves (3) by (1), including cross-root and flat/orthogonal zero terms. Positive by Euclidean M. Gradient bound inherited |dF0(U)|<=(sqrt m+1)||U||_{H_F}, since gradient purely flat and S identity there.

In homogeneous product with invariant metric, exp x exp(t W)K is a geodesic for unit constant W in p, and the lift exp x exp(t W) transports constant U,V parallel (canonical reductive connection agrees with Levi-Civita for symmetric spaces; p bracket component zero). Write polar decomposition g_t=k_t exp X(t), where g_t=exp x exp(tW), X(t)∈p. The group operation star g*=sigma(g)^-1 gives
    g_t* g_t=exp(tW)exp(2x)exp(tW)=exp(2X(t)).
Euclidean factors trivial commute. Since k_t isotropy preserves F0 and metric, evaluate parallel Hess by (3) at X(t) in the constant U,V frame. Actual derivative E=X'(0) satisfies
    (1-exp(-2ad_x))/ad_x  E = (1+exp(-2ad_x)) W,
by left-trivialized exponential differential. Therefore E=h(ad_x) W exactly, with removable zero at root0. This computation uses only ordinary local Lie group differential; Cartan polar factor is unique in global noncompact symmetric chart. Differentiate (3):
    T_F(W,U,V)=D³G(x)[E,S_x U,S_x V]
                +M_x(S'_x[E]U,S_x V)+M_x(S_x U,S'_x[E]V).            (4)

## 5. Root-mode derivative estimate with both Cartan signs

We claim ||S'_x[E]U||_M <= C_M L ||W||_H||U||_H for E=h(ad_x)W. For real t, h>=max(1,|t|), h<=1+|t|, |h'|<=1 (same elementary hyperbolic inequalities as SPD companion with doubled argument). Hence h(a-b)<=h(a)+h(b); scalar divided differences satisfy
    |s[a,b]| sqrt(h(a-b)) <=1,    |s[a,b]|<=1/2.
This removes the extra root-size factor from E. Since fixed finite dim and roots, h(alpha(x))<=1+C_M R.

For details decompose W,U into root tangent modes plus a-part. For U_alpha in p_alpha the two ad_x eigenmodes are U_alpha^delta=(U_alpha+delta K_{U_alpha})/2 in g_{delta alpha}, delta=±1 (similarly W_beta^epsilon). E_beta=h(beta(x))W_beta. The exact divided-difference derivative of a scalar function of a self-adjoint operator, with D(ad)[E]=ad_E, gives contributions
    h(beta(x)) s[(epsilon beta+delta alpha)(x),delta alpha(x)]
                      [W_beta^epsilon,U_alpha^delta]                 (5)
in g_{epsilon beta+delta alpha}, summing signs and roots. Treat zero eigenmode separately below. Since s is even, total derivative maps p to p; take p projection termwise. For nonzero output root gamma=±(epsilon beta+delta alpha), p-projection of bracket in (5) is the corresponding p_gamma projection of
    (epsilon [K_{W_beta},U_alpha]+delta [W_beta,K_{U_alpha}])/4,
as [p,p] and [k,k] are k. Other root components in this expression cancel under the indicated projection.

Expand inputs in fixed unit root bases and treat each structural coefficient c in these projected brackets. For first term apply (2) to output gamma, K root beta and U root alpha; second term swaps roots, sign harmless. Normalizing W_beta,U_alpha by their H norms in (3), the output Euclidean Hess norm has coefficient at most
    C_M L * |s[(epsilon beta+delta alpha)(x),delta alpha(x)]|
                   sqrt(h(beta(x)))/sqrt(h(alpha(x))) <= C_M L,
since difference of divided-difference arguments is epsilon beta(x), using scalar bound above and h>=1. This also covers gamma=alpha or beta and nonreduced 2alpha roots; if c=0 the term vanishes. No division by a root gap or individual matrix Hessian upper bound near boundary.

For zero OUTPUT root a with nonzero input roots, only alpha=beta and opposite signs can occur. The p0 projection of the two bracket terms is proportional to the root dual vector h_alpha (test with all a using invariant form; coefficient fixed bounded norm and zero on Euclidean center). Its Euclidean M-norm bounded by 2L A_alpha times fixed factor by §3. Coefficient h(alpha) in (5) cancels against sqrt(h(alpha) A_alpha) for BOTH inputs, and |s[1]|<=1/2. Thus same C_M L product bound.

For E_a=W_a with input zero root, U_alpha nonzero, bracket with U_alpha^delta scales delta alpha(E_a) times U_alpha^delta. Scalar s' bounded, and |alpha(E_a)|<=C_M L||E_a||_f, with E_a=W_a. For U_a and E_beta nonzero, bracket with U_a similarly scales beta(U_a), coefficient h(beta) s[epsilon beta(x),0]; after dividing W by sqrt(h beta), remaining |s[beta,0]| sqrt(h(beta))<=1. Bound |beta(U_a)|<=C_M L||U_a||_f. If both root0, p0=a commuting => bracket zero. These cases do NOT require Hess uniform lower on Euclidean center; roots annihilate the Euclidean directions. Summing finite basis terms and root components gives claimed estimate by Cauchy with a constant depending on fixed M. This explicitly handles multiplicities and nonreduced roots. In SPD the stronger dimension-independent Frobenius chain summation of companion invariant-spd gives absolute constant, not asserted for general Lie algebra.

Now ||E||_M<=sqrt(1+C_M R)||W||_H and ||S_x U||_M=||U||_H. Euclidean SC bounds first term (4), derivative lemma bounds both others, yielding |T_F(W,U,V)|<=C_M L ||W||_H||U||_H||V||_H. All smooth and bounds uniform in regular x, extend by continuity to singular Weyl walls (G and log_o smooth), even with eigenvalue/root collisions. Scale F0 by max(1,C_M² L²/4), get full SC and parameter <=C'_M m L². Positive definite Hess and gradient inherited. exp_o global diffeo and Euclidean G0 divergence ensure boundary-closed epigraph. This proves sufficiency and full equivalence.

The parameter is quadratic in actual noncompact radial extent, not the numerical condition number itself or raw Euclidean factor extent. The barrier is explicit existence via ordinary Euclidean universal measure of a tangent convex domain; no efficient oracle for arbitrary sets asserted. On noncompact-type spaces this gives complete invariant-domain boundedness equivalence, and for product Euclidean factors even unbounded one-sided convex domains may qualify when noncompact projection bounded and no complete Euclidean line. No converse asserted for arbitrary noninvariant domains beyond prior necessity.

## 6. Exact controls

The exact checker verifies root-bracket signs, paired ad-mode decomposition, root coefficient cancellation, and curvature radius scaling on classical SL matrix Cartan examples, including explicit multiple commuting roots and nontrivial Euclidean factor; exact Weyl-orbit covariance on trace-zero hyperplanes and support-margin rational inequalities. Concrete full matrix curved Hess/transport and complex weights already independently tested in invariant-spd. Abstract root/Lie group analysis above, not inferred from finite fixtures. The proof has received independent hostile review.

