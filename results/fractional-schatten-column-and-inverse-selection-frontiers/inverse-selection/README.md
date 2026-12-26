# Complete nuclear inverse subset selection and sharp oversampled Schatten frontiers

26 December 2026. **Exact mathematical existence, isometric frames, every shape.** The proof gives all-shape nuclear bounds and recovers the near-square Frobenius lower via an ordered Gaussian spectral estimate. The [constructive supplement](CONSTRUCTIVE.md) gives deterministic polynomial-bit upper bounds for fixed rational p. No algorithm-time or ordinary matrix multiplication exponent claim.

For an n-by-r real isometry U, 1<=r<n, select m rows, r<=m<=n, of full column rank. Write ell=m-r, s=n-r, d=n-m=s-ell, R=min(r,s), D=min(r,d), M=min(s,m). For any fixed Schatten index p>0 define the worst-case minimum sum of inverse singular values to the p-th power:

    B_p = sup_U min_(I: |I|=m,rank U_I=r) sum_j sigma_j(U_I^dagger)^p.

There are positive constants depending only on p such that

    c_p [r-D+(n M)^(p/2) sum_(j=1..D)(ell+j+sqrt(R))^-p]
 <= B_p <=
    C_p [r-D+(n M)^(p/2) sum_(j=1..D)(ell+j)^-p].                    (1)

For p=infinity the corresponding worst-case minimum operator norm is between constant multiples of max(1,sqrt(n M)/(ell+1+sqrt R)) and max(1,sqrt(n M)/(ell+1)). When d=0 all inverse singular values are exactly 1 and all formulas mean the trivial answer. These bounds are simultaneously sharp in their powers/shape dependence for **EVERY 0<p<=1, INCLUDING EXACT SQUARE SELECTION m=r**, and for **EVERY p>1 (including infinity) throughout ell>=sqrt(R)**. They also match for p<=1 when ell is arbitrary, tending to zero or huge. In particular at m=r the nuclear inverse norm has complete worst-case law

    B_1 = Theta(r-R + sqrt(n R) log(2+R)).

For p=2, (1) recovers the full square-root oversampling matching and n sqrt(R) square lower from the preceding source. For p=infinity the near-square oversampling lower now matches the optimal inverse spectral order on the same broad range. The lower is stronger than separated trace and operator norm bounds: there is ONE frame such that all eligible subsets have the ordered inverse profile in the proof. A SINGLE selected basis can meet the upper bounds for both p=2 and p=infinity, and by interpolation all p>=2, with constants. For 0<p<2 the upper is an existence for each p, not one universal simultaneously optimal basis. For 1<p<=infinity at ell<sqrt(R) the matching problem remains open; in particular this is not the unrestricted real GTZ spectral inverse conjecture.

## 0. Direct primary literature and exact scope

[Avron–Boutsidis, arXiv:1201.0127v4, §4.1/§4.2](https://arxiv.org/pdf/1201.0127v4), explicitly leaves spectral and Frobenius gaps when selected size is (1+o(1)) times rank. [Kozyrev–Osinsky 2507.20435v1, eq. (3), Table1 and §1.4.2](https://arxiv.org/html/2507.20435v1) provides recent spectral upper and direct competitors; distinguishes arbitrary weighted X relative-to-full pseudoinverse lower (tight in Frobenius) from the isometric problem. We do not confuse those. [Kozyrev–Osinsky 2610.08576v1 eq. (2)](https://arxiv.org/html/2610.08576v1) is the recent deterministic classical Frobenius bound. [Marcus–Spielman–Srivastava, Interlacing Families III, arXiv:1712.07766v1, Theorems 2.7, 2.10, 5.4, 5.7](https://arxiv.org/html/1712.07766v1) supplies the isotropic Jacobi root bound and interlacing machinery; its intro asymptotic tightness discussion concerns fixed aspect ratios or ambient growing much faster than rank, not uniform shrinking excess down to sqrt(rank). We explicitly credit those existing upper-root bounds, not a new scalar root theorem. [Many (most?) column subset selection criteria are NP hard, 2511.02740v2](https://arxiv.org/abs/2511.02740) studies arbitrary data optimization hardness, including p>2, not this minimax isometry law. Direct [Edelman–Rao random matrix theory](https://math.mit.edu/~edelman/publications/random_matrix_theory.pdf) Wishart joint eigenvalue normalization and Gaussian QR/Bartlett are classical; [Dumitriu–Edelman matrix models](https://math.mit.edu/~edelman/publications/matrix_models.pdf), Table1, gives the Laguerre normalizer. Classical Gaussian rectangular singular concentration is from Gordon/Davidson–Szarek. September 2026 [Holden RA18](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/references/holden-ra18-2026-09-13) already disproves the dimension-independent complex spectral extension, not the real or Schatten-nuclear law. Sun 2611.34506 and Petkov 2612.02360 are fixed-rank real GTZ results; we do not claim new exact real spectral GTZ. Fresh current arXiv/GitHub/2025–26 primary search on inverse Schatten/nuclear subset selection, Gaussian hard-edge tail, real row isometries found no same nonasymptotic all-shape nuclear law or ordered upper-tail matching used here. Determinants used below are classical exact polynomial/moment identities.

## 1. Uniform upper tail of several smallest Gaussian singular values

Let G be a (h+a)-by-h iid standard real Gaussian, 0<=a<=h. Denote its ascending squared singular values by lambda_j. For any prescribed B>0 there is C_B such that, uniformly for 1<=j<=h/2 and sufficiently large h,

    Pr{ lambda_j > C_B (a+j+sqrt(h))²/h } <= exp(-B h).             (2)

The proof uses the usual unordered real Wishart eigenvalue density with exponent alpha=(a-1)/2:

    Z_(h,alpha)^-1 prod_i lambda_i^alpha exp(-lambda_i/2) prod_(i<l)|lambda_i-lambda_l|,
    Z_(h,alpha)=2^[h(alpha+1)+h(h-1)/2]
       prod_(i=1..h) Gamma(1+i/2) Gamma(alpha+(i+1)/2) / Gamma(3/2).

It suffices a>=3, since adding enough independent rows to reach a'=3 increases every squared singular value and changes the threshold only by an absolute factor. Thus alpha>=1 throughout the moment estimates.

First, the determinant-moment ratio for dimension v and exponent beta>=1 has a simple uniform shift estimate:

    Zshift_(v,beta)(x)/Z_(v,beta) <= exp(2 beta sqrt(v x)),           (3)

where Zshift replaces lambda_i^beta by (lambda_i+x)^beta, x>=0. Let W be v-dimensional Wishart with v+1 Gaussian rows (exponent zero). This ratio is E det(W+xI)^beta / E det(W)^beta. By the L^beta Minkowski inequality and the elementary characteristic coefficient expansion, the beta-th root of the ratio is at most sum_(l=0..v) binom(v,l) x^l times the ratio of L^beta norms of a fixed (v-l)-principal minor determinant to the full determinant. By Gaussian QR/Bartlett, those determinant moments factor into independent chi-square moments of respective degrees v+1,v,...,l+2 and v+1,...,2. The norm ratio is at most 1/(l+1)! since ||chi²_k||_beta>=E chi²_k=k. Therefore the sum is <=sum_(l>=0)(vx)^l/(l!)²<=exp(2 sqrt(vx)), by squaring the exponential series with nonnegative terms. This proves (3), including real beta and no integer moment expansion assumption.

To bound the event with exactly q<j eigenvalues below x, separate the q low variables z in [0,x] and v=h-q others x+y. On the true domain all cross differences are nonnegative and at most y+x, so dropping their dependence on z and extending both banks' integration domains gives an upper bound

    Pr{#(lambda_i<x)=q}
     <= binom(h,q) x^E [Z_(h-q,alpha+q)/Z_(h,alpha)]
                       exp(-(h-q)x/2+2(alpha+q)sqrt((h-q)x)),        (4)
    E=q(alpha+1)+q(q-1)/2=q(a+q)/2.

Indeed rescale the low bank by x: its powers and Vandermonde supply x^E, and on unit cube all factors are <=1 (alpha>=0). The upper bank has exponent alpha+q in (3). For q=0 prefactor is exactly 1.

For 1<=q<=h/2, cancel products in the EXACT normalizers. Powers of 2 leave 2^-E and Gamma(3/2)^q. The remaining ratio is

    [prod_(i=h+1..h+q) Gamma(alpha+(i+1)/2)]
    /[prod_(i=h-q+1..h) Gamma(1+i/2)
      prod_(i=1..2q) Gamma(alpha+(i+1)/2)].                        (5)

The large numerator/denominator arguments pair with positive difference delta=(a+q-2)/2, whose q-fold sum is E-q. By log convexity of Gamma, Gamma(z+delta)/Gamma(z)<=(z+ceil(delta))^delta (interpolate to integer shift; delta=0 trivial). As a<=h+3, each such factor <=(C h)^delta. The low gamma denominator, by log convexity, is at least Gamma((a+q+1/2)/2)^(2q). Stirling lower with A=a+q>=3 implies this is >=exp(-C E) A^(2E-q/2). Since A^(q/2)<=exp(E) and binom(h,q)<=h^q, the entire prefactor in (4) is at most

    (C h x/(a+q)²)^E.                                             (6)

No uncontrolled asymptotic free energy term is used. Put y=sqrt(h x), choose x=C_0(a+j+sqrt(h))²/h. Then y>=sqrt(C_0)(a+q), y²>=C_0 h. The negative exponent in (4) is <=-y²/4, positive shift term <=2(a+q)y<=2 y²/sqrt(C_0). The log prefactor (6) is <=(A²/2) log(C y²/A²); because A/y<=1/sqrt(C_0), this is <=O(log(C_0)/C_0) y² uniformly, increasing constants if needed. Choose arbitrarily large constant C_0 so each q probability <=exp(-y²/8) and the union of <=h possibilities has mass <=exp(-Bh). This proves (2). The bound is for moderately severe right tail of ordered smallest eigenvalues, not a claim of sharp pointwise hard-edge distribution.

## 2. Lower: one frame, every subset, many small singular values

First r<=n/2, ell<=r/2. Draw raw 2r-by-r G, whiten V=G(G^TG)^(-1/2); with positive probability (G^TG >= c r I in PSD order) by classical Gaussian extreme singular estimate. Replicate each row Q=floor(n/(2r)) times divided by sqrt Q, add zeros to form U; Qr>=n/4. Every eligible m-set induces support d0>=r with sum multiplicities<=m. Heavy set H counts>=2, h0<=ell; singleton set S counts=1. Project onto complement of actual Gaussian heavy rows with orthonormal P, dimension h=r-h0>=r/2, so the raw weighted Gram M0=sum c_i g_i^T g_i compresses to (G_S P)^T(G_S P) of gaussian dimension h, excess a=d0-r<=ell. Conditional on the heavy rows, singleton bank independent standard Gaussian. Union (2) over at most 3^(2r) support patterns and all j<=h/2. Taking B large makes total failure <.1. Thus positive probability all these events and whitening hold jointly, no independence assumption on those events. Multiplicities themselves disappear on this subspace.

Ascending eigenvalues of raw M0 are no larger than corresponding eigenvalues of compression, by Cauchy interlacing. The selected normalized Gram is (Q^{-1}(G^TG)^{-1/2} M_0 (G^TG)^{-1/2}); its ascending eigenvalues are at most (c Qr)^-1 times those of M0, the equivalent PSD product with M0^(1/2). Therefore for EVERY eligible selection and every 1<=j<=floor(r/4), the j-th largest inverse singular value obeys

    sigma_j(U_I^dagger) >= c sqrt(nr)/(ell+j+sqrt r).                (7)

This uses actual replicated frame, not independent repeated rows. In this regime D is comparable to r and M=min(s,m) comparable r. If ell>r/2 choose coordinate-replicated isometry with every row norm²<=2r/n. Then at least half the eigenvalues of every selected Gram are <=4m/n by trace, hence at least floor(r/2) inverse singulars >=sqrt(n/(4m)). Together with the universal r baseline singulars>=1, this gives the lower of (1) also when d<r or m is near n; here M comparable to m and ell comparable to m. Small fixed r handled by coordinate replication and adjusted absolute constants.

Next r>=n/2. Choose V n-by-s from the preceding construction with raw 2s-by-s G and let U be its orthogonal complement. For J=I^c of size d, eligible I iff V_J has full row rank, and nontrivial inverse singular values of U_I are exactly those of V_J (plus r-d unit labels). This follows from Gram identities U_I^TU_I=I_r-U_J^TU_J, V_JV_J^T=I_d-U_JU_J^T. Eligible J contains no zero row or duplicate copies. Thus raw J has d distinct Gaussian rows. For ell<=s/2, d>=s/2, apply (2) to this d-by-s bank transposed (h=d,a=ell) and union over 2^(2s) distinct raw sets and j<=d/2. The whitening product comparison is now (V_J V_J^T <= (cQs)^(-1) G_J G_J^T in PSD order), giving for first floor(d/2) inverse singulars (c sqrt(ns)/(ell+j+sqrt(s))). For ell>s/2, use V built by coordinate replication; on every eligible J its selected Gram is diagonal with entries <=2s/n, all d inverse singulars >=sqrt(n/(2s)). The remaining r-d unit labels are exact. Again small fixed s and d=0 trivial.

For any fixed index p>0, the first constant fraction of the displayed profile has sum comparable to the full sum up to D, since terms decrease and D is comparable to the selected fraction in the small-ell regimes. In the large-ell regimes all target terms comparable and baseline r-D accounted for. Taking p powers (or j=1 for infinity) proves lower (1).

## 3. Spectral/Frobenius simultaneously, and the fractional trace upper

Set V an orthogonal complement to any U and consider positive-volume choices of J of size d=s-ell from V. For d=0 stop. Write H_J=V_J V_J^T. If d>r, H_J has d-r unit eigenvalues; if r>d, U_I Gram has r-d unit eigenvalues. Other eigenvalues coincide including rank tests, by Section 2. The monic average characteristic polynomial q_d(x) of H_J is, by differentiating the full projection characteristic, the normalized (n-d)-th derivative of x^(n-s)(x-1)^s. It has positive roots since det expectation positive and derivative roots in [0,1]. For 1<=j<=D, repeated derivative interlacing yields lambda_j(q_d) >=lambda_min(q_(d-j+1)). Direct MSS 1712.07766 Theorem 5.7 for q_(d-j+1) gives

    lambda_j(q_d) >= (ell+j-1)² /
      [sqrt(s(m+j-1)) + sqrt((d-j+1)r)]²                           (8)

when ell+j-1>0 (rationalizing their exact root bound). For ell=0,j=1 use reciprocal trace below to get lambda_min>=1/Phi(0). For all ell>=0, this implies q_d's smallest D roots are at least c(ell+j)²/(n M): if r<=s and ell<=r/2 use j<=r, m<=1.5r; if ell>r/2 use j<=r<=2ell, m comparable to ell; if r>=s denominator <=4ns. In the ell=0,j=1 exception (Phi(0)=d(m+1)/(ell+1)=s(r+1)<=C nR). All extra d-D roots equal one.

For d-row volume sampling on V, choose J with weight det H_J (nonzero only). Cauchy–Binet gives total det binom(s,d), adjugate traces total (n-d+1)binom(s,d-1), including possibly singular J with nonnegative adjugates. Thus
(Phi(0)=sum_{j=1}^d 1/lambda_j(q_d)=d(m+1)/(ell+1)).
For every t>=0, the expectation of the determinant ratio det(I+t H_J^-1) over positive-volume J is **at most** q_d(-t)/q_d(0) (singular J contributions to numerator omitted, nonnegative). Jensen log yields the common bound

    E log det(I+t H_J^(-1)) <= log(q_d(-t)/q_d(0)).

For every 0<z<1, the elementary positive integrable identity
(integral_0^infty log(1+t/a)t^(-1-z) dt = c_z a^(-z)) follows by rescale/integration by parts. Tonelli and the exact polynomial factors give
(E tr H_J^(-z) <= sum_j lambda_j(q_d)^(-z)).
Subtract common unit labels d-D or add r-D as appropriate: the expected p-th Schatten inverse power of U_I for p=2z is at most r-D +sum_{j<=D} lambda_j(q_d)^(-p/2). Thus there exists an eligible subset meeting (1)'s upper via (8), for all 0<p<2, including the complete nuclear and quasi-norm regimes. p=2 follows directly by volume cofactor bound or finite z→1. This is not a new DPP sampler; it is a log-determinant expected-power comparison to the exact average polynomial.

For simultaneous spectral and Frobenius bounds when p>=2, choose t_0>0 equal to half a valid lower bound gamma on lambda_min(q_d), including ell=0 as above. Then Phi_q(t_0)=sum 1/(lambda-t_0)<=2Phi(0). Set alpha_0=1/[4Phi(0)]. The least root of q_d+alpha_0 q_d' (alpha-min) is strictly above t_0, since its below-spectrum zero solves Phi_q(x)=1/alpha_0. There exists an actual J for which the least root of p_J+alpha_0 p_J' is at least this root: take the usual principal-deletion tree (all future uniform averages normalized derivatives of the currently retained principal characteristic polynomials). Siblings share common interlacing by Cauchy; every convex combo real rooted, and differentiating preserves it. Applying (1+alpha_0partial) also preserves real-rootedness of real-rooted polynomials (its roots interlace with the originals plus one below). Linearity and the common-interlacing criterion plus min-root selection in MSS Theorems 2.7/2.10 now give the actual leaf. Equivalently use their Theorem5.4 after removing the common zero factors for the fixed complement cardinality. This is an existence via transformed interlacing, not a free computation of roots.

That same J has lambda_min(H_J)>t_0 and tr H_J^-1<=sum 1/(lambda_i(H_J)-t_0)<=4Phi(0). It is full rank. When ell<=R/2, Phi(0)<=C nR/(ell+1), gamma>=c(ell+1)²/(nR); for ell=0 this uses reciprocal trace. Hence for p>=2, excluding the exact unit labels,

    sum_(j<=D) sigma_j(U_I^dagger)^p <=
 C_p (nR)^{p/2}/(ell+1)^{p-1}
 <= C'_p (nM)^(p/2) sum_(j=1..D)(ell+j)^(-p).

The first bound interpolates the simultaneous operator and trace, and the last uses D comparable to R here. For p=infinity the spectral bound directly suffices. For ell>R/2, use just the same spectral root lower gamma>=c ell²/(n M); then each of the D nonunit labels is bounded by the order of sqrt(n M)/(ell+j) (all these j<=D<=R are comparable in this regime). This proves the upper of (1) everywhere. Transformed interlacing also yields a single subset achieving both Frobenius and spectral orders in the matching regime, not simply two unrelated selections.

Finally compare the sums in (1). If ell>=sqrt R, every denominator agrees up to factor2. If ell<sqrt R and R sufficiently large, D>=R/2 and M comparable to R; for p<1 the bulk j from R/4 to R/2 already accounts for order R^(1-p), and for p=1 the sum over sqrt R<=j<=R/2 is order log(2+R), the same order as the harmonic upper. Finite small R is absorbed by constants. This proves the claimed exact orders. For p>1 and ell<sqrt R there is a remaining genuine factor gap, not an asserted proof.

## 4. Finite exact verification

The companion fixture evaluates rational projection characteristic coefficients, literal principal complement Grams, expected det ratios including zero-volume sets, transformed derivatives and shifted trace identities, and exact gamma-index cancellations and chi-square determinant moment ratios. The analytic tail and Jensen proofs are separate; finite controls do not certify a stochastic simulation or a new numerical runtime. The constructive supplement is separately reproduced.
