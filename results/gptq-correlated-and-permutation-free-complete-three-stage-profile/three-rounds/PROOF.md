# Three sign-only Hadamard rounds are sufficient, and two are not

26 December 2026. A sharp universal round count for the natural-order free-compression and high-rate GPTQ pivot law. This companion requires no independent input or output permutation. It also extends the positive result to general deterministic projections upon adding a trailing sign diagonal.

Let H_1,H_2,H_3 be any deterministic normalized real Hadamard matrices of the same order n; let D_1,D_2,D_3 be independent uniform sign diagonals. Put

    U=D_1 H_1 D_2 H_2 D_3 H_3.

Take any deterministic real symmetric positive definite Sigma with spectrum in [a_n,1]. For any fixed polynomial-size list of coordinate projections P (arbitrary subsets, not necessarily prefixes) and deterministic unit vectors v,w in their ranges, the full theorem (T) and corollary (G) of the [correlated fake-Haar companion](../correlated/PROOF.md) hold verbatim for U. In particular with any fixed theta in (0,2) and condition number <=(log(2n))^(2-theta), the actual individual relative pivots in ordinary fixed coordinate order converge jointly to the Haar profile, almost surely and with arbitrarily small polynomial failure for a vanishing bound. So does the actual high-rate basis gap. This is a joint statement over all deterministic Hessian sequences with uniform per-input estimates, not over matrices chosen using the three signs.

There is also a general-projection version: append one independent trailing sign diagonal D_4 to U. Then for arbitrary deterministic (not necessarily coordinate) orthogonal projections and their preselected test vectors or subspaces, all bounds (T) hold for U D_4. On coordinate compressions the trailing sign changes neither pivots nor determinants; it is unnecessary in the first assertion.

For Sylvester Walsh, three full sign-only rounds are the SHARP worst-input count for this universal local profile: one and two rounds fail for fixed-condition axis-aligned spectra and ordinary binary lexicographic order, whereas every fixed number of rounds >=3 works. The latter follows simply by conditioning on any earlier rounds, using the last three independent rounds and the uniform bound. This is about the specific alternating full sign/transform architecture and the universal pivot law; it is not a lower bound for arbitrary structured fast rotations, total quantization rate, or an embedding property. The rotation takes O(n log n) scalar arithmetic per vector without a dense orthogonal matrix or a random permutation.

## 0. Scope and direct prior gate

The primary [How Much Does Random Rotation Help GPTQ? Sharp Worst-Case Rate Gaps in the High-Rate Regime, arXiv:2611.01669v1](https://arxiv.org/html/2611.01669v1), Appendix A.5, distinguishes one and two sign-only Hadamard rounds from the liberating signed-permutation versions; it leaves the general question of obtaining the Haar law with those cheap rotations unresolved. Section E.3 reports structured alignment in actual two-round experiments. Our previous [published result](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/4d4b6ece952d781899e282d3dbb868902681be61/results/gptq-fast-rotation-local-pivot-and-polarized-rate-frontier) proves exact two-round failure for one deterministic aligned sequence without an output permutation, and shows that an independent random output order restores the local law. Here we retain the natural fixed order and add one sign/Hadamard round. This gives a sharp positive threshold of three in the actual sign-only Sylvester architecture, including growing polylogarithmic condition numbers. The opposite correlated fake-Haar matching upper is independently proved in the companion. Neither result solves the broader Question 3.3 about more general deterministic Hadamard replacements in [Anderson-Farrell, arXiv:1302.5688v4](https://arxiv.org/pdf/1302.5688).

Fresh direct arXiv/GitHub/2025-26 searches for three-stage nonpermuted Hadamard compression, sign-only free compression and GPTQ local inverse pivots found no matching theorem. The primary A.5 named gap and its distinction between normalized trace and local inverse diagonal are the precise comparator. We use the classical [Hanson-Wright inequality, Rudelson-Vershynin arXiv:1306.2872](https://arxiv.org/abs/1306.2872) and the elementary counting Holder argument of the companion, not a claim that a finite number of fast transforms generates Haar rotations. The recent December [Less Random, More Incoherent, arXiv:2612.01389v1](https://arxiv.org/abs/2612.01389) has a different calibration-dependent range objective. The primary paper credits prior approximate-message-passing universality results (Dudeja et al. 2023) for algorithmic dynamics; this is a compression and matrix-element theorem, not an AMP analysis.

## 1. Two preliminary stages flatten every centered power

Write V=D_1 H_1 D_2 H_2 and X=V^T Sigma V. Let J denote a maximum power degree of size O(log n), and m_j=tr Sigma^j/n. For any A0>0, with failure O(n^-A0),

    max_{1<=j<=J} max_{u,v}|(X^j-m_j I)_(u,v)|
      <= b_n=C_A0 sqrt(log(2n)/n).                         (1)

Here and below the constants are uniform over Sigma with norm <=1. We recall the proof for this actual distribution. For deterministic symmetric C with norm<=1, H^T D C D H has (i,j) entry equal to a Rademacher quadratic form with coefficient matrix the symmetrization of diag(h_:i) C diag(h_:j)/n, where h=sqrt(n)H is the sign array. Its spectral norm is <=1/n, Frobenius norm <=1/sqrt(n), and conditional sign mean is n^-1 sum_u h_ui h_uj C_uu. Hanson-Wright gives failure <=2 exp[-c min(n b^2,n b)] for a deviation b. In the first round, need only the diagonal entries of all centered powers; their conditional means are exactly m_j. Union over nJ coordinates. In the second round condition on the complete first rotation. For an off-diagonal entry the constant diagonal m_j cancels by Hadamard column orthogonality, and the remaining conditional mean has magnitude <= the first-round maximum diagonal error. Apply the independent second-round quadratic-form bound, union over n^2 J, and enlarge C_A0. The polynomially many powers including J growing logarithmically cause only a constant change in the logarithmic guard. No condition bound or Gaussian surrogate enters (1).

If f is any polynomial of degree at most J with tr f(X)=0 and coefficient l1 norm ||f||_1, then

    f(X)=sum_{j>=1} f_j (X^j-m_j I),
    max_(u,v)|f(X)_(u,v)| <= b_n ||f||_1.                 (2)

The coefficients of f may be selected before the draw or can depend on the deterministic marginal moments; the inequality follows algebraically on the simultaneous event (1).

## 2. A sign-parity rooted moment lemma with zero-diagonal intermediate factors

Now condition on X satisfying (1). The third random sign D=D_3 is still fresh. Let A_j=f_j(X) be centered polynomials of degree at most J. Take any deterministic (under this conditioning) zero-diagonal matrices C_1,...,C_(ell-1) and unit vectors u,z. They need not be entrywise flat. Consider the actual scalar

    Z = u^T D A_1 D C_1 D A_2 D ... C_(ell-1) D A_ell D z.          (3)

For positive even h, expand h dependent copies of this scalar, all using the SAME third sign. For complex-adjoint conventions one would use h/2 conjugated copies; only the real case is claimed here. The 2 ell h index slots come from the A-factor endpoints. Every such slot is separately multiplied by its corresponding entry of D. Thus terms vanish on sign averaging whenever any label occurs an odd number of times.

For each remaining exact equality partition pi, the A-factor absolute entries are bounded by b_n^(ell h) product_j ||f_j||_1^h. Pull that bound out. The remaining factors consist of h copies of each C_j and h copies of each of the two unary endpoint vector factors. Every slot belongs to exactly one remaining factor function: an endpoint vector or an endpoint of a C matrix. In a surviving even partition, an equality block representing just the two endpoints of a SINGLE matrix factor contributes zero because that C_j has diagonal zero. There are no other blocks occurring in exactly one factor function. All other free labels are incident with at least two different remaining functions, counting loops once and counting each unary endpoint vector once. Drop distinctness across blocks of pi to bound the absolute sum. Apply successive counting-measure Holder as in Section 1 of the companion: sum out a variable appearing in d>=2 declared factor functions with exponent d in each, and continue; all nested d-norms are bounded by l2 norms. Each C contributes its Frobenius norm, each endpoint vector its l2 norm one. The bound is valid for disconnected unions of paths and repeated matrix factors. Since there are at most (2ell h)^(2ell h) partitions,

    ||Z||_(L^h(D)|X)
       <= (2ell h)^(2ell) b_n^ell product_j ||f_j||_1 product_j ||C_j||_F
       <= n^-1/2 (2ell h)^(2ell) (C_A0 sqrt(log(2n)))^ell
             product_j ||f_j||_1 product_j ||C_j||.              (4)

No independent random order or uncorrelated intermediate factors are required. In particular the C_j may be dense and strongly structured. The zero-diagonal property, not entrywise smallness of the C_j, is the key additional hypothesis.

## 3. Literal compression words and the growing degree guard

Let P be a coordinate projection of rank k, and B=(P H_3^T D X D H_3 P)|ran(P). In any reduced alternating centered word of the companion's Section 3, the X-algebra factors, conjugated by D H_3, are f_j(X) with trace zero. The other algebra factors are centered polynomials g_j(P). Put

    C_j=H_3 g_j(P) H_3^T,      u=H_3 v,     z=H_3 w.

Each C_j has EXACTLY ZERO diagonal: every squared Hadamard entry is 1/n and g_j(P) is diagonal of trace zero. Its operator norm is at most the coefficient l1 norm of g_j. The actual tested reduced word is (3), including all endpoint multiplications and all signs. Thus (4) applies.

For clarity, the expansion ledger in the companion can be run with coefficient l1 norms instead of operator norms. A product in either polynomial algebra has coefficient l1 norm at most the product of those norms, and taking its trace mean has absolute value at most its coefficient l1 norm because the underlying variables have norm <=1. Centering costs at most twice that norm. The same 7-per-appended-factor recurrence follows. We keep polynomial representations rather than expanded matrices, with degree in X at most the original moment degree d. Hence the total weighted coefficient l1 norm of all reduced words is <=7^(2d). After endpoint P factors are removed, the no-X terms give exactly the same free-compression scalar as in the companion; each other term has the form (3). Conditional on the good preliminary event, Minkowski and (4) yield

    || v^T B^d w - (v^Tw) integral x^d d(nu_n)_(k/n)(x) ||_(L^h(D)|X)
     <= n^-1/2 exp(O_h(d log(2d)) + O(d log log(3n))).           (5)

This is the same degree ledger required in the companion to run the Chebyshev inverse polynomial of degree D~c log n/loglog n. The constant may depend on the desired polynomial failure and the number of probes. Taking the preliminary flattening failure small enough, using Markov conditionally and then unconditioning proves the simultaneous polynomial discrepancy bound. Add the two absolute Chebyshev errors and use the exact scalar free-compression identification as before. In a preselected subspace all basis matrix elements are charged, while the two approximation errors have the same operator-norm bound, without a rank multiplier. Therefore (T), its full subspace version and (G) follow with the same stated growing-condition regime. For each fixed d the same proof gives the uniform local polynomial moments; it implies (L) for every fixed t when the empirical measures converge.

## 4. General deterministic projections with a trailing sign

To treat arbitrary deterministic orthogonal projections P, attach an independent D_4 after H_3 and condition on that sign as well. If Q=P-(k/n)I, the diagonal of

    H_3 D_4 Q D_4 H_3^T

has sign expectation zero and deviations <=b_n by the same Hanson-Wright argument as in Section 1. Union over all coordinates and the preselected polynomial-size family of projections. Since for any centered polynomial g(P), g(P)=(g(1)-g(0))Q, and |g(1)-g(0)|<=sum_{j>=1}|g_j|, each transformed centered polynomial has maximum diagonal magnitude <=b_n ||g||_1. (The formula remains true when k=n, in which case both sides are zero.) Set u=H_3 D_4 v and z=H_3 D_4 w. Replace the transformed C_j by its off-diagonal part C'_j; it has zero diagonal and norm <=(1+b_n)||g_j||_1. Telescoping the product difference term by term bounds the absolute scalar error by

    (ell-1) 2^ell b_n product_j ||f_j||_1 product_j ||g_j||_1

for b_n<=1, since ||f_j(X)||<=||f_j||_1 and all signs are orthogonal. This bound is deterministic on the two good events, regardless of D_3. The off-diagonal word satisfies (4) conditional on X,D_4; the latter are independent of D_3. The telescoping error is n^-1/2 times a factor absorbed by the same exponential degree ledger in (5). This proves the claimed arbitrary-projection version. In the coordinate-projection case the D_4 merely conjugates the output by diagonal signs; in particular it changes neither inverse diagonals nor Cholesky pivots.

## 5. Sharpness in the fixed-order Walsh architecture

Take n=2m and a fixed spectral pair 0<lambda_-<lambda_+<=1, Sigma=diag(lambda_+ I_m,lambda_- I_m). Define a0=(lambda_++lambda_-)/2, b0=(lambda_+-lambda_-)/2. With the Sylvester H_n=H_2 tensor H_m, the first sign commutes with Sigma, and a single transform gives the exact block matrix [[a0 I_m,b0 I_m],[b0 I_m,a0 I_m]]. Thus its leading half has zero centered spectral variance, whereas the free half-compression has variance b0^2/2. Its first m pivots are a0. At k=m the Haar comparator h_nu(1/2)=sqrt(lambda_+ lambda_-) is strictly smaller than a0, so the uniform individual-pivot law fails.

After a second independent sign and Walsh transform, the exact leading half is a0 I_m+b0 H_m C H_m where C consists of independent fair signs on the diagonal, the product of the preceding two sign blocks. The opposite half is a0 I_m-b0 H_m C H_m and the cross block is zero. Its leading-half empirical spectral law converges to the original two-point measure and its variance to b0^2, again not the free half-compression. For lambda_+=1,lambda_-=1/4 the actual normalized log determinant of the leading half differs from the Haar prefix limit by (1/2)ln(9/8), as established by the literal calculation in the published previous result. This rules out uniform Haar pivots at a condition bound of four. These two explicit inputs show that one and two full natural-order Sylvester sign rounds cannot yield the universal local law. The preceding sections show that three suffice, even for an arbitrary sequence of deterministic normalized Hadamards and all deterministic covariance eigenbases. No contradiction with the published two-round rate obstruction, or claim about unrelated JL embedding round complexity, is intended.

## 6. Reproduction

The rational checker verifies the exact two-stage diagonal/power Fourier mean, the zero diagonal of transformed coordinate-centered projections, the literal third-stage rooted-word expansion averaged over all possible signs with every equality parity pattern, the generalized Holder estimate including endpoint unary factors, the trailing-sign arbitrary-projection telescoping identity, actual three-round Cholesky pivot identities, and the one/two-round aligned obstructions. All controls are finite exact algebraic tests. They do not certify asymptotic probability tails or measure real LLM quantization error.
