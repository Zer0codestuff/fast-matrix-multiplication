# Complete description complexity of data-dependent GPTQ rotations

26 December 2026. A high-rate information and orthogonal-circuit theorem. Fix a spectral bound a in (0,1), and let H range over real n-by-n SPD matrices with a I <= H <= I. The condition cap kappa=1/a>1 is fixed. For an orthogonal rotation R, use the actual fixed-order squared Cholesky pivots pi_j of R^T H R. Put

    F(A) = (sum_j pi_j(A))/n,    g(A)=det(A)^(1/n),
    Delta(A) = (1/2) log_2(F(A)/g(A)).

This is the high-rate, equal-step, entropy-coded GPTQ basis gap in the November 2026 primary paper, not the weight-side cost, the total rate-distortion curve or fixed INT4 behavior.

A rotation codebook is an arbitrary finite public list of exact orthogonal matrices known in advance, independently of H. The encoder sees H, may compute without restriction, and sends an index; the decoder realizes that rotation. Public random codebooks/seeds independent of H are allowed, as is private encoder randomness. The message bound is the number of bits for selecting the rotation, not the size or runtime of the public catalogue. If an ordering is selected, it is included in the rotation/description. For every H require Delta(R^T H R)<=eps with probability at least 2/3; deterministic success is permitted. Let B*(n,eps;a) be the minimum worst-case number of communicated bits (allowing <=2^B choices, or variable lengths <=B with an immaterial +1).

**Theorem.** There is eps_0(a)>0 such that, for all sufficiently large n and 0<eps<=eps_0(a),

    B*(n,eps;a) = Theta_a(n²+n log(1/eps)).                     (T)

The upper can be attained by a deterministic finite public catalogue, with no efficient search/storage assertion. The lower permits an arbitrary input-dependent choice, complete access to H and public randomness. It is not a bound for quantizing the whole H or for a decoder that already knows H. For fixed error below the positive typical Haar gap, even the decision of which data-dependent rotation to use costs order n² bits in this model.

**Continuous fast-rotation corollary.** For any fixed improvement below the limiting Haar basis gap on the balanced two-point spectrum {a,1}, an adversarial SPD matrix of this spectrum cannot attain that improvement using fewer than c_a n²/log(2n) total support-size units of data-dependent coordinate Householder gates, even with exact unrestricted real angles and data-dependent gate locations; the same conclusion holds for planar Givens gates, counted per gate. Arbitrarily many known data-independent orthogonal transforms at prescribed locations may be inserted without cost in this representation lower bound. If their choices or placements are adaptive from a finite library, charge their label choices as well. Signed permutations selected adaptively can be represented by O(n) elementary coordinate gates and charged accordingly. Thus a subquadratic (up to logs) data-dependent orthogonal elementary-gate representation cannot universally replace waterfilling. A dense geometric mean decomposition can attain zero basis gap using an order-n² gate representation, giving the matching exponent in this specific representation model. This does not lower-bound arbitrary real circuits or vendor kernels, or the time to compute a single dense rotation. A structured rotation family with a short public codebook is covered even if its maps are not elementary-gate products.

**Shared rotation corollary.** For independent Haar eigenbases of q deterministic-equal-spectrum Hessians of the same two-point law, if q is sufficiently large depending on a desired fixed improvement d>0 (but independent of n), then with probability tending to one there is NO common orthogonal rotation, even dense or arbitrarily encoded, whose mean high-rate basis gap across all q Hessians improves on the typical Haar gap by d. A quantitative sufficient q is C_a d^-2 log(2/d) for small d. Each Hessian individually has a geometric mean rotation of zero gap. This is a genuine simultaneous-basis obstruction. One rotation for all these Hessians is not the same problem as separate per-layer rotations.

## 0. Direct primary prior gate

[Keung, Cui, Ma, Cid-Sueiro and Cheng, Revisiting Error Feedback for Model Quantization, arXiv:2610.18139v1](https://arxiv.org/abs/2610.18139), October 2026, already proves the exact rotation/minimum trace n det(H)^(1/n) via geometric mean decomposition. [Jiang-Hager-Li, The geometric mean decomposition, LAA396 (2005)373-384](https://people.clas.ufl.edu/hager/files/gmd.pdf) gives the classical GMD, including an SVD-based sequence of Givens rotations and an alternative direct algorithm. Iterative and divide-and-conquer GMD algorithms without SVD preprocessing are also prior (e.g. [arXiv:1311.0433](https://arxiv.org/abs/1311.0433) and Chen-Hwang T-Vehicular Technology 2013). There is no novelty claim here for geometric mean equalization, sparse Givens implementation of a general orthogonal matrix, or geometric mean's optimality. The direct [Frerix-Bruna ICML 2019, Theorem 1 and Lemma 1](https://proceedings.mlr.press/v97/frerix19a/frerix19a.pdf) uses a covering argument and product telescoping for the familiar n²/log n lower on approximating a prescribed generic Haar basis in matrix norm. Section 5 uses the same elementary covering mechanism, but targets the scalar high-rate pivot objective, for any rotation attaining it rather than an approximation of a specified basis.

[Li, How Much Does Random Rotation Help GPTQ? Sharp Worst-Case Rate Gaps in the High-Rate Regime, arXiv:2611.01669v1](https://arxiv.org/html/2611.01669v1), Sections 2-4 and 8-9, proves the limiting gap after Haar and discusses data-dependent GMD separately. In particular its Theorem 1 and profile/compression identities supply the positive Haar limiting gap for the balanced nonconstant two-point distribution, and its Theorem 2 is a worst-spectral result for random rotations. The [previous exact-real local-law release](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/da7db916cd0800ee63ede7dad534feca8b430b8b/results/gptq-correlated-and-permutation-free-complete-three-stage-profile) treats prescribed fast random rotations; that result is not an adaptive rotation bound. This note asks the different question of information and circuit complexity of choosing a rotation based on the input. [SpinQuant, arXiv:2405.16406](https://arxiv.org/abs/2405.16406) learns rotations, but does not state worst-case description complexity; [Less Random, More Incoherent, arXiv:2612.01389v1](https://arxiv.org/abs/2612.01389) optimizes activation-range objectives with a signed-permutation alignment. Neither asserts the present high-rate uniform guarantee.

Fresh searches of 2025-26 arXiv, GitHub and older GMD/limited-feedback literature for data-dependent rotation codebook lower bounds, GPTQ high-rate gap and geometric mean decomposition description complexity found no matching theorem. Classical sphere and Haar group concentration is credited precisely below; we use [Meckes, The Random Matrix Theory of the Classical Compact Groups, 2019, Theorems 5.16-5.17](https://case.edu/artsci/math/esmeckes/Haar_book.pdf) or equivalent Gromov-Milman concentration, not a new general concentration theorem. The new ingredients are the collective pivot-gradient bound, a tiny-tolerance sequential lower, and a uniform Rayleigh-geometric-mean small-ball lower that gives the matching catalogue upper. The prior arbitrary optimum alone cannot yield this description dependence. Negative search is not proof of absence.

## 1. The entire pivot mean has Lipschitz constant O(1/sqrt(n))

For A in [a I,I], define v_j in the first j coordinates as the unique minimizer of v^T A v with v_j's j-th coordinate one and all higher coordinates zero; earlier coordinates are free. The minimum is exactly the squared Cholesky pivot pi_j. It lies in [a,1] since the norm of v is at least one, and e_j is feasible. Let G collect all v_j as columns. The normal equations imply (A v_j)_i=0 for i<j, so v_i^T A v_j=0 for i<j, and

    G^T A G = diag(pi_1,...,pi_n),      ||G|| <= a^-1/2.         (1)

Here || || is operator norm. Each minimizer is smooth in entries of A on this positive domain. Its stationarity and fixed j-th coordinate imply the differential d pi_j[E]=v_j^T E v_j for symmetric E (the derivative of the minimizer contributes zero). Thus

    grad F(A) = G G^T/n,       ||grad F(A)||_F <=1/(a sqrt(n)).

The spectral interval is convex, hence this yields the Frobenius global Lipschitz bound by integrating along line segments. Also d log g(A)[E]=tr(A^-1 E)/n, of Frobenius gradient norm <=1/(a sqrt(n)). Since F>=a,

    |Delta(A)-Delta(B)| <= C_a ||A-B||_F/sqrt(n)                 (2)

for both in the interval. Conjugation of a fixed Lambda in this interval satisfies ||V^T Lambda V-W^T Lambda W||_F <=2||V-W||_F, so exactly the same order of Lipschitz constant holds as a function of its orthogonal basis. The collective bound uses (1); adding separate individual pivot Lipschitz constants would lose a factor sqrt(n).

Take Lambda with floor(n/2) eigenvalues a and rest 1. The limiting geometric mean g_*=sqrt(a). By primary Li Theorem 1, for Haar V the pivot mean of V^T Lambda V converges in probability to D(nu)>g_* for nu=(delta_a+delta_1)/2. Strictness follows from the nonconstant decreasing profile h_nu(t) having arithmetic mean D(nu) and geometric mean g_*. That profile identity is the primary one, not an independent assumption about random eigenvectors. Uniform boundedness implies convergence of the expectations of F and Delta. Let d_*(a)>0 be the limiting basis gap.

Haar O(n) is the union of two cosets, but for Lambda diagonal a reflection commuting with Lambda maps the two components and leaves the conjugated matrix unchanged; their F and Delta distributions coincide. We may therefore apply the classical SO(n) concentration theorem (Meckes Theorems 5.16-5.17, Hilbert-Schmidt distance), which gives exp(-c n t²/L²) for an L-Lipschitz function. By (2), for all large n and any fixed eps <= eps_0(a) chosen below d_*(a)/4,

    Pr_V(Delta(V^T Lambda V)<=eps) <= 2 exp(-c_a n²).           (3)

For any deterministic R, the transformed matrix R^T V^T Lambda V R has exactly the same distribution, by Haar invariance. Consequently ANY predetermined codebook of at most 2^B rotations (even dense) has success probability on this single random input law at most 2^B times (3). Selecting the rotation adaptively from that list cannot evade the union bound. Condition on the shared public randomness, which is independent of the input, then average the same bound. Private randomness and free access to H also cannot improve the chance that the list contains at least one success. To succeed with probability 2/3 on every H requires B>=c_a n². This handles fixed target accuracies, including all eps smaller than eps_0(a).

## 2. Tiny tolerance adds n log(1/eps) bits

We retain the same random two-point ensemble. Since products of Cholesky pivots equal determinants, for x_j=ln(pi_j/g(Lambda)) we have sum x_j=0 and |x_j|<=ln(1/a). If Delta<=eps then (1/n)sum exp(x_j)<=2^(2eps). The elementary Taylor bound exp(x)>=1+x+(a/2)x² on this interval yields

    sum_j x_j² <= C_a n eps                                 (4)

for eps<=eps_0. Choose M_a sufficiently large. In particular at least floor(n/8) of the first floor(n/4) pivots must satisfy |x_j|<=M_a sqrt(eps), for all large n: otherwise (4) would be exceeded. The corresponding interval for pi_j has length <= C_a sqrt(eps).

Expose the Haar column basis sequentially. Conditional on the first j-1 columns, the next is uniformly distributed on the unit sphere of their orthogonal complement of dimension m=n-j+1. The conditional pivot is its Rayleigh quotient on the current effective Schur complement S in this complement. The inverse of S is the compression of Lambda^-1 to that complement, by the block inverse identity. For j<=floor(n/4), each of the two eigenspaces of Lambda has intersection with the complement of dimension at least floor(n/2)-(j-1), hence at least n/5 for all large n. Their vectors are exact eigenvectors of the compressed inverse with eigenvalues 1/a and 1, respectively. Therefore S has BOTH a and 1 as eigenvalues with multiplicity at least n/5, regardless of earlier columns.

For a uniform sphere vector, let X,Y be its squared masses in these two extreme eigenspaces, of dimensions r,s respectively. Condition on H0=X+Y and on all remaining directions/weights; X/H0 is independent of them and Beta(r/2,s/2). This follows by representing the vector as independent standard Gaussians normalized by their norm. The beta density has maximum O(sqrt(n)) when both shape parameters are Theta(n): its mode stays a fixed distance from the endpoints and the second derivative of its log density has magnitude O(n) in an O(1/sqrt(n)) interval around the mode, so normalization bounds the mode height by O(sqrt(n)). Also E 1/H0 = (m/2-1)/((r+s)/2-1)=O(1) from the beta integral; if there is no remaining space H0=1. Given the other data, the Rayleigh quotient is affine in X/H0 with slope (1-a)H0. Every interval of length u has conditional probability at most C_a sqrt(n) u after averaging H0. This bound is UNIFORM over the previously revealed column basis.

By the tower rule, the probability constraints on any given set of k of the first floor(n/4) pivot indices simultaneously hold is at most min(1,C_a sqrt(n eps))^k, without independence assumptions on the pivots. Union over sets of size floor(n/8), at most 2^n sets. Combining with (4) proves

    Pr(Delta<=eps) <= 2^n min(1,C_a sqrt(n eps))^floor(n/8).     (5)

The same codebook union argument therefore implies

    B >= c n log(1/eps) - O_a(n log(2n)).

Together with (3), this is Omega_a(n²+n log(1/eps)) for all eps in the claimed range. For example when log(1/eps)<=C n the n² term dominates, and beyond a large constant times n the error term is absorbed in the logarithmic lower. This is not a claim that the pivots are independent or that a joint density of the whole pivot vector factors.

## 3. Uniform probability of a Rayleigh quotient near the geometric mean

We need a uniform lower bound, even for an arbitrary residual spectrum. Let S have m>=2 eigenvalues a<=lambda_i<=1 with geometric mean gamma. For any 0<eta<=1/4, a uniform unit vector x satisfies

    Pr(|x^T S x/gamma-1|<=eta) >= exp(-C_a m) eta.               (6)

Proof. Work in the eigenbasis. By AM>=GM>=HM and continuity, there exists s in [0,1] such that weighted average sum_i lambda_i w_i / sum_i w_i equals gamma, for weights w_i=lambda_i^(-s) in [1,1/a]. The endpoints s=0 and 1 give AM and HM. This choice is analytical and not part of the encoding algorithm. Set alpha_i=w_i(lambda_i-gamma); their sum is zero. Let z_i be independent standard real Gaussians and consider the tilted direction y_i=sqrt(w_i)z_i/(sum_j w_j z_j²)^(1/2). From the polar-coordinate integral of a Gaussian with covariance diag(w), its density relative to uniform sphere measure is

    (product_i w_i)^(-1/2) (sum_i y_i²/w_i)^(-m/2) <= a^(-m/2).

Thus any tilted event of probability p has uniform-sphere probability at least a^(m/2) p. If all alpha_i vanish then S is scalar and the event is certain. Otherwise put A=sum_{alpha_i>0} alpha_i=-sum_{alpha_i<0} alpha_i>0. Choose indices p,q with alpha_p maximal positive and -alpha_q maximal negative; write b=alpha_p, c=-alpha_q. Both lie in [A/m,A] and are at most 1/a.

Condition on all t_i=z_i² other than p,q lying in [1/2,2]. This costs probability at least exp(-C m) by independence, and fixes E=sum_{i not p,q} alpha_i t_i with |E|<=2A. If E>=0, constrain t_p to [1,2], fixed positive probability. The root for t_q that makes the full numerator zero is

    t_q^*=(E+b t_p)/c,       0 <= t_q^* <= 4m.

If E<0, constrain t_q in [1,2] and solve analogously for t_p^*=(-E+c t_q)/b in [0,4m]. In either case choose the remaining independent chi-square variable in the interval from its root to its root plus min(1,eta a² m/2). That interval has length at least c_a eta and lies in [0,4m+1]. The chi-square-one density is e^(-t/2)/sqrt(2 pi t) for t>0, hence throughout that range has a lower bound exp(-C m) (with constants adjusting for m=2). The possible singular density at zero only helps. The weighted denominator is >=m/2, since w_i>=1, the m-2 conditioned squares are >=1/2, and the fixed one of the last pair is >=1. The numerator magnitude is at most (1/a)(eta a² m/2)<=eta a times the denominator. This enforces the claimed relative Rayleigh accuracy, because gamma>=a. The total tilted probability is >=exp(-C m)c_a eta. Transfer by the density bound to obtain (6), including m=2. No inverse power of the spectral range or separate assumption about how many distinct eigenvalues there are.

## 4. Matching catalogue upper by sequential GM targeting

Fix any H in the spectral interval. Draw a Haar orthogonal basis sequentially, and at a step where m dimensions remain let S_m be the conditional Schur complement on them. Its eigenvalues remain in [a,1] by the compressed inverse identity. Let gamma_m be its geometric mean. Conditional on every revealed prefix, (6) gives probability >=exp(-C_a m) eta for its next actual pivot pi to satisfy |pi/gamma_m-1|<=eta. When only one dimension remains its pivot is gamma_1 exactly.

On success at every step m=n,...,2,

    log gamma_(m-1) = log gamma_m - (log pi - log gamma_m)/(m-1),

because det S_m = pi det S_(m-1). The individual pivot log error relative to its current GM is <=2 eta. Consequently EVERY pivot satisfies |ln(pi/g(H))| <= C eta log(2n). Their logarithmic sum relative to g(H) is exactly zero regardless of success. With eta=c sqrt(eps)/log(2n) and c sufficiently small, the errors all have magnitude <=1; using e^x<=1+x+C x² on [-1,1] proves Delta<=eps/2 (decrease c to account for the logarithm base). The success probability of the entire sequential event, by conditional multiplication, is at least

    p = exp(-C_a n²) eta^(n-1)
      >= exp[-C_a' (n²+n log(1/eps))].                       (7)

This is valid uniformly for every H, including nearly scalar matrices. The n log log(2n) overhead is absorbed by n².

Now take a Frobenius net of the entire SPD spectral interval at radius r=c_a eps sqrt(n), choosing net points in the interval. An ordinary volumetric maximal packing in the n(n+1)/2-dimensional symmetric Euclidean subspace, where all matrices have Frobenius norm<=sqrt(n), has size at most (C_a/eps)^(n(n+1)/2). Use independent Haar rotations, M=ceil((log net_size+2)/p) in a public catalogue. Each fixed net point fails with probability <=(1-p)^M<=exp(-pM), union over the net. Hence some fixed finite catalogue has success on every net point. Bound (2), invariant under orthogonal conjugation, then gives Delta<=eps on ALL H by taking its successful neighboring rotation. A tiny additional margin also allows approximating the finite catalogue by rational orthogonal matrices, which are dense (e.g. approximate each planar rotation by a rational unit-circle parametrization and use the exact finite product). No representation of arbitrary real numbers is required for the existential fixed catalogue. The number of bits to select an element is

    log_2 M <= O_a(n²+n log(1/eps)),

since log(log net_size+2) has lower order. This matches the lower. The catalogue itself can be exponentially large and costly to search; it is independent of H and not part of the message count. This is an information theorem, not an efficient algorithm for computing a short rotation from a Hessian.

## 5. Continuous gate circuits and a common-rotation obstruction

For a coordinate Householder on support of size k, parameterized by a unit vector on that support, its matrix is I-2 vv^T and depends on v with Frobenius Lipschitz constant at most 4. Permitted zero/sign coordinate changes fit the same bounded-support gate model (a planar rotation is a product of two support-two Householders). For a sequence of gates with total support size K and at most K nonempty gates, there are at most exp(O(K log(2n))) choices of support sets, gate sizes and topology: encode each chosen coordinate and delimit its gate. Fixed input-independent orthogonal transforms between gates do not affect the following bound. A Euclidean unit-sphere net per support of size k at radius rho has size <=(C/rho)^k. Approximate each vector to rho=min(1,c_a d sqrt(n)/K) for a fixed desired gap margin d>0. Telescoping products of exact orthogonal matrices gives total Frobenius matrix error <=4 K rho <=C_a d sqrt(n) by choosing the constant sufficiently small (the rho=1 case satisfies the same bound if K is very small). Thus by (2), a circuit beating the Haar gap by d implies some element of its finite net beats it by d/2. For K<=n² total net size is exp(O_(a,d)(K log(2n))). Arbitrarily adaptive continuous parameters and gate locations are covered, not just finite bit parameters. Apply concentration of Delta around its limiting Haar gap d_*(a), using the threshold d_*-d/2 instead of eps_0 in (3). If K<c_(a,d) n²/log(2n), the union probability tends to zero. Consequently some fixed Hessian of the stated spectrum defeats every such circuit. The usual dense GMD orthogonal basis can be realized by O(n²) planar gates, so this is a tight exponent bound up to the log for attaining a nontrivial gap improvement. If extra gates from a public finite dictionary are adaptively selected/interleaved, add their log number of possible choices to the net entropy; fixed interleavings are harmless. We do not extrapolate to arbitrary arithmetic circuits exploiting nonorthogonal intermediate factors.

For the common-rotation claim take q independent matrices H_i=V_i^T Lambda V_i, V_i Haar. At any fixed R, the mean of their gaps is a function of q independent SO(n) rotations with Lipschitz constant C_a/sqrt(q n) for the product Frobenius l2 metric, by Cauchy-Schwarz over the q terms. Haar coset invariance as before and the tensorized concentration theorem (Meckes 5.16-5.17) give probability <=2 exp(-c_a q n² d²) of improvement by at least d/2 below its limiting expectation d_*(a), for large n depending on d. Cover ALL O(n) by a Frobenius net at radius c_a d sqrt(n), of size <=(C_a/d)^(n²) using its ambient n²-dimensional Euclidean ball of radius sqrt(n). The mean gap is Lipschitz in R by (2), independent of q, so any common rotation improving by d would give a net element improving by d/2. Union failure tends to zero for q>=C_a d^-2 log(2/d). This is an arbitrary common rotation lower, not an assertion about fixed distributions of real trained layers. Separate per-Hessian GMD rotations remain possible.

The [wide-condition companion](../wide-condition/PROOF.md) tracks all condition dependence, giving the complete frontier for arbitrary kappa>=2, the exact quadratic gate regime at polynomially growing condition, and ordinary finite-grid lower bounds.

## 6. Exact reproduction and boundaries

The finite rational checker verifies actual Cholesky residual vectors and (1), exact differential formulas via determinant-ratio derivatives, literal compressed inverse/Schur identity and retained multiplicities for two-point spectra, the uniform-Rayleigh proof's two-coordinate cancellation and its denominator-relative inequality, sequential determinant recurrence, and exact rational gate-product telescoping controls. It does not empirically establish the Haar concentration or probability asymptotics. Those arguments are above. This is a theoretical high-rate basis-gap result, not a practical quantization benchmark or an ordinary MM exponent result.
