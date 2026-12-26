# Complete isotropic free compression for correlated fake Haar rotations

26 December 2026. A uniform local theorem, including the shared signed-permutation rotation and a growing-condition regime. All assertions concern exact-real or complex matrix algebra, not a low-bit quantization benchmark.

Let U_n be a random n by n unitary matrix, invariant in law under simultaneous conjugation by every deterministic real signed permutation. Suppose that almost surely each entry has magnitude at most mu_n/sqrt(n), with mu_n <= (log(2n))^C for a fixed C. In particular both of the following laws satisfy the hypotheses with mu_n=1:

    U_n = W^* H W,                 U_n = W_1^* H W_2,

where H is any normalized real Hadamard or complex flat unitary, W is one uniform signed permutation, and W_1,W_2 are independent uniform signed permutations. The first law uses a SINGLE shared W. Nothing about the input-coordinate order is independent of its rotation in that case.

Let Sigma_n be any deterministic Hermitian positive definite matrix with spectrum in [a_n,1]; let nu_n be its empirical measure. For each preselected deterministic orthogonal projection P of rank k>=1, use the actual compression B_P=(P U_n^* Sigma_n U_n P)|ran(P). Write (nu_n)_t for its free-compression comparator at t=k/n. This is the law of p x p in the normalized corner of a tracial probability space with positive x of law nu_n and a free projection p of trace t. The two endpoints are interpreted by continuity.

**Theorem.** For any fixed 0<zeta<1/4 and any fixed A0,s>0, take at most n^s preselected deterministic projections and test pairs v,w of unit vectors in their respective ranges. For all sufficiently large n, there is c>0 depending only on A0,s,zeta,C such that, for D=floor(c log(2n)/log log(3n)) and a=min(a_n,1/2), outside probability O(n^-A0),

    | v^* B_P^-1 w - (v^*w) integral x^-1 d(nu_n)_(k/n)(x) |
       <= n^(-1/2+zeta) + 4 a^-1 exp(-2D sqrt(a)).              (T)

This holds jointly over the whole preselected family; no independence between its compressions is needed. It also holds in operator norm after restriction to any preselected test subspaces V of dimension r<=n^(1/2-2zeta) in ran(P), with right side n^-zeta + 4 a^-1 exp(-2D sqrt(a)). Here one counts their r^2 ordered basis test pairs in the polynomial-size family. For fixed spectral lower bound the right sides vanish. They also vanish for any a_n >= (log(2n))^(-2+theta), for fixed 0<theta<2. The same results hold almost surely along the dimensions when A0>1, with no across-dimension independence. The theorem concerns deterministic probes or subspaces selected BEFORE the draw, not all vectors of a growing random eigenspace or arbitrary inputs selected after observing U.

**GPTQ corollary (full fake-Haar open upper).** In the fixed coordinate order, let pi_k be the actual Cholesky squared pivots of U^* Sigma U. Define

    T_n(s) = integral x/(s+x) dnu_n(x),
    T_n(s_t)=t,
    h_nu(t)=t s_t/(1-t),  h_nu(0)=AM(nu), h_nu(1)=HM(nu),
    D(nu)=integral_0^1 h_nu(t)dt,
    Delta(nu)=(1/2) log_2(D(nu)/GM(nu)).

As in the primary GPTQ paper, the high-rate basis gap of B=U^* Sigma U is Delta(B)=(1/2)log_2[(sum pi_k/n)/GM(nu_n)]. Under either of the two flat laws above, and in fact under the theorem's general hypothesis, when a_n >= (log(2n))^(-2+theta),

    max_{1<=k<=n} |pi_k / h_(nu_n)(k/n) - 1| -> 0,
    |(sum pi_k/n)/D(nu_n) - 1| -> 0,
    |Delta(B)-Delta(nu_n)| -> 0                                 (G)

with the same arbitrarily small polynomial failure for a vanishing bound and almost surely. The empirical measures need not converge, and the estimates are uniform per input. In particular the shared-W law in Proposition 7(ii) of the primary paper has exactly its Haar limiting rate gap and its sharp worst spectral gap at every fixed condition bound, resolving the remaining matching upper in Appendix A.5. The theorem also gives a quantitative result for a growing polylogarithmic condition bound. We make no joint claim for condition number polynomial in n, for permutations omitted from the shared-W law, or for finite-rate GPTQ model accuracy, hardware speed, energy, or ordinary matrix multiplication exponent.

For Sylvester Walsh, the specified rotations take O(n log n) scalar arithmetic per vector. Merely having a fast rotation does not establish a faster full GPTQ implementation.

## 0. Prior art and the precise missing statement

The primary [How Much Does Random Rotation Help GPTQ? Sharp Worst-Case Rate Gaps in the High-Rate Regime, arXiv:2611.01669v1](https://arxiv.org/html/2611.01669v1) proves the Haar law (Theorem 1) and determines its sharp worst spectral rate gap (Theorem 2). Appendix A.5 lines 755-814 gives a lower bound for rotations satisfying free compression condition (L), including the explicitly correlated fake Haar W^* H W in Proposition 7(ii). It states that the matching upper needs uniform concentration of a single inverse diagonal; the independent variant is discussed as an example. Trace convergence alone was not enough. This note proves the individual relative pivot law even for the correlated law and arbitrary preselected compressions and probes. It uses no random reordering independent of U. The previous [independently ordered local-pivot result and fixed-order sign-only obstruction](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/4d4b6ece952d781899e282d3dbb868902681be61/results/gptq-fast-rotation-local-pivot-and-polarized-rate-frontier) intentionally left the shared-W case open. That sign-only counterexample is unchanged.

The main mathematical predecessor is [Anderson and Farrell, Asymptotically liberating sequences of random unitary matrices, arXiv:1302.5688v4](https://arxiv.org/pdf/1302.5688), in particular their multilinear chi-chi inequality (Theorem 4.2, formula (23)) and asymptotic liberation theorem (Theorem 2.8). Our proof uses their equality-partition mechanism with a simple explicit degree bound in the special case of full permutation invariance, followed by application to products of disconnected rooted traces with a centered rank-one factor. We do not claim a new general chi-chi inequality or a new trace-level freeness theorem. It is the low-Frobenius-norm deterministic probe in this multilinear estimate that supplies the missing local concentration. The 2020 [Vazquez-Becerra trace fluctuation paper, arXiv:2006.08902](https://arxiv.org/abs/2006.08902) and permutation-invariant conditional moment results in [arXiv:1805.07045](https://arxiv.org/abs/1805.07045) address related but distinct settings. The December 18 [Hexagon strong-freeness preprint 2612.03894v1](https://hexagonmath.org/2612.03894v1) is about normalized traces and polynomial operator norms, which alone do not control the deterministic test-vector matrix elements used here. That Hexagon identifier is on a different server from arXiv. We do not rely on its unrefereed conclusions. [Less Random, More Incoherent, arXiv:2612.01389v1](https://arxiv.org/abs/2612.01389) is an empirical/calibration-dependent Hadamard alignment proposal for activations, not this fixed-input local law.

Fresh same-scope searches on arXiv and GitHub, including 2025-26 isotropic Hadamard compression and GPTQ inverse-pivot results, found no matching answer to that primary A.5 question. This is not a claim that the elementary multilinear application below has never been observed elsewhere.

## 1. An explicit multilinear bound from full permutation invariance

Let M_1,...,M_m be deterministic complex matrices of order n, each of trace zero. For 2m indices i write

    A(i)= product_{j=1}^m M_j(i_(2j-1),i_(2j)).

Suppose F(i) is invariant under every simultaneous permutation of its labels, and is zero whenever some label occurs an odd number of times. We prove

    |sum_i F(i) A(i)| <= (2m)^(6m) ||F||_infinity product_j ||M_j||_F.       (1)

This is the full-invariance special case of Anderson-Farrell's Theorem 4.2 with an explicit, deliberately loose constant.

Partition the indices by their exact equality pattern pi; there are at most (2m)^(2m) patterns. F is constant on each pattern and zero unless all its blocks have even cardinality. Fix a surviving pi. The sum of A(i) over that pattern can be expressed by ordinary partition-lattice Moebius inversion as the sum over coarser partitions rho>=pi of

    mu(pi,rho) sum_{i: rho <= Pi(i)} A(i).

In the inner sum each block of rho has an independent free label; DISTINCTNESS is no longer enforced across blocks. The coefficient is a product of signed factorials (s-1)! where s counts how many pi blocks merged in one rho block. Thus |mu| <= (2m)! <= (2m)^(2m), and there are at most (2m)^(2m) coarsenings. Every rho block has even size because pi did.

If a block comprises exactly the two endpoints of one matrix factor and nothing else, the corresponding independent sum is tr M_j=0. Otherwise every free variable appears in at least two DIFFERENT factor functions. Indeed each variable appears in at least two index slots, and a single factor has only two endpoints. Loops are counted once as a function of one variable, not twice. Now bound the absolute unrestricted sum by the product of Frobenius norms. Eliminate free variables one at a time. For a variable appearing in d>=2 factors, use counting-measure Holder with exponent d on each of those factors, replacing each by its l^d norm over the eliminated variable. Its other declared variable, if any, remains. An iterated norm with exponents >=2 is at most the ordinary l^2 norm on the factor's remaining-at-start index table: replace each nested l^d by l^2, using monotonicity of the outer norm. A loop's initial norm is only the l^2 norm of its diagonal and is also bounded by its matrix Frobenius norm. Each surviving factor is replaced by a scalar after all its variables are eliminated. This proves the claimed product bound. Declared dependency counts of the other variables have not changed during eliminations, even when a particular numerical table happens to be constant. No dimension factor is incurred. Summing the partition bounds proves (1).

This argument requires full permutation invariance, which is stronger than the hypothesis of the general Anderson-Farrell chi-chi theorem. The elementary proof is included to track the degree constant, rather than to replace that broader theorem.

## 2. Moment bounds for rooted alternating products

Write tau(A)=tr(A)/n, and assume each deterministic A_j and C_j in this section has trace zero. Set X_j=U^* A_j U. Fix an alternating word

    Z = X_1 C_1 X_2 ... C_(l-1) X_l,                    (2)

with l>=1. Let v,w be deterministic unit vectors. Put M=w v^* - (v^*w) I/n; it has trace zero and Frobenius norm at most one, as orthogonal projection of w v^* onto the trace-zero matrix subspace. Thus

    v^* Z w - (v^*w) tau(Z) = tr(Z M).

For a positive even h take h/2 copies of this trace and h/2 conjugated copies, without introducing independent rotations. On expanding their product there are m=2 l h deterministic matrix factors, each with two index slots, and exactly m entries of U,U^* or their conjugates. Every deterministic index slot is paired with precisely one such entry endpoint. The expected product of these entries is F(i). Simultaneous signed-permutation conjugation invariance makes it invariant under label permutations. A diagonal sign flip on a label multiplies the product by (-1)^(its number of slots), so its expectation is zero whenever that number is odd. Also |F|<= (mu_n/sqrt(n))^m. This expansion is valid for a union of disconnected trace cycles, not only one trace. These observations check all hypotheses of (1). All A and C factors have Frobenius norms at most sqrt(n) times their operator norms. The h copies of M have Frobenius norms at most one. Applying (1) gives

    ||v^*Zw - (v^*w)tau(Z)||_(L^h)
      <= (4lh)^(12l) mu_n^(2l) n^-1/2
          product_j ||A_j|| product_j ||C_j||.              (3)

The trace-zero requirement applies to deterministic factors, not to the matrix Z itself. The h copies may be fully correlated; no conditioning on a permutation or order was used.

For comparison, exactly the same argument for the normalized trace of a *cyclically* alternating centered word with l factors of each kind gives its L^h norm bounded by (4lh)^(12l) mu_n^(2l) n^-1 times the product of factor norms. There is no low-Frobenius probe, but the h factors 1/n in the normalized traces contribute n^-h before taking the h-th root. For an alternating word with BOTH ends from the same algebra, rotate cyclically in the trace and multiply its last and first factors. Split their product into its trace mean and centered part. The centered branch is cyclically alternating; the scalar branch is shorter with possibly both ends now of the other kind. Repeat, ending if there is just one centered trace, which is exactly zero. In each split the absolute scalar coefficient times the product of remaining norms plus the product of centered norms grows by at most 3. Thus for an alternating centered word of length at most L (including (2)), the L^h norm of its normalized trace is at most

    n^-1 exp(O_h(L log(2L)) + O(L log mu_n)) product of original norms.

This combines the cyclic estimate and at most L splits. Combining with (3), the deterministic tested entry of a word (2) has L^h norm bounded by n^-1/2 times that same exponential form. All constants are uniform in the deterministic matrices and probes. Purely deterministic words in the unrotated algebra are not claimed to have scalar tested entries.

## 3. Free comparison, growing degree, and the full inverse law

Fix a deterministic P of rank k, t=k/n, and put X=U^* Sigma U. For d>=1, the actual compression power B_P^d tested on v,w in ran(P) is v^* X P X ... P X w with d copies of X. The physical maps of the two algebras are polynomials in Sigma conjugated by U, and polynomials in P. Their trace means are deterministic. Expand the word into a scalar plus alternating centered factors using the following elementary multiplication rule. Maintain a sum of alternating centered words. Append the next factor F of norm <=1 as tau(F) I + (F-tau(F)I). If the new centered factor has the same algebra type as the last centered factor, merge them, then again split into scalar plus centered part. Every summand is again alternating and centered. Scalar coefficients are accumulated separately. The total weighted norm of the expansion, defined as sum of absolute scalar coefficients times the product of its factor norms, increases by at most 7 per appended factor: the initial scalar branch costs at most 1; the centered branch costs at most 2 if types differ and at most 2(1+2)=6 after same-type merging. The empty initial word has weight one. Thus this weight is at most 7^(2d) for the degree d compression moment, and no word is longer than 2d.

At either end, any centered polynomial of P acts by its scalar value at 1 on a unit vector in ran(P). Remove such endpoint factors, multiplying the coefficient by numbers of magnitudes at most their operator norms. Every nontrivial reduced word containing an X factor now has precisely form (2). The bound of Section 2 applies uniformly to its deterministic tested entry. Words with no X factor evaluate exactly as a scalar times v^*w. To identify that scalar, do the identical algebraic expansion in the abstract tracial algebra of x of empirical law nu_n and free projection p of trace t. The normalized corner trace of a centered alternating word containing an x factor is zero. After deleting endpoint p-algebra factors, the remaining word starts and ends with an x-algebra factor, and its corner mean is tau(p Z)/t. Expand p=t I+(p-tI): both full traces vanish by freeness. Pure p-algebra words evaluate at 1 just as above. This identifies the scalar as the d-th free-compression moment. The same conclusion holds when t=1, with p=1. Importantly no factor 1/t enters the estimate of the actual tested entry, so even k=1 is covered.

Minkowski, the total expansion weight, and Section 2 give for fixed even h

    || v^* B_P^d w - (v^*w) integral x^d d(nu_n)_t(x) ||_(L^h)
       <= n^-1/2 exp(O_h(d log(2d))+O(d log mu_n)).           (4)

The constant term d=0 is exact. This proof also applies to powers with coefficients from different deterministic bounded matrices of the rotated algebra, though only the single positive Sigma power is needed in this note.

For the inverse use the polynomial

    Q_D(x) = T_D((1+a-2x)/(1-a)) / T_D((1+a)/(1-a)),
    p_(D-1)(x) = (1-Q_D(x))/x,

where T_D is the degree D Chebyshev polynomial of the first kind, and a=min(a_n,1/2)>0. Then Q_D(0)=1 and p is a polynomial; on [a,1],

    |1/x-p_(D-1)(x)| <= 2 a^-1 ((1-sqrt(a))/(1+sqrt(a)))^D
                      <= 2 a^-1 exp(-2D sqrt(a)).            (5)

Indeed the numerator Chebyshev is bounded by one and the denominator is at least half the D-th power of (1+sqrt(a))/(1-sqrt(a)). The coefficient l1 norm of the numerator is at most 15^D by the usual Chebyshev recurrence, since the affine argument has coefficient l1 norm at most 7. The denominator is >=1. Subtracting from 1 and dividing by x (the constant term cancels) gives coefficient l1 norm at most 1+15^D. These bounds are uniform even as a tends to zero.

Both the actual compression and its free comparison have spectra in [a_n,1], by the order inequality a_n P<=PXP<=P and its identical abstract version. Apply (4) termwise to p_(D-1), retaining the uniform coefficient and expansion norms. Fix even h large enough that zeta h/2 > A0+s+2. With D=floor(c log(2n)/log log(3n)), choose c sufficiently small, using the constants of (4), h and the fixed polylog exponent for mu_n. For all sufficiently large n the L^h norm of this tested polynomial discrepancy is at most n^(-1/2+zeta/2). Markov at n^(-1/2+zeta) and a union bound over the n^s preselected pairs give the advertised failure. Finally add each of the two absolute approximation errors (5). This proves (T). For a whole test subspace of rank r, the polynomial discrepancy matrix has operator norm at most r times its largest tested entry in an orthonormal basis. The approximation errors separately have the same operator-norm bound (5), not r times it. This proves the claimed subspace law. The inverse error vanishes in the stated growing-condition regime because D sqrt(a) is then at least a constant times (log n)^(theta/2)/log log n, dominating log(1/a).

## 4. The actual GPTQ consequence

Take P to be the leading k-coordinate projection and v=w=e_k. No randomization of the order is inserted. The elementary Schur complement identity gives e_k^*B_P^-1 e_k=1/pi_k. The reciprocal of the integral in (T) is h_(nu_n)(k/n) by the free-compression harmonic-mean identity in Proposition 1(a) of the primary GPTQ paper (with the stated endpoint conventions). Both inverse quantities are at least one, since the input spectral upper bound is one. Hence the relative pivot error |pi_k / h_(nu_n)(k/n)-1| is at most the absolute inverse discrepancy. This yields the first statement of (G) uniformly over all k with polynomial failure as in (T), including the first pivot.

The profile h_nu is decreasing, with values in [a_n,1], by the primary paper's profile lemma. The right-endpoint Riemann sum differs from its integral by at most 1/n, since the upper and lower Darboux sums telescope. The integral is at least a_n, so its relative Riemann error is at most 1/(n a_n). Uniform relative pivot error then gives relative mean-pivot error tending to zero. The determinant geometric mean is invariant under unitary conjugation. Taking the logarithm of the mean ratio hence proves the rate-gap convergence without a condition-dependent amplification of the pivot error. Borel-Cantelli gives the almost sure assertions for summable polynomial failures, with no independence of rotations across dimensions.

For each fixed a>0, the primary paper's Theorem 2 maximizes the limiting Haar functional over all measures on [a,1]. Our convergence is uniform in the per-input estimates and does not need a limiting empirical law. Thus no preselected sequence of Hessians at that spectral bound can exceed the same extremal gap asymptotically, and diagonal quantile matrices at an extremizing measure attain it. This transfers the established extremal value; it is not a new extremal-measure calculation. The independently ordered two-Walsh positive result and the fixed-order sign-only obstruction of the previous release concern different laws and still hold. The [three-round companion](../three-rounds/PROOF.md) proves the sharp natural-order sign-only round threshold.

## 5. Exact controls

The standard-library rational checker verifies actual shared signed-permutation Hadamard matrices and their coefficient invariance, exact contraction of a disconnected product of two traces using the SAME rotation, partition-lattice cancellation and the Frobenius bound on tested equality patterns, literal alternating-word reductions for dense rational projections and deterministic test vectors, the free-compression scalar independently through noncrossing-partition cumulants, rational Chebyshev residual polynomial identities, and actual inverse and determinant-ratio pivots. These are finite exact algebraic tests. They do not prove probability tails, the free-probability identity, or actual low-bit performance. The probability and uniformity proofs are in Sections 1-4.
