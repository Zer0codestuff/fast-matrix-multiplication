# Complete price of PSD domination: symmetric positive rank-r approximation from one original index set, uniformly in Schatten exponent

December 26, 2026.

Let A be any real symmetric or complex Hermitian positive semidefinite n-by-n matrix, 1<=r<=n, 0<=epsilon<=1/4. Choose ONE set I of actual original column indices. Require a symmetric/Hermitian PSD rank-at-most-r approximation X in range A[:,I] (hence same row index set; e.g. X=A[:,I] M A[I,:], M PSD). Do **not** require X<=A. The minimum universal count for relative Schatten-p quasi-norm approximation to the best rank-r matrix is, with absolute constants uniformly over ALL real 0<p<=infty,

    0<p<=2:       Theta(min(n,r/epsilon)),
    2<=p<infty:   Theta(min(n,n^(1-2/p)(r/Delta)^(2/p))),
                   Delta=(1+epsilon)^p−1,
    p=infty:      Theta(n).

The zero tolerance interpretation is all n in the worst case. This is exactly the one-sided rank-constrained original-column phase diagram, now for an actual symmetric PSD rank-r output using the same index set on both sides. In contrast, the independently established dominated Nyström rank-r frontier (0<=X<=A) in the [dominated Nyström rank-r proof](../cur-and-dominated-nystrom/README.md) has transition at p=1, with count Theta(min(n,n^(1−1/p)(r/Delta)^(1/p))) for p>=1. Thus the price of Loewner domination is mathematically quantified, not an unexplained limitation of a particular algorithm. For example at p=2, fixed positive accuracy and r sufficiently small, unrestricted PSD rank-r count Theta(r) versus dominated count Theta(sqrt(nr)), a divergent ratio. Both retain actual rank r. This new theorem is not a claim that full conventional Nyström or its ordinary truncation attains the unrestricted PSD count; if the residual must be PSD its larger frontier is necessary.

For fixed rational p>0, ordinary rational A and positive rational epsilon, deterministic ordinary polynomial-bit selection and literal rational PSD output follow from proven one-sided procedures. No claim uniform in bit complexity over varying encoded p, no selected-only kernel query complexity, no practical timing or ordinary dense multiplication exponent.

## 1. Exact trace-power control for symmetrizing a rank-r projection

First assume p>=1 finite, set z=p/2, let P be any orthogonal projector of rank r, not necessarily onto eigenvectors of A. In compatible orthonormal coordinates write

    A = [A11 B*; B C],    C>=0,    G=B B*>=0,
    X=P A P=[A11 0;0 0]>=0,
    E=A-X=[0 B*; B C].

X is rank<=r, lies in the same column span, and need not be dominated by A. Orthogonal projection error on the left has squared nonzero singular values equal to the eigenvalues of

    D=C²+G.

Let E_+,E_- be the PSD positive and negative spectral parts; E=E_+−E_-, their ranges orthogonal. We prove

    tr |E|^p <= tr C^p + a_p (tr D^z − tr C^p),              (1)

where a_p=(1+2^(p−1))*max(2,2^z), in particular a_p<=4^p for all p>=1. This is a relative excess inequality, not a factor-a_p bound on the entire error. The baseline trace C^p is subtracted; that distinction pays the relative precision.

### Positive part via Schur inertia

For every t>0, the positive eigenvalue count of E−t I equals the positive eigenvalue count of its Schur complement C−t I + G/t, since leading block −t I is negative definite. Also

    t² I−t C−G >= (t² I−C²−2G)/2

by (tI−C)²>=0. Hence the number of eigenvalues of E strictly above t is at most the number of eigenvalues of C²+2G strictly above t². Strict inequality counts use the minmax inertia monotonicity and remain valid across ties. Integrating the tail counts, or termwise comparing sorted positive eigenvalues, proves

    tr E_+^p <= tr(C²+2G)^z.                                (2)

The use of the squared matrix C² is valid because C Hermitian; positivity of C is needed in the following distinct argument.

### Negative part charged to the POSITIVE trace-power excess

The vanishing top block of E implies E_+11=E_-11, and C>=0 implies E_+22=C+E_-22. For p>=1, pinching a PSD matrix decreases trace power, and tr(L+M)^p>=tr L^p+tr M^p for PSD L,M. Consequently

    tr E_+^p >= tr C^p + tr E_-11^p + tr E_-22^p.

For completeness the superadditivity follows by differentiating tr(L+tM)^p in t. For p−1 in [0,1] operator monotonicity gives tr M(L+tM)^(p−1)>=tr M(tM)^(p−1). For p−1>=1 use an eigenbasis of M and scalar Jensen in each diagonal entry of (L+tM)^(p−1), then the same comparison. Integrate; continuity handles singular matrices. At p=1 this is equality. Pinching is the average with conjugation by diag(I,-I), and follows by convexity of trace power.

If E_-=F F*, split F into its top/bottom row banks F1,F2. Its nonzero eigenvalues are those of F1*F1+F2*F2, so trace convexity gives

    tr E_-^p <= 2^(p−1)(tr E_-11^p + tr E_-22^p)
              <= 2^(p−1) (tr E_+^p−tr C^p).                 (3)

This avoids a mistaken pointwise claim that a PSD truncation of an arbitrary nonsymmetric approximation is norm-contracting. Equations (2) and (3) compare the actual symmetric residual at the actual selected rank-r subspace.

### Doubling a PSD addition at uniform cost in EXCESS

For A0,G>=0, consider f=tr(A0+tG)^z. If 0<z<=1, trace power concavity gives

    tr(A0+2G)^z−tr A0^z <=2[tr(A0+G)^z−tr A0^z].

For z>=1 put h(t)=tr(tA0+G)^z−tr(tA0)^z. Its derivative is nonnegative, by exactly the eigenbasis-Jensen or operator-monotone trace derivative proof above with A0 in place of M. Hence

    tr(A0+2G)^z−tr A0^z=2^z h(1/2)<=2^z h(1).

All comparisons are trace inequalities; no invalid matrix monotonicity for high powers. Apply with A0=C². Combining (2),(3), and the doubling inequality proves (1).

## 2. Absolute-constant sharp counts for actual PSD outputs

Take rank(P)=r; when rank A<=r use rank basis and reproduce A exactly. The compression C is PSD on n−r coordinates; Cauchy interlacing gives each ordered eigenvalue of C >= corresponding tail label lambda_(r+i)(A). Thus S=tr of optimal tail power <=tr C^p. In (1), a_p>=1, so

    tr|A-PAP|^p <= S+a_p [tr D^z−S].                       (4)

In contrast, for arbitrary projector rank m>r this interlacing baseline would not be true, and we do NOT claim the unrestricted rank-m projection architecture can use this proof.

Choose a rank-r original-column approximation (not necessarily symmetric) with relative POWER margin Delta'=Delta/a_p (with any fixed strict slack), via the earlier [uniform high-p](../uniform-high-p/README.md) and [uniform small-p rank-constrained](../uniform-low-p-rank-constrained/README.md) theorems. Orthonormalize its column space, and extend to rank r within the chosen column span if necessary, adding at most r original columns if its span has smaller rank. Orthogonal residual on the left is contractive in every Schatten norm, so its power <=(1+Delta')S. Equation (4) gives the desired actual PSD X=PAP in the same original column span, automatically in corresponding same row span. For p in [1,2], Delta/a_p corresponds to a norm tolerance comparable to epsilon by uniform scalar bounds, so count O(min(n,r/epsilon)). For p>=2, the rank-r one-sided formula is in Delta exactly; substituting Delta/a_p increases the count by factor a_p^(2/p)<=16. No worsening when p grows. At p=infty choose all columns; prior one-sided spectral lower implies necessity up to constants. At epsilon=0 exact best rank-r can be represented when all column span is acquired, and one-sided lower remains.

For 0<p<1 the dominated rank-r Nyström result in the [dominated Nyström proof](../cur-and-dominated-nystrom/README.md) (square-root column exponent 2p<2) already gives O(min(n,r/epsilon)) PSD rank-r in the selected span, even with PSD residual. No extension of trace convexity below p=1 is used.

For lower, every PSD X with the stated span/rank constraint is itself a one-sided rank-r original-column approximation. The preceding sharp uniform rank-constrained lower is realized on symmetric positive flat-tail blocks (A_N=ww*+tau(I−ww*) with ordinary rational tau>0, direct sums and zeros), so it applies unchanged even on PSD inputs, without a rectangular or nonsymmetric reduction. This closes all regimes and makes the price of domination an explicit consequence of two matched lower and upper results.

## 3. Exact ordinary finite-bit scope, no new eigenvector computation claim

For rational A, fixed rational p>0 and positive rational epsilon, use the preceding ordinary polynomial-bit one-sided selected span construction with strict power slack. Obtain an exact rank-r rational bank U_c inside the literal selected column span, using actual rational coefficient factors (its Gram is positive definite with ordinary polynomial height). Its projector P=U_c(U_c*U_c)^(-1)U_c* is rational, rank r and exactly Hermitian. The output X=PAP is precisely PSD rational, no numerical PSD correction and exact rank<=r. It admits the literal symmetric CUR factorization

    U_c=A[:,I] T,
    M=T (U_c*U_c)^(-1) (U_c* A U_c) (U_c*U_c)^(-1) T* >=0,
    X=A[:,I] M A[I,:].

The projector error bound and (4) apply to this actual rational subspace, without rounding the final normalized vectors. One-sided selection outputs may require extra positive slack in accuracy; account by factor two in Delta and corresponding absolute count. At p<1 use the exact rational dominated construction as before. At epsilon=0 the ideal rank-r optimum can require nonrational output; no exact rational optimum assertion. Not a new fast eigensolver or input-sparsity runtime.

## 4. Prior credit and novelty boundary

The PSD selected-subspace compression PAP and symmetric CUR form are standard; prior theoretical PSD/Nyström methods and perturbation scope include [Relative-Error CUR, Drineas–Mahoney–Muthukrishnan 0708.3696](https://arxiv.org/abs/0708.3696), [Boutsidis–Woodruff Optimal CUR 1405.7910](https://arxiv.org/abs/1405.7910) exact optimal Frobenius row/column counts without requiring same PSD span, [Wang–Gittens–Mahoney 1706.02803](https://arxiv.org/abs/1706.02803) rank-restricted trace-norm Nyström, [Gittens–Mahoney 2013](https://proceedings.mlr.press/v28/gittens13.html), [Chen–Epperly–Tropp–Webber CPAM 2025](https://onlinelibrary.wiley.com/doi/full/10.1002/cpa.22234), [Huang 2605.13437v2](https://arxiv.org/abs/2605.13437v2) local rank-truncated CUR tangent analysis, and [Park–Nakatsukasa 24M1660346](https://epubs.siam.org/doi/10.1137/24M1660346) stable oversampling. In particular no novelty for p=1 rank-restricted Nyström, p=2 optimal CUR count, standard compression, pinching, Schur inertia, eigenvalue minmax or trace-power convexity. Recent primary [A Sharp Unitarily Invariant Norm Bound for the Off-Diagonal Block Perturbation of a Hermitian Matrix, arXiv:2608.29009](https://arxiv.org/abs/2608.29009) studies changes of eigenvalues upon dropping off-diagonal blocks, including Schatten p>=2; different from an excess relative to optimal rank-r error with a same-index PSD representation. December 2026 direct arXiv/GitHub searches of symmetric PSD selected-span approximation, all-Schatten sample counts and rank-restricted Nyström did not reveal the above uniform phase diagram or its excess comparison (1). The contribution is the exact excess-preserving lift between a one-sided rank-r projection and same-span PSD output, and its consequence together with the previously proved uniform counts. No claim for general indefinite symmetric input or unrestricted rank-m reconstruction by this argument.

Exact controls check the literal PSD same-span output and Schur inertia on rational blocks, noncommuting trace power gain scaling in even-power cases, exact scalar block powers at other integer p and the excess comparison. Probability/large dimension sample-count results follow analytically from the preceding audited column selection proofs and inequalities, not experiments.
