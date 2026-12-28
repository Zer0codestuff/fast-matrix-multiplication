# Strong NP-hardness of rank-two NMF when its unique unconstrained optimum has exactly one negative entry

28 December 2026. **Theorem.** The squared-Frobenius rank-two nonnegative matrix factorization decision problem remains strongly NP-hard for strictly positive square integer input matrices X with the following simultaneous promises:

1. The unconstrained best rank-two approximation X_2 is unique, with strict first and second singular-value gaps.
2. Exactly one entry of X_2 is negative, all other entries strictly positive. Its negative position is prescribed in the reduction and can be supplied as part of the input.
3. All these entry sign margins and the gap in the decision objective are bounded below by an inverse polynomial (in fact below by absolute positive constants in the integer normalization), and all input entries and the threshold's numerator and denominator are bounded polynomially in the source size.

Thus the first violation of entrywise nonnegativity in the unconstrained rank-two optimum already creates strong NP-hardness. When there are zero violations, any nonnegative rank-at-most-two matrix has nonnegative rank at most two, and the unconstrained optimum is feasible; this classical easy case is unchanged. The promise here involves the exact truncated SVD and its unique physical matrix, not a numerically rounded or chosen-within-a-tie SVD. No actual finite-precision algorithm or hardware claim. The input need not be symmetric: a symmetric matrix's offdiagonal negative entries occur in pairs, and the one-negative promise is proved here in the ordinary (not symmetric) formulation.

## 0. Direct prior and precise new scope

A. Vandaele, [Strong NP-Hardness of Rank-2 Nonnegative Matrix Factorization](https://arxiv.org/html/2610.21874v1) (October 2026), proved the general fixed-rank-two hardness, even on integer symmetric positive definite input. His Section 4 explicitly asks about the case when the unconstrained rank-two approximation contains only a single negative entry. The reduction below uses his signed clique residual (and credits Belachew--Gillis's continuous clique characterization) and the anchor/Schur lower-bound principle in Lemmas 2--4. It does not claim general rank-two hardness anew. Vandaele also explicitly credits [Colbrook, OpenProblemsInNLA, September 11 2026](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/colbrook-factorization-2026-09-11/manuscripts/NM-03_rank_two_approximation_hardness.pdf) for the concurrent general rank-two NP-hardness result. The separate [binary-input hardness theorem](https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/19613b69) answers the other question in Vandaele §4; it does not imply the present one-negative promise. The new ingredient is an asymmetric signed residual block whose **unconstrained** singular optimum strictly dominates that of the clique block but whose **nonnegative** bilinear optimum is strictly smaller. A tailored positive rank-one anchor hides precisely one of the block's two negative singular-product entries without charging an expensive negative part in the hardness bound. A separated exact singular-dilation argument controls the actual unique global truncated SVD, not just the signed residual. Direct current arXiv/GitHub/2025--26 searches before the proof for this named one-negative promise and rank-two SVD violation complexity found the above explicit open question, not an equal-scope answer. Bounded prior assessment only.

## 1. Physical input, signed clique core, and asymmetric decoy

Take a Clique instance on s>=2 vertices with adjacency G and threshold J (1<=J<=s). Define integers

    M=8(s+1),   d=100000(s+1)^3,   a=d-2,
    P=10(d+M+s+2)^2,   H=1000000 P^6.

Here P is only a scalar upper budget and H is only an anchor entry. Put gamma=s/(s+1) and form the (s+2) by (s+2) real rational block matrix

    C_g=d I_s+G-gamma J_s,
    D=[[a,-M],[0,a]],
    C=diag(C_g,D).

J_s in this formula is the all-ones matrix. The matrix C_g is positive definite by strict diagonal dominance, and ||C_g||_op<=d+s by its absolute row sums. From the continuous clique characterization (Vandaele (6)--(8), credit Belachew--Gillis), its maximal nonnegative Rayleigh quotient is

    mu_g=d-1+omega(G)/(s+1).

It is also its nonnegative bilinear maximum over unit vectors: positive definiteness gives u^T C_g v <= sqrt(u^T C_g u)*sqrt(v^T C_g v) <= mu_g for nonnegative unit u,v, and the Rayleigh maximizer attains it.

The signed triangular block D is crucial. Its nonnegative bilinear maximum is exactly a, since for nonnegative unit vectors x,y,

    x^T D y <= a x^T y <= a,

with equality for either coordinate vector. On the other hand, changing the sign of the second row and column yields

    D_+=[[a,M],[0,a]].

Its largest singular value sigma is at least a+M/2=d+4s+2 by testing both positive uniform unit vectors. Its smaller singular value is a²/sigma<=a (determinant identity), and sigma<=a+M<2d. Its top left/right singular vectors for D_+ can be chosen strictly positive; in fact D_+D_+^T has first diagonal a²+M² and second a², with strictly positive offdiagonal aM, whereas D_+^T D_+ has the opposite diagonals. A direct eigenvector ratio (or swapping the two positive vector coordinates in the maximizing quadratic) shows the first left coordinate and the second right coordinate are each >=1/sqrt(2). Therefore the top rank-one component D_1 of D has both diagonals positive, both offdiagonals negative, and

    (D_1)_12 <= -sigma/2 <= -a/2,
    |(D_1)_21| <= sigma < a+M.

Thus C has a unique largest singular value sigma, simple and separated from its second largest by at least 3s+2, and its top singular component is precisely D_1 on the decoy block with zero elsewhere. Its nonnegative bilinear maximum is exactly mu_g>a: for any nonnegative unit x,y, split both by the blocks, apply the respective bilinear bounds, and then Cauchy--Schwarz to the two scalar block norms. The graph block attains this maximum.

Now define positive column vectors

    u0=(1,...,1,1,2d)^T,   v0=(1,...,1,1,M+1)^T,
    u=(u0,H)^T,            v=(v0,H)^T,

of lengths s+2 and s+3 respectively. Let A0=C direct-sum 0, and let the actual data and objective threshold be

    X = u v^T + A0,
    T = ||C||_F² - (d-1+J/(s+1))².                             (1)

This data is strictly positive. In the graph block the baseline ones cancel the negative entries of C_g with strict margin 1-gamma=1/(s+1); in the entire off-block region the baseline is positive; and the decoy's only negative input C entry, -M at its (1,2), is canceled by the baseline M+1 leaving one. All other entries of the decoy data and the anchor row/column are positive. Multiplying X by s+1 gives strictly positive integer data, and multiplying T by (s+1)² gives the corresponding threshold. All quantities have polynomial size in s (H is a fixed polynomial). The scalar P satisfies

    ||u0||+||v0||+||C||_F+1 <= P

by the elementary entry and dimension bounds in the displayed construction.

## 2. Hardness gap despite arbitrary two varying factor columns

The yes-case is literal. For a clique of size J let z have value 1/sqrt(J) on its vertices, zero elsewhere, padded with zeros in the two decoy and anchor coordinates. Then z is nonnegative, unit, and z^T A0 z=d-1+J/(s+1)=lambda_J. The feasible ordinary NMF

    Y=u v^T + lambda_J z z^T

has two nonnegative rank-one terms and loss exactly T (expand the rank-one residual). No relaxation of the output is used.

For the converse, first give the elementary asymmetric extension of Vandaele's signed rank-one bound. If a matrix C has nonnegative bilinear maximum mu>=0, then for any signed rank-one S=xy^T and any entrywise nonnegative K with S>=-K entrywise,

    ||C-S||_F² >= ||C||_F²-mu²-2<C^-,K>,                        (2)

where C^- is the entrywise negative part. Indeed S^+=x^+(y^+)^T+x^-(y^-)^T, so <C,S^+><=mu(||x^+||||y^+||+||x^-||||y^-||)<=mu||x||||y||. Also 0<=S^-<=K, and -<C,S^-><=<C^-,K>. Expand ||C-S||² and minimize t²-2mu*t over t=||x||||y||>=0. This proof requires only the stated bilinear maximum, no symmetry or positive definiteness of C. In our case mu=mu_g.

Let Y be any literal nonnegative rank-at-most-two product. If its loss exceeds ||C||², it is already worse than T+1. Otherwise write

    Y = [[Y0,p],[q^T,b]].

Its discrepancies in the anchor row and column satisfy

    ||p-Hu0||<=P, ||q-Hv0||<=P, |b-H²|<=P.

In particular b>=H²/2>0. The exact rank-one Schur component K=pq^T/b is nonnegative. Constant Schur elimination of the last row/column shows rank(Y0-K)<=1. Set S=Y0-K and R=u0 v0^T-K; then S>=-K, since Y0 is nonnegative, and the upper block residual is C-S+R. The displayed anchor bounds give directly, with ep=p-Hu0 and eq=q-Hv0,

    b R = (b-H²) u0 v0^T - H u0 eq^T - H ep v0^T - ep eq^T,
    ||R||_F <= [P³+2H P²+P²]/(H²/2) <= 8P³/H
             < 1/(100P).

Since the actual loss <=||C||², ||C-S+R||<=||C||<=P and hence ||C-S||<=P+||R||. Expanding the residual norm, discarding the nonnegative anchor residual and ||R||², gives

    ||X-Y||² >= ||C-S||² - 2||R|| (P+||R||)
              >= ||C-S||² - 1/10.

The negative entries of C live only in its graph block and at the one decoy entry -M. The physical baseline u0 v0^T is exactly one on the graph block and M+1 at the decoy negative position, despite its large decoy (2,1) value. Thus

    <C^-,K> <= <C^-,u0 v0^T> + ||C^-|| ||R||
             <= s² + M(M+1)+1/100.

Applying (2) to this literal Schur correction yields

    ||X-Y||² >= ||C||²-mu_g²-2s²-2M(M+1)-1
              >= ||C||²-mu_g²-200(s+1)².                     (3)

This is the key decoupling: the much larger positive baseline used to mask one negative singular-product entry does not incur a large negative-part debit, because the corresponding **input signed residual** is zero there.

If omega(G)<=J-1, the consecutive squared comparison has gap

    lambda_J²-lambda_(J-1)²
      >= 2(d-1)/(s+1) > 200(s+1)²+1.

Using (3) gives loss strictly >T+1 for every actual feasible product. The reduction hence has an absolute unscaled objective gap, preserves strict positivity and polynomial height, and is a polynomial many-one reduction after the integer scaling in Section 1.

## 3. Promise on the *actual* unique global best rank-two approximation

It remains to show that the promised sign pattern is really that of the unique unconstrained truncated SVD of X, not merely that of a projected subproblem. All estimates here are exact mathematical inequalities.

A basic perturbation observation will be used twice. If a real matrix N has a simple positive singular value sigma_i whose corresponding positive eigenvalue in the symmetric dilation [[0,N],[N^T,0]] is separated from all other eigenvalues by g>0, and ||M-N||_op<=eta<=g/4, the corresponding singular value of M is positive and simple, differs by at most eta, and its actual rank-one singular component differs in Frobenius norm by at most

    eta + 8 sigma_i eta/g.                                     (4)

For completeness, Weyl's eigenvalue bound in the dilation isolates the corresponding positive eigenvalue. Let w=(l,r)/sqrt(2) be the unit dilation eigenvector for N, and w' the one for M with matching overall sign. In the orthogonal complement of w, the spectral residual (H(N)-sigma_i' I)w' has norm <=eta, while every complementary denominator has magnitude >=g-eta. Hence sin(angle(w,w'))<=eta/(g-eta)<=2eta/g, and ||w-w'||<=4eta/g after sign alignment. The two singular-vector difference norms have sum <=2||w-w'||, by Cauchy--Schwarz on the two blocks. Their unit outer product difference is therefore <=8eta/g in Frobenius norm. Splitting the singular-value change from the outer-product change proves (4). This also covers rectangular matrices, though we need square only.

Write l=u/||u||, r=v/||v|| and define the literal orthogonal residual and comparison matrix

    Cperp=(I-l l^T) A0 (I-r r^T),
    Xhat=u v^T+Cperp.

Because A0 is supported away from the last row and column,

    ||X-Xhat||_F = ||A0-Cperp||_F
         <= ||l^T A0|| + ||A0 r||
         <= 2P²/H = eta.

In particular Cperp is also within eta of A0. The singular structure of Xhat is now exact: u v^T lies on one left/right line pair, with singular value rho=||u||||v||>=H². The residual is orthogonal on both sides. By Weyl and the decoy gap in Section 1, the residual's top singular value is simple, lies within eta of sigma, so is <=2P, and is separated from all others in its dilation by at least one. Its top component differs from the top component of A0 (literal D_1 padded with zeros) by <=(1+8P)eta by (4). The largest singular value of Xhat is rho, with gap at least rho/2 in its dilation, and the second is the top residual value with gap at least one. Applying (4) to these two components between Xhat and X shows that X has strict first and second singular gaps, and that its actual unique best rank-two matrix X_2 obeys

    || X_2 - (u v^T + D_1 padded by zeros) ||_F
       <= 17 eta + (1+16P)eta + (1+8P)eta
        < 50P eta < 1/4.                                   (5)

The rank-two reference matrix in (5) has a simple exact sign pattern. Every entry outside the decoy block is positive with magnitude at least one. The decoy diagonal entries are positive and >=1. At the decoy (2,1) position its value is >=2d-sigma> d-M>1. At the decoy (1,2) position its value is <=M+1-a/2<-1, by Section 1. All inequalities are strict with the displayed parameters. The Frobenius guard (5) bounds every individual entry error by <1/4. Thus X_2 has exactly one negative entry, at the decoy (1,2) position, and all other entries strictly positive. The gap/sign margins persist and increase under the common positive integer scaling of Section 1. This completes the promised hardness reduction.

This result does not approximate the SVD using a rounded implementation; no computational model assumption is hidden in the proof of membership in the promise class. The exact optimizer for rank one and the zero-negative-entry rank-two case remain as in the direct prior.

## Reproduction

The exact fixtures verify literal clique witnesses and gap cells; asymmetric signed rank-one comparison and actual nonnegative physical Schur products; exact algebraic decoy singular data including its two asymmetric masked signs; rational projector/anchor residual identities and exact norm/perturbation guard inequalities. The symbolic proof, not sampling, gives the global unique truncated-SVD sign promise and hardness. Independent hostile proof reviews and exact coefficient replay passed (1,111 exact controls, byte-identical). Run `bash replay.sh`.
