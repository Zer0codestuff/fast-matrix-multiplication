# Complete original-column relative Schatten approximation for p>2

December 26, 2026. For a real matrix A with n original columns, target rank 1<=r<=n, fixed finite p>2, put z=p/2>1 and let 0<=epsilon<=1/4. The best rank-r tail is denoted by A-A_r. Two distinct original-column reconstruction models have the following sharp universal sample counts (constants depend on p only):
    
    projection: Theta_p(min{ n^(1-1/z)(r/epsilon)^(1/z),
                              n^(z/(z+1)) r^(1/(z+1)) }),
    rank-constrained: Theta_p(min{ n,
                                    n^(1-1/z)(r/epsilon)^(1/z) }).

The first permits orthogonal projection P_C A of rank up to the number of selected columns, the second requires an actual matrix X of rank at most r with range in their span C. Interpret an epsilon denominator at zero as infinity. Both count actual unweighted original columns (weightings used only in computation). The lower is for every choice of original columns and, in the second model, every output in the span with the rank bound. These formulas complete the high-p half of the relative Schatten column problem, complementary to the [fractional projection result](../../fractional-schatten-column-and-inverse-selection-frontiers/column-projection/README.md) and [rank-constrained result](../fixed-low-p-rank-constrained/README.md). See the [uniform growing-p proof](../uniform-high-p/README.md) for absolute constants independent of p. At p=2 the formulas reduce to the known-order Frobenius laws; we make no new claim there. For p=infinity the universal count is Theta(n) even for a fixed sufficiently small positive epsilon, as in the classical rank-one spectral example. Here p is fixed: constants need not be uniform in p.

The construction is deterministic polynomial time in ordinary matrix arithmetic and, for fixed rational p>2 and ordinary rational input, actual polynomial bit complexity. The real-valued rank-constrained exact-target case epsilon=0 is existence only (optimal eigenspaces need not be rational). No arbitrary compact-exponent, exact determinant-complexity, or hardware claim.

## 1. Spectral-cap selection with the tail trace and no log factor

Write K=A*A (n by n) and let T=sum_{i>r} lambda_i(K). If rank(A)<=r, choose a rational column basis. Otherwise for any integer 4r<=b<n there are b actual columns with
     
    ||(I-P_C)A||_2^2 <= t := 16 T/b.                    (1)

Here and below rank-deficient selected sets are permitted; they can be increased to the requested column count without harm. We include a short derivation from classical interlacing/minimum-root barrier tools because the particular tail-trace form is useful. If a positive rational t is used, choose it with 16T/b<=t<=32T/b instead. Choose sigma>0 so n sigma<=T (constant-factor estimates suffice). Let K_+=K+sigma I, F=K_+^{-1}, and f(x)=det(xI-F). The lower barrier Phi_f(x)=sum_i(1/lambda_i(K_+)−x)^(-1), for x below the least root, obeys

    Phi_f(-1/t) = sum_i t lambda_i(K_+)/(t+lambda_i(K_+))
                <= rt+2T <= 3bt/8.

For a real-rooted f, write a-min(f)=smallest root of f+a f', equivalently where Phi_f=1/a below the least root. Use a=2/(bt). The strict barrier bound puts a-min(f)>-1/t. By Marcus-Spielman-Srivastava, Interlacing Families III, arXiv:1712.07766v1, Lemma 5.6 (also derivative barrier in their earlier work), a-min(f')>=a-min(f)+a as long as derivative degree is positive. Consequently the smallest root of f^(b) exceeds -1/t+ba=1/t.

For any Hermitian matrix, characteristic polynomials of all one-index principal deletions have common interlacing; their sum is the derivative of the parent characteristic polynomial. Arbitrary nonnegative mixtures are real-rooted. Differentiating a fixed number of further times retains real-rootedness of all mixtures, so the normalized average descendant polynomial is an interlacing-family parent. There is a child whose least root is at least the parent's least root. Applying this successively chooses a complementary index set J of size n-b with lambda_min(F_JJ)>1/t; let I be its complement (the selected columns).

The inverse of F_JJ is the regularized Schur complement of K_+ on J. Even if K_II is singular, for any y on J, the original Schur quadratic form is min_x (x,y)*K(x,y), with the minimum attained; this is exactly y*A_J*(I-P_C)A_J y. It is at most the corresponding minimum for K_+. Hence the entire nonzero spectrum of the residual Gram is <=t, proving (1). This derivation is a tail-trace consequence of standard derivative-root and interlacing ideas, not a new real-rootedness principle or a new spectral CSSP primitive. The determinant polynomials are ordinary rational characteristic polynomials, not compact-exponent exact evaluation.

The same conclusion holds when a real K is known only through a rational spectral-norm approximation with additive error <=sigma/4: add sigma I to that approximation, making it positive definite and dominating K, and bound its tail sum by T+2n sigma<=2T after choosing sigma smaller. Then the identical proof works. In a rational implementation, the strict least-root threshold can be tested without floating decisions: at each child take the characteristic polynomial of the literal principal matrix, differentiate as needed, and transform x -> 1/t - x with leading sign adjusted. All coefficients are strictly positive exactly when all its real roots are negative (all original roots >1/t). The child exists by interlacing. Coefficients and inverses recomputed from original rational entries have polynomial height; no iterated rational-denominator growth is required.

## 2. Unrestricted projection: spectral cap followed by power removal

Let S=sum_{i>r}lambda_i(K)^z>0. Choose b=floor(m/2)>=4r, m<=n, and get (1). The left residual covariance R=(I-P_C)AA*(I-P_C) has maximum eigenvalue <=t and each of its eigenvalues bounded by the matching original eigenvalue (compression/minmax). Thus the first r residual eigenvalues contribute at most r t^z, and all later ones at most S. Holder bounds T^z<=n^(z-1) S, so

    tr R^z <= S [1+C_z r n^(z-1)/m^z].                  (2)

This gives the first term of the projection count. For the zero-error threshold and all small epsilon, use the additional m-b column slots to remove power rather than merely bounding the top residual. At any partial selection, write R=sum_i c_i c_i* with c_i the residual columns, and select u_i=c_i/||c_i|| when c_i !=0. The left compression on adding this column satisfies, for z>=1,

    tr[(I-u_i u_i*) R (I-u_i u_i*)]^z
        <= tr R^z - u_i*R^z u_i.                      (3)

Indeed, take an orthonormal eigenbasis of the compression on u_i^perp and apply scalar Jensen to each vector's spectral distribution under R. Weight candidate i by ||c_i||^2/tr R. The weighted mean of u_i*R^z u_i is tr R^(z+1)/tr R >= tr R^z / rank R >= tr R^z/n, by co-monotonicity of the positive eigenvalues and their z-powers. Therefore a single greedy actual column can remove at least 1/n of the power. If the residual is zero, stop. In an approximate polynomial-bit implementation choose a candidate removing at least 1/(2n) (strict slack). After m-b>=m/2 such steps the surviving factor is <=1-c m/n for an absolute c>0. Combining with (2),

    ||A-P_C A||_(S_p)^p/S
       <= (1-c m/n) [1+C_z r n^(z-1)/m^z].             (4)

Increasing the absolute p-dependent sample constant, use the first term in the theorem if it is smaller, or m=C_z r^(1/(z+1)) n^(z/(z+1)) for a strict ratio below one. If the proposed m exceeds n, take all columns. If m<8r then the displayed asymptotic count is already Omega(n) or constant-factor adjust m>=8r. Formula (4) proves the stated upper with epsilon in norm or in fixed p-power by changing constants. No reliance on a convex trace power applied to an expected matrix.

## 3. Rank-r output: weighted exact-top interpolation and a higher-power trace estimate

A spectral-cap bound alone is insufficient here: directly applying Schatten triangle to D+G below would lose the epsilon exponent. The following weighted construction retains the full exponent for every fixed z>1, including z>2.

Use the actual SVD coordinates of A of rank s>r (zero singular coordinates omitted). Write A=U [Sigma_r V_r*; D^(1/2) V_t*], with D=diag(lambda_{r+1},...,lambda_s), S=tr D^z>0, L=(S/n)^(1/z) and

    W=D^(z-1)+L^(z-1) I,      tr(WD)<=2S.               (5)

The last bound is Holder on tr D. All D eigenvalues are positive; W is coercive even if zero labels are included. For t_*=32 tr(WD)/m (within harmless constant factors of S/m), set M^2>=16 t_* and form the transformed real column bank

    B=[M V_r*; W^(1/2) D^(1/2) V_t*].

Choose M additionally large enough that these first r singular labels are >= all tail labels, e.g. M^2>=16(t_*+||WD||). Its tail trace is exactly tr(WD). Apply Section 1 with b=m>=4r, using a spectral cap <=t_*. Let P be the orthogonal projector onto the chosen columns of B; E=[I_r;0]. Since B V_r=M E,

    ||(I-P)E|| <= sqrt(t_*)/M,
    E*P E >= (1-t_*/M^2)I.
    
The selected span contains Y'=P E(E*P E)^(-1), whose top r rows equal I_r. Its bottom block has norm <=(sqrt(t_*)/M)/(1-t_*/M^2). Transform it back to physical coordinates and multiply by M: Y=diag(Sigma_r/M,W^(-1/2)) M Y'. Then X=U Y V_r* has rank <=r, and lies in the span of the SAME selected original columns of A. Its top coordinates match A_r exactly; the bottom block of Y is H_0=W^(-1/2)M Y'_tail. Since V_r* and V_t* have orthogonal row spaces, the actual residual left covariance has only one active tail block,

    D+G,   G=H_0 H_0*=W^(-1/2) H W^(-1/2), 
    0<=H<=alpha I, rank H<=r, alpha=2t_*.             (6)

Here we used exact physical interpolation, not a weighted projection error called an unweighted error.

We prove the needed dimension-free higher-power estimate, without assuming that matrix powers of exponent >1 preserve Loewner order. Set s0=(z-1)/2, beta=alpha L^(-(z-1)). With the above constants and m<=n, beta>=L. Let M0=D+beta I and for 0<=u<=1 let B0=M0+uG. For all 0<=j<=s0,

    ||M0^j W^(-1/2)|| <= 2^j beta^j L^(-s0),
    ||W^(-1/2)M0^(-j-1)|| <= beta^(-j-1)L^(-s0).

For the first inequality split scalar d<=beta and d>=beta and use W's d^(2s0) and L^(2s0) terms respectively. Thus

    ||M0^j G M0^(-j-1)|| <= 2^j alpha/(beta L^(2s0)) = 2^j. (7)

For integer h=ceil(s0), the exact ordered product
     
    B0^h M0^(-h)= product_{j=0}^{h-1} [ M0^j B0 M0^(-j-1) ]

is telescoping when factors are ordered by increasing j. Each factor is I+u M0^j G M0^(-j-1), so its norm is bounded by 1+2^j, independently of dimension and spectrum. For nonintegral s0 the same estimate up to the constant product follows by Hadamard three-lines on the analytic operator function B0^(h w) M0^(-h w), 0<=Re w<=1: on the first vertical line the factors are unitary, on the second use the same integer operator between unitary imaginary powers. Thus uniformly in u,

    ||B0^s0 M0^(-s0)|| <= C_z,
    ||B0^s0 W^(-1/2)|| <= C_z (beta/L)^s0.              (8)

Because B0 differs from D+uG by scalar beta I, these two matrices commute, and B0^(z-1)>=(D+uG)^(z-1) by scalar spectral calculus, with no noncommuting-power monotonicity needed. The derivative of the trace power along the positive path D+uG equals z tr[(D+uG)^(z-1)G]. From (6)-(8),

    tr[(D+uG)^(z-1) G] <= ||B0^s0 W^(-1/2) H^(1/2)||_F^2
                         <= C_z r alpha (beta/L)^(z-1)
                         = C_z r beta^z.

Integration gives

    tr(D+G)^z <= S+C_z r beta^z 
               <= S[1+C'_z r n^(z-1)/m^z].            (9)

Indeed alpha=O(S/m), beta=O(S^(1/z)n^(1-1/z)/m). Thus m=C_p n^(1-1/z)(r/epsilon)^(1/z), or all n columns, suffices, without log factors or a linear-in-1/epsilon loss. At epsilon=0 all columns suffice. This is a genuine rank-r-in-original-span guarantee, not an unrestricted projection estimate. The higher-power graph-norm argument is important for arbitrary large p, where simply using operator monotonicity for z-1 would be invalid.

## 4. Lower bounds, including the finite exact-target projection law

The classical equal-spectrum rank-one block A_N=w w*+tau(I-w w*), w=ones/sqrt N and tau>0 tending to zero, has one singular value 1 and N-1 equal singular values tau. Use r disjoint such blocks with N=floor(n/r), zero padding if necessary. With target r, S=r(N-1)tau^(2z). For n comparable to r the rank-r exact-tail-zero example already requires r=Omega(n) columns and suffices. So take N>=4. When m<r the rank-r example also suffices.

If any block receives zero selected columns, the residual contains a unit leading singular value and relative error diverges as tau->0. Otherwise write q_j>=1 for the selected count in block j, sum q_j<=m. Its selected top cosine squared is q_j/[q_j+tau^2(N-q_j)], by actual principal Gram inversion. On the active residual subspace of that block the unrestricted projection covariance has N-q_j-1 baseline tau^2 eigenvalues, and one exceptional tau^2 N/[q_j+tau^2(N-q_j)] (if q_j=N there is no residual, so the combined expression below extends exactly with a formally added N/q_j=1 and baseline -1). Consequently the limiting p-power ratio for unrestricted projection is at least

    [r(N-1) - m + sum_j (N/q_j)^z]/[r(N-1)]
       >= 1 + [(N/(m/r))^z-m/r]/(N-1).                 (10)

Here the first bracket should be understood as the count r(N-1)-m plus the exceptional powers: exactly rN-sum q_j-r+sum(N/q_j)^z before relaxing sum q_j<=m. Convex decrease of q^-z gives the bound.

For the constrained model, any output's column space W_s subset C can be extended (when needed) to an r-dimensional subspace of C. Orthogonal projection onto W_s minimizes every unitarily invariant residual norm among outputs in that span. On the r-dimensional top bank, P_{W_s}<=P_C. Thus its ordered squared sines to the original top bank are at least the ordered selected-span squared sines tau^2(N-q_j)/[q_j+tau^2(N-q_j)]. Compressing tau^2 I+(1-tau^2)P_top onto the orthogonal complement of W_s gives precisely r(N-2) baseline tau^2 labels plus r exceptional tau^2+(1-tau^2)sin^2(theta_j) (zeros of the sines are included as baseline exceptional labels). There is no negative m term because only r output directions are permitted to be removed. Therefore the liminf ratio is at least

    1+ [sum_j ((N/q_j)^z-1)]/[r(N-1)]
       >= 1 + [(N/(m/r))^z-1]/(N-1).                 (11)

This includes tau-dependent W_s; no restriction to a particular estimator or blockwise output. The q_j inequalities are valid for finite tau, and the finite possible q-vector choices give a uniform strict lower for sufficiently small rational tau whenever the displayed limiting bound is strictly above the required ratio.

Take m<=c_p min{n^(1-1/z)(r/epsilon)^(1/z), n^(z/(z+1))r^(1/(z+1))} in (10), with the usual zero convention. Since n/r and N are comparable, the gain term is at least c r n^(z-1)/m^z and dominates both epsilon and the negative m/n term by large constants. At epsilon=0 only the latter domination is needed. This proves matching order. In (11), when m<=c n the increment is at least c r n^(z-1)/m^z; take m<=c_p min{n,n^(1-1/z)(r/epsilon)^(1/z)}. This proves the matching rank-constrained lower, also order n at zero error. All constants may depend on fixed z. The examples are real rational matrices since w w* has rational entries; no limiting singular matrix itself is used as the adversarial input. At the spectral endpoint the same single rank-one block (plus r-1 independent unit labels) requires Omega(n) for fixed small epsilon if r<=n/2; otherwise rank alone suffices.

## 5. Actual ordinary rational algorithm and prior boundary

For fixed rational p, the needed relative scalar precision and small positive tail guards on an ordinary rational A have polynomial bit size: any nonzero singular value and any positive gap between distinct eigenvalues of A*A is at least 2^(-poly(input height, dimensions)), by rational minor/determinant bounds and algebraic root separation. Exact rank via rationals, rational characteristic polynomials and isolation of distinct roots permit each tied eigenspace to be treated as a whole; algebraic nullspace bases over the isolated eigenvalue and polynomial-precision orthonormalization obtain one top/tail SVD bank, with an arbitrary consistent orthonormal split inside ties. This is not a logarithmic-word or gap-independent precision assertion.

Spectral-cap selection in Section 1 need only a rational majorant of the ideal Gram within small absolute sigma I. In Section 3, approximate the transformed B*B to this tolerance by polynomial-bit approximations of the exact bank; sigma can be chosen as a small rational multiple of tr(WD)/n, using a constant-factor enclosure, and t_* with fixed slack. This majorant preserves the literal selected column indices and the analytic bound for the ideal B. Exact rational independent columns of A among those indices can be extracted, and have a lower nonzero singular-value bound from their minors. Their ideal images under the invertible diagonal change of basis used in Section 3 also have a polynomial-bit positive singular-value lower bound, because the scale factors and reciprocals have polynomial height. Thus the ideal projection P, its top inverse E*PE (uniformly separated from zero), and the actual interpolation factors can all be approximated with polynomial bits by solving only over a known full-rank column basis. More explicitly, form coefficients of the ideal Y in the original rational column basis A_I, and approximate those and V_r* by rational matrices; return their literal product with A_I. It has exact rank<=r and exact membership in the original span. No irrational basis needs to be returned. For epsilon>0 take the column budget with slack so (9) is below (1+epsilon/2)^p S, reserve a polynomial-bit additive tolerance; Weyl and continuity of fixed scalar powers control the final norm. When all columns are taken, use ordinary rational approximations to the SVD factors of A_r instead. If rank<=r, the original exact rational matrix suffices.

For projection output the chosen span/projector is computed exactly from independent rational columns. At each power-removal stage in Section 2 all nonzero residual covariance matrices and positive tr R^z have polynomial-bit height/lower bounds: they come from the original A and rational inverse of an actual independent column Gram, not a recursively rounded matrix. Evaluate candidate decreases with sufficiently small additive error to obtain at least tr R^z/(2n), compare with zero using exact rank. The strict reserved margin at the finite epsilon=0 projection threshold gives polynomial-bit implementation even at that target. An oversized sample selects all columns. Thus the proof gives actual polynomial-bit algorithms in the stated cases. There is no near-matrix-multiplication-time claim for the polynomial search.

Primary comparison checked directly through December 26, 2026: Cai-Xu-Xu, Interlacing Polynomial Method for the Column Subset Selection Problem, arXiv:2303.07984v2 (Theorems 1.1/1.2, Section 1.3.1 explicitly separates relative-error sample-count goals from its fixed-size spectral result); Marcus-Spielman-Srivastava, arXiv:1712.07766v1, Lemma 5.6 for the classical derivative-root primitive; Cohen-Nelson-Woodruff, Optimal Approximate Matrix Product in Terms of Stable Rank, arXiv:1507.02268v3 Theorem 5 has an alternate classical constant-accuracy weighted spectral sparsification route to (1). The Frobenius constrained and unrestricted column counts and block lower examples are classical (Guruswami-Sinop arXiv:1104.1732v4 and Boutsidis–Drineas–Magdon-Ismail FOCS2011); rank-one spectral lower is classical. Recent Ipsen-Saibaba arXiv:2511.02740v2 (LAA 2027 issue) concerns norms/conditioning of the selected matrix and its inverse, not this bicriteria residual; 2607.13823v2 studies volume submodularity; Zhang et al., Matrix-Vector Complexity of Low-Rank Approximation, arXiv:2609.35840v2, and other freely oriented low-rank query algorithms do not restrict to original column span; entrywise L_p CSSP arXiv:1910.13618v1 is a different loss. Current arXiv/GitHub/2025–26 searches did not locate the full equal-scope relative high-p counts with finite epsilon=0 threshold, plus rank-constrained weighted reconstruction. The new claims are the matching p>2 frontiers and the weighted higher-power lifting, not the interlacing, Frobenius or rank-one primitives.

The exact fixture independently exercises rational principal deletion thresholds and literal Schur residuals, power-removal transitions, weighted top interpolation and positive covariance, high-power weighted similarity identities and finite block spectra. These algebraic controls do not replace the analytic proof or infer asymptotic complexity from finite tests.
