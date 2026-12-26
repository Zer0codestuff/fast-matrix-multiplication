# Sharp simultaneous rank-constrained CUR and PSD Nyström Schatten sample frontiers

December 26, 2026. For an arbitrary real/complex rectangular A (d rows, n columns), let N=min(d,n), target 1<=r<=N and 0<=epsilon<=1/4. The minimum universal count of ACTUAL columns AND rows, each, to produce a rank-at-most-r CUR approximation with relative Schatten-p error 1+epsilon has the following sharp order with ABSOLUTE constants, for ANY real 0<p<=infinity:
    
    0<p<=2:       Theta(min(N,r/epsilon)),
    2<=p<infty:   Theta(min(N,N^(1-2/p) (r/Delta)^(2/p))),
                  Delta=(1+epsilon)^p−1,
    p=infty:      Theta(N).

Take infinity for division by zero. The two budgets can be attained SIMULTANEOUSLY, and in the lower bound each budget by itself is necessary, even granting ALL the other axis. The result holds with arbitrary growing or vanishing p; it is not just fixed-p asymptotic notation. The output is actual C M R, rank<=r, not merely two independent single-sided approximants and not a core chosen by blindly truncating the intersection. For rank(A)>r, we can additionally impose the exact residual rank rank(A)−r, avoiding spurious residual singular values in the p→0 regime.

A second complete frontier concerns positive semidefinite K of size N. For an ordinary full Nyström approximation K[:,I] K[I,I]^dagger K[I,:], the sharp universal number of selected indices for relative Schatten-p accuracy is
    
    0<p<=1:       Theta(min{r epsilon^(-p), r^(1/(1+p)) N^(p/(1+p))}),
    1<=p<infty:   Theta(min{N^(1-1/p)(r/Delta)^(1/p),
                           N^(p/(p+1)) r^(1/(p+1))}),
                  Delta=(1+epsilon)^p−1,
    p=infty:      Theta(N).

At epsilon=0 use the finite exact-target term. If instead demand a PSD output X in the selected original column span, 0<=X<=K and rank<=r, the exact orders are

    0<p<=1:       Theta(min(N,r/epsilon)),
    1<=p<infty:   Theta(min(N,N^(1-1/p)(r/Delta)^(1/p))),
    p=infty:      Theta(N).

This rank-constrained upper makes no claim that truncating the standard Nyström approximation by its leading r ordinary eigenvalues is optimal for every p; the core is chosen by a weighted projection. Its lower holds for EVERY PSD dominated output of the stipulated rank and selected span, even not of the form of a conventional Nyström algorithm.

The results are deterministic polynomial-time exact-arithmetic existence/selection using the independently verified spectral-cap and conditional polynomial algorithms below, and ordinary polynomial-bit computation for fixed rational p>0, positive rational epsilon, with exact span/rank and PSD constraints through rational representations (also zero-target full Nyström). No bit bound uniform in encoded varying p, no sublinear-entry-access or numerical-stability/runtime claim, no ordinary multiplication exponent or hardware claim.

## 1. Exact one-sided input and rank-aware rectangular cap

Use the independently reviewed uniform column-selection results: [high p proof](../fixed-high-p/README.md), [uniform extension](../uniform-high-p/README.md), [small-p rank-constrained](../uniform-low-p-rank-constrained/README.md), [small-p projection](../uniform-low-p-projection/README.md). These provide matching counts of actual columns for unrestricted projection and rank-r reconstruction in selected span, and in the weighted interpolation proof the following primitive.

For a bank with top M E (E E*=I_r) and bottom T with T E*=0, choose top scale M larger than every bottom singular value. A deterministic spectral-cap selection of m>=4r actual columns permits a coefficient matrix J with E[:,I] J=I_r and

    (T[:,I] J)(T[:,I] J)* <= C tr(T T*)/m I.

The product's rank is at most r. This is the exact top-interpolating bank from the high-p proof §§1/3, using the derivative-root spectral-cap column selection and actual top interpolation. To briefly recall: if P projects onto range of selected bank with ||(I−P)B||²<=t, then ||(I−P) E_top||<=sqrt(t)/M. Reconstruct the r top coordinate directions by projecting them into the selected span and normalizing their invertible top block. For M sufficiently larger than sqrt(t), the bottom matrix norm is <=C sqrt(t). This is in the SAME selected span. The all-rank case uses a column basis and exact interpolation instead. The referenced cap t<=C tr(TT*)/m depends on number of selected columns, not ambient width except that enough distinct columns exist.

The rank-constrained one-sided upper for rectangular A can use N=min(d,n), rather than the number of columns n: (i) choose at most rank A<=N columns spanning the entire range if a bound reaches rank; (ii) in the weighted proof only the active tail dimension enters, with D positive on that space, tr D^z=S, z=p/2, L=(S/N)^(1/z), W=D^(z−1) for z<=1 or W=D^(z−1)+L^(z−1)I for z>=1. All inequalities hold because active dimension<=N and the chosen column count<=N. For z<=1 the reconstruction error power is at most S(1+C z r/m); for z>=1 it is at most S[1+(r/N)(C N/m)^z] using the uniform noncommuting word proof there. If rank<=r choose actual rank basis. This primitive and its exact selection certificate are one-sided previous results, not claimed new here.

## 2. Two-sided lift: preserve rank and avoid a second copy of the tail

First choose a rank-r matrix in actual selected column span with relative tolerance epsilon'=sqrt(1+epsilon)−1. For simplicity use strict slack by replacing epsilon' by epsilon'/2 or use larger absolute oversampling constants. If rank A=s>r, the top-interpolation construction has rank exactly r. Orthonormalize its column space to U, d-by-r. Then ||(I−UU*)A||_p is no greater than the first reconstruction error because left orthogonal projection is contractive in EVERY Schatten quasi-norm (individual singular values contract). Also U lies in range A.

Choose U_perp an orthonormal complement WITHIN range A, dimension s−r, set

    B0=U_perp* A,       D=B0 B0*>0,        S=tr D^z,       z=p/2.

D is positive definite even if A is singular, since A spans the active column space. Its minimum positive eigenvalue is at least the minimum positive squared singular value of A. Define the following artificial bank, whose columns index the ORIGINAL ROWS of A:
    
    B = [ M U* ; W^(1/2) D^(1/2) U_perp* ],
    W = D^(z−1)                   for 0<z<=1,
    W = D^(z−1)+L^(z−1) I          for z>=1, L=(S/N)^(1/z).

The top r rows before scaling are orthonormal; top and tail row banks are orthogonal, all tail has rank s−r and trace <=2S (exact S for low p and <=2S for high p by Holder). Choose M sufficiently large as in §1. Apply the SAME spectral-cap and interpolation primitive to B. It yields an actual row index set I, and coefficient matrix J supported on those original row indices when lifted as Y=E_I J, with
    
    Y* U=I_r,
    G=D^(1/2) U_perp* Y Y* U_perp D^(1/2),
    W^(1/2) G W^(1/2) <= alpha I,  alpha=C S/m,
    rank G<=r.

This uses top equality literally, by conjugate transposing U*Y=I. If m reaches rank B, simply choose a rank-basis of s actual rows, solve B Y=[M I_r;0] exactly with supported Y, and G=0. In particular no need to observe all d original rows of a tall matrix.

Set
    
    X = U Y* A.

It is a rank-r actual CUR: write U=C T on the previously selected columns, then X=C T J* A[I,:]. The column/row factors are physical, no rotated inputs counted as original indices. The matrix UY* is idempotent and acts as identity on range U. Therefore rank(A−X)=s−r exactly, since on range A the null space is range U and the oblique projection maps into range A. More quantitatively, express B0=D^(1/2) V* with V*V=I_(s−r). Then
    
    A−X=(U_perp−U Y* U_perp) B0
       =[(U_perp−U Y* U_perp) D^(1/2)] V*.

Because U*, U_perp are orthogonal, the NONZERO squared singular values of this actual final CUR residual are precisely the eigenvalues of
    
    D+G.

This is why the row stage does not pay another copy of the original tail, and why merely adding two separate Schatten errors gives the wrong conclusion as p tends to zero. No independence assumptions between two stages.

For 0<z<=1, trace tangent bound gives
    
    tr(D+G)^z <= tr D^z+z tr(D^(z−1)G) <= S(1+C z r/m).
    
For z>=1 the exact same uniform word estimate from the [uniform high-p proof, §§2–3](../uniform-high-p/README.md) applies, since G positive rank<=r with W^(1/2) G W^(1/2)<=C S/m, active dimension<=N. Thus
    
    tr(D+G)^z <= S[1+(r/N)(C N/m)^z].

These are the actual squared residual powers from the one-sided proof, now applied to original rows in the transformed bank. Choose m with the stated count for tolerance epsilon'. The two relative quasi-norm guarantees multiply, rather than sum, giving 1+epsilon. For growing p replacing epsilon by epsilon' with slack changes the high-p count by at most an ABSOLUTE factor: without slack Delta'=(1+epsilon)^(p/2)−1, Delta/Delta'=(1+epsilon)^(p/2)+1, raised to 2/p gives <=2^(2/p)(1+epsilon)<=2.5. To take extra slack factor 1/2 on epsilon', use 1+epsilon'/2>=sqrt(1+epsilon') by AM–GM; the same calculation with a further square root bounds the ratio by 4^(2/p)(1+epsilon)^(3/2), also absolute. For low p, epsilon' and epsilon comparable. At epsilon=0 or p=infty select actual bases of both axes and represent the best rank-r SVD truncation, or use exact row normalization with G=0 and the chosen top left basis. 

For the converse every CUR with these index budgets is a rank<=r output inside the selected column span, and its adjoint is an output inside the selected row span. Embed the previous square rational positive flat-tail block lower into an N-by-N corner of the rectangular input, padding zeros. A selected zero column/row provides no additional span. The prior uniform one-sided lower for each axis gives exactly the individual lower stated, even with full access to the other axis. This establishes the simultaneous frontier and not simply its upper.

## 3. Exact PSD Nyström equivalence and rank-constrained lift

For a Hermitian PSD K put B=K^(1/2). On chosen indices I let P_I denote orthogonal projection onto range B[:,I]. Standard Gram algebra gives exactly
    
    K[:,I] K[I,I]^dagger K[I,:] = B P_I B,
    K−B P_I B = [(I−P_I)B]*[(I−P_I)B].

For any p>0 the error in Schatten-p is the SQUARE of the error of the corresponding left projection on B in Schatten-(2p); similarly for p=infty. The optimal rank-r error on K is the square of the optimal Schatten-(2p) error on B. Thus the exact full Nyström problem is the unrestricted original-column projection problem on B, with tolerance sqrt(1+epsilon)−1. Applying the full uniform projection results on B proves the upper. Because classical flat-tail blocks B of the lower are themselves rational SPD followed by zero padding, K=B² is rational PSD and the same exact mapping gives every lower, not just for special approximate projections.

For the rank-r variant, use the weighted rank-r one-sided interpolation on B. If U is an orthonormal bank spanning the resulting rank-r approximation (in range B[:,I]), P_U B is no worse, and X=B U U* B has rank<=r, 0<=X<=K and range X in range K[:,I]. If T is any coefficient matrix with U=B[:,I]T, then X=K[:,I] T T* K[I,:]. In fact this is an exact equivalence with the best dominated rank-r architecture: for arbitrary PSD X with 0<=X<=K, rank X<=r, range X⊂range K[:,I], its active square-root inverse congruence P=B^dagger X B^dagger satisfies 0<=P<=I on range B, rank<=r and range P⊂range B[:,I]. Let U span range P. Then P<=P_U, so K−X>=K−B P_U B>=0. Minmax and Schatten powers give no smaller residual error for X than for the associated projection. This also proves the full standard Nyström is extremal among all PSD dominated approximants in that span. All assertions handle singular K by restriction to its active range (there X vanishes on ker K by PSD domination). The rank-r column lower on rational flat-tail B therefore transfers to EVERY admissible X.

Apply the rank-r and unrestricted projection formulae with exponent 2p and tolerance sqrt(1+epsilon)−1. The induced high-p power margin is EXACTLY (1+epsilon)^p−1; low exponent z=p<=1 tolerances differ by an absolute factor only. This yields the listed uniform phase diagrams, including positive errors and exact-target branch.

## 4. Constructive ordinary bit scope and exact constraints

For rational A, fixed rational p>0 and positive ordinary rational epsilon, the previous column spectral cap/weighted interpolation uses polynomial-bit precision (rank/nonzero singular values guarded by ordinary rational characteristic coefficients/minors). Select a well-conditioned literal rational basis U_c=C T_c of an r-dimensional near-ideal selected-column space (round the ideal coefficient matrix, not the physical columns; strict relative-error slack and the positive normalized top rank guard ensure rank and accuracy). Its rank-r orthogonal projector P_U=U_c(U_c*U_c)^(-1)U_c* is rational. Write P_A for the rational orthogonal projector onto range A, and P_V=P_A−P_U. On range P_V, D_phys=P_V A A* P_V is positive definite with all nonzero eigenvalues >=sigma_min^+(A)^2. The physical Gram of the artificial row bank in §2 is exactly
    
    K_B = M² P_U + D_phys^z                       (0<z<=1),
    K_B = M² P_U + D_phys^z + L^(z−1) D_phys       (z>=1),

where all positive powers are zero on the kernel. Its support is range A, with polynomial log dynamic range for fixed rational p; M can be dyadic with polynomial width. Compute a rational normalized approximation to this physical Gram in the ORIGINAL d row coordinates. More explicitly approximate it in operator norm to a sufficiently small fixed relative fraction of its positive minimum eigenvalue and compress by the EXACT rational P_A on both sides. The rational surrogate K_hat is positive on the same support, zero elsewhere, with
    
    (1−eta) K_B <= K_hat <= (1+eta) K_B

for an absolute small eta. There is NO need to transfer projectors of ill-conditioned selected subbanks under an additive perturbation: for every index set I, the actual Schur residual quadratic form is exactly the minimum of (x−E_I v)* K_B (x−E_I v) over v. The displayed sandwich therefore transfers BOTH Schur residuals by these same multiplicative factors, for every I at once, including singular I, and with no rank instability. Apply the rational Gram spectral-cap selection to K_hat with constant slack and trace scale (or choose an exact positive rank basis). The exact row-bank cap t remains O(S/m). The square root of the rational surrogate need never be formed.

Compute actual rational supported Y0 approximating U_c by the K_hat-weighted projection, i.e. solve K_hat[I,I] J=K_hat[I,:] U_c using its rational generalized inverse and Y0=E_I J. Since a true K_B minimizing projection has cap t and the surrogate minimizer differs by at most the constant sandwich factor, ||B(U_c−Y0)||<=C sqrt(t)||U_c||. The top block of Y0 therefore differs from that of U_c by O(sqrt(t)/M) and weighted bottom has norm O(sqrt(t)). Choose M sufficiently large that U_c*Y0 is invertible. Define the LITERAL rational final output
    
    X=U_c (Y0* U_c)^(-1) Y0* A.

With U=U_c(U_c*U_c)^(-1/2), the corresponding supported test Z=Y0 (U_c*Y0)^(-1)(U_c*U_c)^(1/2) has U*Z=I and weighted bottom norm <=C sqrt(t), exactly the §2 guard. The rational normalization ensures exact rank and residual rank independent of rounding. Slack in relative accuracy covers the first-stage approximation. All rational inverses are of polynomial height by ordinary determinants, or use independent columns to resolve exact singularities. For epsilon=0 select both actual rank bases; the ideal-real best rank-r result can require algebraic (not rational) output. We do not assert exact rational rank-r optimum at epsilon=0.

For PSD K ordinary rational the full Nyström column selection on B=K^(1/2) uses its exact original Gram K, not an approximate square root. Evaluate the literal rational Schur complement once I chosen, so exact PSD/order and zero-target strict margin are preserved. For rank-r variant the weighted column proof uses B's active powers computed to polynomial-bit guarded precision. The actual ideal supported coefficient matrix J can be approximated rationally with rank robust: the positive singular values of B[:,I] are square roots of positive eigenvalues of the rational principal K[I,I], an ordinary polynomial log-height bound independent of the approximation precision. Use exact rational Gram normalization of the rounded supported coefficients. The resulting formula
    
    X=K[:,I] J (J* K[I,I] J)^(-1) J* K[I,:]

has all constraints exactly, no downward rescaling or near-PSD witness needed. It has residual rank rank(K)−r when rank K>r and J has rank r on the active range. Analytic continuity with the fixed tolerance slack ensures relative accuracy with ordinary polynomial width. The trace/quasi-norm tolerance strictly larger than optimum means there is no need to compare radical equality at a boundary. This is polynomial bit complexity for fixed rational p, not uniform over encoded p or fast selected-index recovery. 

## 5. Prior and boundary

Classical relative-error Frobenius CUR including rank-constrained optimal sample counts is established literature (Drineas–Mahoney–Muthukrishnan [0708.3696](https://arxiv.org/abs/0708.3696), [Boutsidis–Woodruff, Optimal CUR Matrix Decompositions, 1405.7910](https://arxiv.org/abs/1405.7910), simultaneous optimal counts and faster algorithms). The PSD square-root projection identity and the trace-norm Nyström lower/upper are also classical ([Gittens–Mahoney 2013](https://proceedings.mlr.press/v28/gittens13.html), [Chen–Epperly–Tropp–Webber CPAM 2025](https://onlinelibrary.wiley.com/doi/full/10.1002/cpa.22234), [Cortinovis–Kressner 2026](https://epubs.siam.org/doi/10.1137/24M1719189)). Credit these identities, rank-r PSD sketching ([1706.05736](https://arxiv.org/abs/1706.05736)) and [Wang–Gittens–Mahoney 1706.02803](https://arxiv.org/abs/1706.02803) rank-restricted trace-norm Nyström, and conventional adaptive CUR. New are the sharp uniform all-p simultaneous rank-constrained CUR counts, actual residual rank preservation with transformed-row second-stage weighted cap, and the complete Nyström phase diagram obtained from the uniform original-column projection and rank-constrained results above. Direct December 26 2026 arXiv/GitHub/2025–26 gates found Huang [2605.13437v2](https://arxiv.org/abs/2605.13437v2) (Dec2 local fixed-index tangent expansion, not global worst-case counts), [Park–Nakatsukasa 24M1660346](https://epubs.siam.org/doi/10.1137/24M1660346) stable CUR with oversampling, [Palitta–Portaro 2026](https://onlinelibrary.wiley.com/doi/full/10.1002/nla.70088) row-aware randomized SVD, [2607.19282](https://arxiv.org/abs/2607.19282) specific Nyström diminishing-returns obstruction, and [2511.02740](https://arxiv.org/abs/2511.02740) hard exact subset optimizing criteria. None supplies the stated sharp all-p uniform sample counts. The present algorithms need not access only entries of the selected rows and columns; the result concerns selected representations and actual rank/PSD constraints, not kernel-query complexity, core stability, or a new arithmetic exponent.

Exact checkers exercise the physical oblique factorization, exact residual rank and active covariance, rational Gram normalization and PSD dominated Schur identity. The proof of the count is analytic, relying on the previously independently reviewed spectral cap and uniform interpolation proofs, not on numerical experiments.
