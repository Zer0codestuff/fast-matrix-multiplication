# Rank-matched oblivious subspace injection: relative accuracy and a necessary failure gap

26 December 2026. **Real exact-arithmetic information/geometry theorem.** This addresses the remaining small-failure question following Problems 5.1 and 5.2 of the Simons Workshop note. It is not a new oblivious sparse embedding construction, a finite-bit sampler, an arithmetic running-time theorem, or a hardware claim.

An (r,alpha,delta)-OSI is a random real matrix Omega of n rows with S=Omega Omega^T, E S=I, and, for EVERY fixed r-dimensional subspace W, Pr(S|_W >= alpha I)>=1-delta. No upper embedding bound, no simultaneous injection on all augmented spaces, and no independence between leading and tail sketches. Put epsilon=1-alpha, take alpha>=1/2, and use squared Frobenius relative errors.

Three conclusions:

1. Under precisely the original rank-r OSI, both ordinary sketch-and-solve least squares with r unknowns (arbitrary number of right sides), and ordinary randomized rangefinder with target rank r (also the best rank-r approximation inside its sampled range), have relative squared error at most 1+t except on probability

       delta + C (epsilon+delta)/t,                             (1)

   for any t>0. In particular delta=O(epsilon) suffices for 1+O(epsilon) error with fixed high success probability, independently of r,n, number of right sides and trailing singular values. No rank-(r+1) assumption or union over tail directions is needed. A separate elementary hyperplane lemma shows E[(alpha-lambda_min G)_+] <= C(alpha delta+(1-alpha)/r) on ANY fixed (r+1)-dimensional compression G, even though a rank-r OSI need not be a rank-(r+1) OSI.

2. Least squares has sharp worst-case tail order min(1,epsilon/t) when delta<=epsilon, over all dimensions, for 0<t<=1. Even a globally injective sketch (delta=0) attains this lower probability on a fixed single-RHS example. Thus relative 1+O(epsilon) error cannot be paired with a vanishing failure probability uniformly across dimensions, however small the stated OSI failure is.

3. **Randomized SVD itself also cannot have O(epsilon) failure at 1+O(epsilon) relative error for arbitrarily small polynomial OSI failure.** More quantitatively, for epsilon<=t sufficiently small and log(16/delta)<=c/sqrt(t), there is an exactly isotropic rank-r OSI with r of order 1/sqrt(t), wide-spectrum square diagonal A and sketch width strictly below the ambient dimension, whose *untruncated* rangefinder squared error is >1+t times the optimal rank-r error on probability at least c epsilon/sqrt(t). The rank-r approximation in that range cannot do better. For any fixed C>0 and any fixed power a>0, take t=4(C+1)epsilon and delta<=epsilon^a chosen e.g. exp(-c'/sqrt(t)) to get failure Omega_C(sqrt(epsilon)) rather than O(epsilon). In fact the sketch can have superpolynomially small positive failure. All choices of r, width and ambient size are explicit polynomials in the displayed parameters for polynomial delta. This is not a claimed tight SVD tail law for every t or every fixed r. For delta=0, global injection holds almost surely and a rangefinder is exact, so exact-zero and arbitrarily small positive failure are genuinely different.

The first result is a positive resolution at constant success; the second and third resolve the remaining stronger high-success possibility negatively for the *unmodified* algorithms. We do not exclude algorithms that repeatedly sample, verify, aggregate, or impose additional assumptions.

## 0. Primary comparison and model

Fresh direct 2025–26 arXiv/GitHub/primary gate: [Simons Workshop arXiv:2602.05394v3, §5.1](https://arxiv.org/html/2602.05394v3), Problems 5.1/5.2 and the paragraph after the August updates explicitly ask whether sufficiently small OSI failure (e.g. polynomial in epsilon) suffices. Camaño–Epperly–Meyer–Tropp's 2025 OSI theorem gives a constant approximation. [Townsend–Wang, arXiv:2604.10215v2](https://arxiv.org/html/2604.10215v2), directly checked latest August version, already gives counterexamples (Thm4/5/7): LS has positive constant-loss event even with zero failure, 2x2 SVD loses a constant factor at delta=1/2. Their Prop6/8 assume injectivity on one extra dimension (simultaneously on every augmented trailing direction in Prop8), giving a positive bound through a Schur complement. They explicitly note the probability vs accuracy tradeoff. Their Thm5's tunable rank-one example also yields stronger small-threshold negative instances by parameter choice; we claim no novelty for those original examples. Our new results remove the *augmented* assumption while preserving dimension-free relative order at constant success, give a sharp high-dimensional LS tail with global injection, and construct a genuine rank-deficient compressed rangefinder with near-perfect injection and arbitrarily small positive OSI failure. The rank-r random hyperplane and rank-matched rotated-tail construction below do not follow from the quoted augmented-space assumption or the earlier 2x2 constant-failure example. Related [arXiv:2611.12867v1](https://arxiv.org/abs/2611.12867) studies optimal SparseStack injectivity with constant distortion; it neither claims this relative-accuracy/failure theorem nor supplies our sketch. The targeted 2025–26 and GitHub searches found no equal-scope small-failure rangefinder negative or rank-matched constant-success theorem. Negative searching is not proof of absence. Standard sketch-and-solve/rangefinder algebra and standard spherical projection concentration are explicitly credited, not asserted novel.

## 1. Expected one-extra-dimensional deficiency without extra injection

Fix an arbitrary (r+1)-dimensional subspace with an orthonormal basis U. Let G=U^T S U >=0, B=G-alpha I, and tau=max(0,-lambda_min(B))=(alpha-lambda_min G)_+. We claim

    E tau <= C alpha delta + C (1-alpha+alpha delta)/r.        (2)

The crucial comparison uses an independent Haar unit normal w in R^{r+1}. Conditional on any fixed w, the physical space U w^perp has dimension r, so the probability over S that the quadratic form B restricted to w^perp has a negative direction is at most delta. Hence the joint probability of this event over (S,w) is at most delta. This is averaging fixed subspaces, not an injection assumption on a subspace chosen from S.

For any fixed B with tau>0, two strictly negative eigenvalues imply failure on every hyperplane by dimension intersection. Otherwise in a fixed orthogonal basis B=diag(-tau,B_+) with B_+ >=0. Write w = (w_1,sqrt(1-w_1^2) v), v unit in R^r and independent of w_1^2. The event

    w_1^2 <= 1/(100r),       v^T B_+ v <= 4 tr(B_+)/r           (3)

has absolute constant probability c0>0 uniformly over r>=1 and B. To see the first bound realize w by normalizing independent real standard Gaussians: |g_1|<=1/20 has fixed positive probability, and ||g_tail||²>=r/2 has probability >=1/12 by Paley-Zygmund using E= r, E(square)=r²+2r. These are independent. The second follows from E vv^T=I/r and Markov, including the zero-trace case. Gaussian use here is only the ordinary analytical law of a random direction, not a sampling algorithm.

The actual vector x=e_1-w_1 w lies in w^perp. Its quadratic form is exactly

    x^T B x = -tau(1-w_1²)^2 + w_1²(1-w_1²) v^T B_+ v.

On (3), this is at most -0.98 tau+0.04 tr(B_+)/r². Since there is just one strictly negative eigenvalue, tr(B_+)=tr B+tau <=(tr B)_+ +tau. The bound is strictly negative whenever tau> (tr B)_+/(8r²). This direction has nonzero norm on (3). Thus any B with tau>(tr B)_+/(8r²) has conditional hyperplane failure probability at least c0. This includes the case of multiple negatives. Averaging the preceding OSI inequality gives Pr(tau>(tr B)_+/(8r²))<=delta/c0.

Because G>=0, tau<=alpha. For every fixed coordinate e_i in this compression, E G_ii=1 and Pr(G_ii<alpha)<=delta (extend the coordinate to any fixed r-subspace). Consequently

    E(G_ii-alpha)_+ = 1-alpha + E(alpha-G_ii)_+
                     <=1-alpha+alpha delta.
    E(tr B)_+ <= sum_i E(G_ii-alpha)_+
              <= (r+1)(1-alpha+alpha delta).

Combining the bound on tau outside the exceptional event and tau<=alpha within it proves (2). In particular if beta=lambda_min G, which is nonnegative, E beta >=alpha-E tau. For any fixed last-coordinate unit vector y and t_y=y^T S y in this compression,

    0 <= t_y-beta,     E(t_y-beta) <= 1-alpha+E tau
                          <= C(epsilon+delta).                 (4)

No tail averaging over random subspaces dependent on S has been used. Normality of the auxiliary random normal is immaterial beyond (3).

## 2. Positive theorem for both algorithms, including multiple RHS

Let Q be a fixed orthonormal basis of the leading r-space and let E be the event M=Q^T S Q >=alpha I. Pr(E^c)<=delta. For any fixed unit y perpendicular to Q set g=Q^T S y and t_y=y^T S y. In the fixed augmented compression [Q,y], beta=lambda_min G>=0. Even though beta itself need not exceed alpha, G-beta I>=0 exactly. The elementary block positivity argument used in Townsend–Wang Prop6 gives

    g g^T <= (t_y-beta)(M-beta I).

If t_y=beta, positivity forces g=0. On E, M invertible, beta>=0 and M-beta I>=0, and therefore, without assuming any upper bound for M,

    ||M^-1 g||²
      <= (t_y-beta) ||M^-1(M-beta I)M^-1||
      <= (t_y-beta)/alpha.                                    (5)

The last eigenvalue estimate is (lambda-beta)/lambda² <= 1/lambda <=1/alpha for lambda>=alpha. Thus E[1_E ||M^-1g||²]<=C(epsilon+delta)/alpha by (4). This controls the *same* leading-space event E for every tail vector. No union on their number and no event conditioning that would destroy isotropy.

For full-column-rank A with r columns, choose Q spanning its column space. For each column b_j of RHS B, write exact optimal residual b_j-Ax_j =l_j y_j, l_j>=0 and y_j unit perpendicular to Q when l_j>0. On E the sketched minimizer is unique, with true fitted-vector error A(tilde x_j-x_j)=l_j Q M^-1 g_j by the normal equations. True residual is orthogonal to that error, giving exact squared residual ratio

    ||A tilde X-B||_F² = sum_j l_j² [1+||M^-1 g_j||²] on E.

For zero l_j the fitted error is zero on E. If all residuals vanish, exact solution on E; otherwise weight fixed y_j by l_j² / sum l_j², use (5) termwise in expectation and Markov with threshold t. This gives (1), with 1/alpha<=2 and no dependence on RHS count.

For the rangefinder set Q=V_1, top right singular frame of A, and y_j the fixed trailing right singular vectors. Write Y=A Omega, Omega_1=V_1^T Omega, Omega_2=V_2^T Omega. On E, rank(Omega_1)=r and row j of Omega_2 Omega_1^+ equals g_j^T M^-1. The actual candidate

    A_c = Y Omega_1^+ V_1^T

has rank at most r and lies in the column range of Y. By Omega_1 Omega_1^+=I, the orthogonal right and left bank products in the SVD give the exact identity

    ||A-A_c||_F² = ||Sigma_2||_F² +
                  sum_{j>r} sigma_j² ||M^-1 g_j||².

Thus both the untruncated projection P_Y A and the best rank-r approximation in range(Y) have error no larger than this candidate. This is the standard rangefinder bound (cf. Halko–Martinsson–Tropp Thm9.1); the candidate is only an analytical witness, not an algorithm requiring the leading true frame. For rank(A)<=r, the corresponding fixed right space injects on E after extension, giving exact reconstruction. Otherwise normalize the fixed weights sigma_j² by their sum and again (5) and Markov give (1). In particular a fixed confidence 1-eta is available with t=C(epsilon+delta)/eta; the failure constant cannot in general be replaced by O(epsilon) at t=O(epsilon), as shown below.

## 3. Sharp worst-case least-squares failure even with delta=0

For any 0<epsilon<=1/2 and 0<t<=1 let alpha=1-epsilon, choose r>=ceil(16/t), and

    p = min(1/4, epsilon/(32t)).

Take fixed A=[I_r;0] and b=e_{r+1}. The true optimum is x=0 with squared residual 1. Define S=alpha I plus a PSD addition. With probability p select j uniformly in [r] and a fair sign s and add v v^T, v=(sqrt(alpha)e_j, s sqrt(8 alpha t)). (This is an exact-real Gram law, not a required dense Gaussian sampler.) Its conditional mean addition is diagonal with first r entries alpha/r and last 8 alpha t. With probability 1-p instead add the deterministic diagonal matrix

    D = [epsilon I - p diag(alpha/r,...,alpha/r,8 alpha t)]/(1-p).

Every diagonal is nonnegative: p 8 alpha t<=epsilon/4, and p alpha/r<=epsilon/2 because r>=16/t and p<=epsilon/(32t). Consequently S>=alpha I on every outcome and E S=I exactly. Taking Omega=S^(1/2) is a valid globally injective OSI with delta=0 at every rank. On the first event the normal equations for the sketched minimizer give exactly one nonzero coordinate x_j=s sqrt(8t)/2, whose square is 2t. Hence its true squared residual is 1+2t>1+t. On the other event all cross entries vanish, giving exact optimum. Probability p>=c min(1,epsilon/t). This matches (1) in order over dimensions for delta<=epsilon and t<=1. The lower uses high r permitted by the original theorem; it does not contradict a rank-dependent estimate for small fixed r. In particular t=C epsilon gives fixed positive failure independent of epsilon, even when the OSI failure parameter itself is zero.

## 4. Small-failure randomized SVD lower: a rank-matched tilted bank

Fix small epsilon<=t, L=log(16/delta). Choose an absolute c>0 sufficiently small, r=floor(c/sqrt(t))>=1 and require L<=r (equivalently the claimed constant in the hypothesis, shrinking it to accommodate integer floors). Let

    a0² = g0 = 1-epsilon/2,
    a1² = g0+1,
    p = r epsilon/2,             b² = 32 t d.                 (6)

For t sufficiently small r is between c/(2sqrt(t)) and c/sqrt(t), so 0<p<1/2. Choose s>=C(r+L)/epsilon² as an integer, and d sufficiently large that d> s+1 and d >=(s+1)/t; all polynomial in r,L,epsilon^-1,t^-1. Physical ambient dimension is r+d, target rank r, sketch width r+s<r+d. The future input A will be a SINGLE fixed diagonal matrix, not chosen after sketching.

The following random sketch always has exactly r+s columns. Choose a uniformly random orthonormal (s+1)-frame (u,V) in R^d, with u unit, V a d-by-s isometry and V^T u=0. Choose independently a uniformly random coordinate direction v=e_j in R^r (sign optional). Let h=0 (probability 1-p) or h=1 (probability p), independent. Define

    C_h = a0 I_r + h(a1-a0) v v^T,
    T_h = (d/s)(g0+h/r - h b²/d),

    Omega_h = [ C_h                   0       ;
                 h b u v^T           sqrt(T_h) V ] .         (7)

These T_h are positive, since 32t<=1/(4r) on our small-constant choice. The distribution is fixed before input, and is verified below for EVERY fixed r-dimensional subspace, even one mixing the two banks.

Isotropy is exact, not up to tolerance. Top Gram is g0 I+h vv^T. Averaging h,v gives (g0+p/r) I=I. Cross Gram is h a1 b v u^T, mean zero by the antipodal symmetry of u. On the tail, marginal E uu^T=I/d and E VV^T=(s/d)I, so conditional on h the tail expectation is [h b²/d + T_h s/d]I=(g0+h/r)I. Average h gives I. Thus E Omega_h Omega_h^T=I on the entire physical space.

For any fixed r-subspace W, let Z be its projection on the last d coordinates, a fixed subspace of dimension at most r. With probability >=1-delta over the frame, both

    (d/s)||V^T z||² >= (1-epsilon/8)||z||²  for all z in Z,
    ||P_Z u||² <= C1(r+L)/d                              (8)

hold, with absolute C1. Here only the marginal uniform isometry V and marginal uniform unit u are used; no independence between them is needed. For clarity: for a fixed unit z the first quantity is (d/s) times a ratio of chi-squares with numerator s degrees and denominator d, by normalized Gaussian coordinates. Standard chi-square relative tails from the mgf (1-2q)^(-k/2), and a fixed 1/4-net of the unit sphere of Z of size <=9^r, applied to the centered symmetric quadratic form, yield operator error <=epsilon/8 with failure <=delta/2 at the stated s. The net operator-norm step is ||F|| <=2 max_net |z^T Fz| by approximating a norm-maximizing unit eigenvector. The second is the same normalized-Gaussian representation: numerator chi-square <=C(r+L) with probability 1-delta/4 (mgf at q=1/4), denominator >=d/2 with failure exp(-c'd)<=delta/4 since d sufficiently large. Constants can be enlarged once. These statements are purely analytical about directions, not an algorithm for sampling Gaussian vectors.

On (8), injectivity >=alpha holds on all of R^r x Z, which contains W. The h=0 case is immediate from g0(1-epsilon/8)>=alpha. For h=1 write x=x_perp+x_v v, y=u^T z. The excess over alpha(||x||²+||z||²) is exactly

    (g0-alpha)||x_perp||² + (a1²-alpha)x_v²
      +2 a1 b x_v y+b² y² + T_1 ||V^T z||²-alpha||z||².

Complete the scalar square in x_v, using a1²-alpha=1+epsilon/2>0. The potentially negative resulting term is only

    -[alpha b²/(a1²-alpha)] y² >= -b²||P_Z u||² ||z||².

Meanwhile (8) gives T_1||V^T z||²-alpha||z||² >=
[(g0+1/r-32t)(1-epsilon/8)-alpha]||z||² >= [1/r-32t]||z||²,
where g0<=1 and 1/r<=1 give the omitted rounding loss <=epsilon/4 and g0-alpha=epsilon/2. Because L<=r and t r²<=c², take c small enough that

    32t <= 1/(4r),
    32t C1(r+L) <= 1/(4r).

The negative term is at most the latter times ||z||². Hence the total quadratic excess is nonnegative. This proves the claimed (r,1-epsilon,delta)-OSI using only fixed-subspace probability. It neither asserts a two-sided OSE nor requires injection simultaneously on all such W. All constants in (8) work uniformly, not tailored to the bad event or to A.

Now let A=diag(I_r,tau_s I_d), where 0<tau_s<1 and tau_s² b²<=1. The true best rank-r squared error is d tau_s². On h=1 the range of A Omega is the orthogonal direct sum of the r-1 top directions perpendicular to v, the s tail directions V, and the 1-dimensional line spanned by a1 v+tau_s b u. All directions here have their natural embeddings in the two coordinate banks. Exactly d-s-1 further tail directions contribute tau_s² each to squared residual. In the plane of v,u, the orthogonal complement to the line gives literal residual

    tau_s² (a1² + b²)/(a1² + tau_s² b²).

Therefore

    ||A-P_(A Omega) A||_F² / (d tau_s²)
       = 1 - (s+1)/d + (a1²+b²)/(d(a1²+tau_s² b²))
       >= 1 - t + 32t/3
       > 1+t .                                               (9)

We used a1²<=2, tau_s² b²<=1, and d>=(s+1)/t. This is for the full sampled range, not a rank-r approximation that could be defeated simply by lack of output rank. Any rank-r approximation in this range has at least this error. Probability h=1 is p>=c epsilon/(4sqrt(t)), with no mass subtraction for (8) because (9) holds for every frame and direction on the bad mixture. This establishes conclusion 3.

For a prescribed fixed coefficient in a norm-relative guarantee 1+C epsilon, take t=4(C+1)epsilon; then sqrt(1+t)>1+C epsilon for sufficiently small epsilon. Choose L <= r and also L tending to infinity faster than any fixed power of log(1/epsilon), e.g. L=r/2 and delta=16 exp(-L) for small epsilon. This is less than every fixed power of epsilon, yet the actual failure probability is Omega_C(sqrt(epsilon)) >> epsilon. The same verifies the result for each requested polynomial failure by choosing this stronger OSI. With exactly delta=0, a countable dense set of physical unit directions plus continuity makes S>=alpha I simultaneously almost surely, hence Omega has full row rank and A Omega has the whole range of A. This is the stated exact-zero distinction.

## 5. Reproduction and limits

The finite rational checker supplements the proofs: literal quadratic projection on rational unit normals and the one-negative trace guard; exact Schur-transfer inequalities and actual multiple-RHS minimizers; exact isotropic rank-one/dyadic Gram mixtures and LS failures; exact rotated-frame top/tail isotropy through finite signed coordinate support, literal two-dimensional range residual and actual rational column projector controls for the lower. It also checks the symbolic parameter inequalities for explicit large regimes without materializing giant matrices. A finite signed-coordinate fixture is used only for algebraic identities and isotropy, not as a substitute for the Haar probability event (8). No actual Gaussian sampling algorithm, arbitrary precision performance claim, or universal optimal SVD failure law has been proved. Primary source credit and all scope qualifications are essential.
