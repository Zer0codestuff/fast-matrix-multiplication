# Sharp fractional-Schatten column selection: the complete relative-accuracy and finite-dimension frontier

December 26, 2026. **New worst-case column-projection complexity for every fixed 0<p<=2**, including nuclear norm p=1. The input A is an arbitrary real or complex matrix with n columns (arbitrary number of rows), target rank 1<=r<=n, and a selected set I of m actual columns. The output is the ordinary orthogonal column projection P_I A, where P_I projects onto the span of A[:,I]. It may have rank m, NOT necessarily r. Let z=p/2 and T_p(A,r)=sum_(j>r) sigma_j(A)^p. We consider the ratio of p-th power errors to T_p(A,r) and count selected original columns, not a matvec oracle budget.

For fixed p and 0<=epsilon<=1/4, the minimum universal column budget for

    ||A-P_I A||_(S_p) <= (1+epsilon)||A-A_r||_(S_p)

is, up to constants depending only on p,

    m_*(n,r,epsilon) = Theta_p(min{ r epsilon^(-p/2),
                                  r^(2/(p+2)) n^(p/(p+2)) }).          (T)

Use epsilon^(-p/2)=infinity at epsilon=0; rank-r inputs require >=r columns and the formula is always >=r. For fixed rational p the upper selects deterministically on ordinary rational input in polynomial bit work (exact-real existence for every fixed real p). For p=1 the near-relative column requirement in sufficiently wide matrices is Theta(r/sqrt(epsilon)), instead of the Frobenius Theta(r/epsilon). At exactly epsilon=0 the nuclear column budget is Theta(r^(2/3)n^(1/3)). Lower bounds already use explicit real symmetric rational matrices (square with zero padding if needed). The same statement for PSD Nystrom residual in Schatten z-power holds by A=K^(1/2), z=p/2; z<1 is a quasi-norm. No claim for a rank-r approximation constrained to the selected span, entrywise l_p, p>2, sublinear entry acquisition, MM exponent or hardware.

Additionally a complete all-shape worst-case projection **power ratio** for 0<p<=2, ignoring zero tails, is

    sup_A min_(|I|=m) ||A-P_I A||_(S_p)^p / T_p(A,r)
      = Theta_p( [(m+1)/(m-r+1)]^z * (n-m)/(n-r) ),                 (W)

for r<=m<=n, r<n, and arbitrary number of rows including n. For m=n ratio zero. This statement by itself gives only constant-factor accuracy; (T) is the finer near-one frontier. It also gives deterministic polynomial-bit selection for fixed rational p. The upper uses only standard volume sampling conditionals and exact expected Schur quantities; neither novel sampling hardware nor runtime improvement is asserted.

## 0. Primary literature gate and scope

[Guruswami–Sinop, arXiv:1104.1732v4](https://arxiv.org/abs/1104.1732v4), Theorem 1 and lower bound, already give the Frobenius sqrt((m+1)/(m-r+1)) worst-case factor and optimal r/epsilon column count in the large-dimension regime. [Chen–Epperly–Tropp–Webber, CPAM 2025, Appendix C.4](https://tropp.caltech.edu/papers/CETW25-Randomly-Pivoted-CPAM.pdf) credits volume sampling and proves the classic exact trace formula and relative Nystrom trace guarantees; [Cortinovis–Kressner 2412.13992v2](https://arxiv.org/abs/2412.13992v2) provides efficient adaptive pivoting Frobenius and PSD trace algorithms. [Dereziński–Khanna–Mahoney 2002.09073v3](https://arxiv.org/abs/2002.09073v3) gives spectrum-dependent Frobenius CSSP and PSD trace multiple-descent estimates. [Cai–Xu–Xu 2303.07984v2](https://arxiv.org/abs/2303.07984v2) studies spectral residual selection by interlacing. [Damle 2607.13532v1](https://arxiv.org/html/2607.13532v1) analyzes Bischof–Stewart/GKS Frobenius and spectral column selection; [Kozyrev–Osinsky 2610.08576v1](https://arxiv.org/html/2610.08576v1) accelerates volume sampling for inverse-Frobenius selection, a different objective. [Boutsidis–Mahoney–Drineas 0812.4293v2](https://arxiv.org/abs/0812.4293v2) uses the spectral norm (their symbol TNorm), not nuclear norm. [Li and Woodruff, ICML 2020 input-sparsity Schatten low-rank approximation](https://proceedings.mlr.press/v119/li20q.html), and recent [2609.35840](https://arxiv.org/abs/2609.35840), concern freely chosen rank-r approximations or matvecs, not original column counts. Recent [2511.02740v2](https://arxiv.org/abs/2511.02740v2) treats subset optimization hardness, not these guaranteed factors versus unconstrained rank-r benchmark. The entrywise l_p CSSP literature is not a Schatten comparison.

The classical volume sample, elementary symmetric polynomial identities, matrix trace concavity, Newton inequalities, conditional-expectation derandomization and rank-one flat-tail hard blocks are credited. New points are the fractional **matrix** Jensen/Hölder balance against the selected tail mass (giving epsilon^(-p/2) rather than epsilon^-1), its matching finite-size transition and lower family, and the complete arbitrary-shape fractional log-determinant risk. Direct current arXiv, GitHub and 2025–26 keyword gates on nuclear/Schatten column relative projection, DPP fractional moments and near-relative sample count (December 26) found no same-scope p<2 result. This does not claim novelty of classical Frobenius large-n counts or elementary symmetric identities themselves.

## 1. Exact expected residual matrix beyond the scalar trace identity

Set K=A* A PSD with eigenvalues lambda_1>=...>=lambda_n>=0 (squared singulars, padded by zeros). The residual Gram of column projection on I is

    R_I=K - K[:,I] K[I,I]^dagger K[I,:].

It is PSD, rank at most n-m for independent selected columns, and its eigenvalues are squared residual singulars. If rank K<=m, a rank basis extended with arbitrary indices gives zero error; assume rank K>m hence positive e_m(K). The fixed-size volume law chooses I with weight det(K[I,I])/e_m(K). All positive-weight I are independent. If a zero-volume principal block occurs, its adjugate times the outside columns vanishes: the adjugate is zero unless rank deficiency one, and in that case its range is in the kernel of K[I,I], annihilated by K[:,I] because K is PSD. Thus matrix differentiation of the principal-minor sum is valid even with rank-deficient candidate blocks. For Hermitian K the derivative of e_m in Hermitian direction Z is tr(G_m Z), with G_m equal to the sum of embedded principal adjugates. Since e_m is a spectral polynomial, G_m has eigenvalues e_(m-1)(lambda with i removed) in any eigenbasis of K (also repeated eigenvalues, by polynomial continuity). Consequently the EXACT expectation has the same eigenbasis as K:

    E R_I = K - K G_m K/e_m(K);
    b_i = lambda_i e_m(lambda with i removed)/e_m(lambda).           (1)

This follows by weak linearity over all enumerated I, not an independence approximation. It is the standard principal-adjugate identity at matrix level. By concavity of trace X^z for PSD X and 0<z<=1,

    E tr R_I^z <= tr (E R_I)^z = sum_i b_i^z.                       (2)

The full expected trace-power need not be spectral-invariant; only this Jensen bound is used.

For fixed tail lambda_(r+1..n), each b_i is nondecreasing in every leading eigenvalue. In its own argument this is immediate from b_i=lambda_i B/(B+lambda_i C), B=e_m(lambda_-i), C=e_(m-1)(lambda_-i). Otherwise b_i is increasing in B/C, which, as a function of one other argument u, equals (e_m(rest)+u e_(m-1)(rest))/(e_(m-1)(rest)+u e_(m-2)(rest)). Its derivative is nonnegative by the unnormalized Newton inequality. Zero denominators are handled by positive perturbation/continuity. Thus increase all r leading eigenvalues together to infinity, without changing T_p; the right hand side of (2) only increases. Assume first that the tail has >ell=m-r positive entries (otherwise total rank<=m). Write a_i=lambda_(r+i), s=n-r, S=sum_i a_i^z=T_p(A,r)>0, and let

    R=e_(ell+1)(a)/e_ell(a), P_i=a_i e_(ell-1)(a without i)/e_ell(a),

where ell>=1. These P_i are the inclusion probabilities for selecting ell distinct tail labels with product weights. Sending leading eigenvalues to infinity in (1) gives b_i=R for each of the r leading labels, and b_(r+i)=a_i(1-P_i) on the tail. This is a finite polynomial quotient limit, not a limit of the actual random residual eigenvalues.

## 2. The selected-tail mass inequality and sharper near-one bound

Put L=(sum_i a_i^z P_i)/S in [0,1]. Because sum P_i=ell, Newton and nonnegative elementary coefficients give

    P_i <= a_i/R,
    R e_(ell-1)(a without i)/e_ell(a)
      <= e_(ell+1)(a) e_(ell-1)(a) / e_ell(a)^2 <=1.              (3)

For 0<z<1, obtain from (3)

    ell R^z <= sum_i a_i^z P_i^(1-z)
         <= (sum_i a_i^z)^z (sum_i a_i^z P_i)^(1-z)
         = S L^(1-z).                                          (4)

The second inequality is Holder with conjugate exponents 1/z and 1/(1-z); zero probabilities are harmless. At z=1 use R ell<=S (or continuity). Because a->a^z is increasing and P_i are co-monotone in a_i, Chebyshev rearrangement gives

    L >= ell/s.                                                (5)

For explicit co-monotonicity, P_i-P_j=(a_i-a_j)e_(ell-1)(a with i,j removed)/e_ell(a). Equation (5) is simply the average of all pairwise nonnegative products. Neither independent inclusion assumptions nor a flat spectrum is required.

From (2), leading-infinity bound, scalar (1-P)^z<=1-zP, and (4),

    E ||A-P_I A||_(S_p)^p / S
       <= 1 + (r/ell) L^(1-z) - z L.                           (6)

At z=1 interpret the positive term as r/ell using (4). This sharper balance between new leading residual and removed tail mass is the core. For z<1 and x=r/ell, the maximum over L>=0 of x L^(1-z)-zL is C_z x^(1/z), by the derivative critical point L=[(1-z)x/z]^(1/z). Thus ell>=C_p r epsilon^-z yields a power ratio <=(1+epsilon)^p, with ample slack on increasing C_p. At z=1 the simpler upper 1+r/ell suffices. For the finite-dimension exact target, (5) yields the correction <=0 as soon as

    r/ell <= z (ell/s)^z,    or    ell >= (r s^z / z)^(1/(1+z)).

With sufficiently larger constant, obtain a strict margin at least (z/2)ell/s below one whenever ell<s. If requested ell>=s, just select all columns. Up to constants, r+min{C_p r epsilon^-z,C_p r^(1/(1+z)) s^(z/(1+z))} capped at n is exactly the upper in (T), since n>=r and r+ r^(1/(1+z))s^(z/(1+z)) is comparable to r^(1/(1+z)) n^(z/(1+z)). This does not require the selected rank-m space to contain an approximation of rank r of the same error. A rank-r restriction would remove the key tail benefit.

## 3. Matching lower finite-dimension sample complexity

Fix q=m/r>=1. Construct r independent blocks of width N>=2, with block A_N=w w^T + tau (I-w w^T), where w=ones/sqrt(N), and a common positive rational tau tending to zero. This matrix is rational since w w^T=ones/N. Embed them diagonally in a square n-by-n input and pad zeros, provided rN<=n. Best rank-r tail power is r(N-1) tau^p. In any column selection put q_j selected active columns in block j, sum q_j<=m. If some q_j=0, one unit leading singular value remains and the ratio tends to infinity as tau->0. Otherwise by the Schur inverse identity for a positive definite block, the exact nonzero residual squared singular values of block j are tau² with multiplicity N-q_j-1 and

    tau² N / [q_j + tau² (N-q_j)]

once, when q_j<N. The block q_j=N contributes zero, consistent with the sum formula in the limit. To derive it, the complement principal block of K_N^-1 is tau^-2 I +(1-tau^-2)11^T/N. This has the stated inverse spectrum. The limit total ratio is therefore

    1 + [sum_j ((N/q_j)^z-q_j)]/[r(N-1)]
       >= 1 + [(N/q)^z-q]/(N-1),                              (7)

using convexity and monotonic decrease of x->N^z x^-z-x for x>0. All selections are handled, not only balanced ones. Set N=ceil(B_z q^(1+1/z)) for a fixed B_z>1 with B_z^z>=2. Then the last increment is >=c_z q^-1/z for every q>=1. There are finitely many subsets, so for a sufficiently small positive rational tau the strict separation persists for ALL of them simultaneously. Such an N fits in the ambient if q<=c_z (n/r)^(z/(1+z)), adjusting constants and taking N>=2. Hence m below a sufficiently small constant times min{r epsilon^-z, r^(1/(1+z)) n^(z/(1+z))} cannot attain (1+epsilon) relative norm (since for fixed p, (1+epsilon)^p-1<=C_p epsilon on [0,1/4]). For m<r the zero-tail rank-r example already fails. If the threshold is O(r), that trivial lower suffices, including r near n and small finite n. At epsilon=0 any q in the displayed ambient range has strict positive increment. This proves matching (T) for every n,r,epsilon. The hard example uses only column projections, no oracle restrictions. At p=2 the large-n branch recovers the classical order.

## 4. General all-shape power-ratio frontier

First an exact generating polynomial for volume sampling on K:

    E det(I+t R_I) = [sum_(j>=0) binom(m+j,m) e_(m+j)(lambda) t^j]/e_m(lambda)
                   = f^(m)(t)/[m! e_m(lambda)],
    f(t)=det(I+tK).                                            (8)

Indeed the j-th coefficient for I is the sum of det K[I union J,I union J]/det K[I,I] over j-subsets J of the remaining indices, by Schur determinants. A singular principal I is omitted by volume law; every larger principal matrix containing a singular PSD principal block is singular, so no nonzero coefficient is lost. Count binom(m+j,m) ways to pick I inside the union. Formula (8) has nonpositive real roots by Rolle (strictly negative finite roots; constant term one), equivalently factors as prod(1+t rho_j) with nonnegative rho_j, zeros padded up to d=n-m. It is a scalar mean polynomial, not the characteristic polynomial of E R_I.

For 0<z<1, integrate Jensen log and the identity integral_0^infty log(1+t a) t^(-1-z) dt = c_z a^z for a>=0. This gives E tr R_I^z <=sum rho_j^z. For z=1 use the exact first coefficient. To bound it for all ell=m-r>=0, count, for every (m+j)-subset, at least binom(ell+j,j) ways of removing j tail labels, dropping the disjointness restriction only for an upper bound:

    binom(ell+j,j) e_(m+j)(lambda) <= e_m(lambda) e_j(a).

Thus the coefficient in (8) is <=c^j e_j(a), where c=(m+1)/(ell+1); the ratio of binomial coefficients is a product of (m+h)/(ell+h), h=1..j. Hence E det(I+tR_I)<=prod(1+c t a_i) for all t>=0; integrate log to obtain the power-ratio bound c^z. This new fractional comparison is a constant-factor bound, not the sharper near-one balance in §2.

When d/s<1/2 (ell>s/2), we sharpen by d/s. The trace of the mean root bank is (m+1)e_(m+1)(lambda)/e_m(lambda). Replace the top r and the largest h=floor(ell/2) tail eigenvalues by infinity, using monotonicity of the elementary ratio (Newton as in §1). The remainder has every value <=(S/(h+1))^(1/z). Its length s-h and ratio index ell-h; counting e_(ell-h+1)/e_(ell-h) gives at most d/(ell-h+1) times that maximum. For ell>s/2, h+1 and ell-h+1 are Omega(s), so the trace of the d-root bank is <=C n d/s (S/s)^(1/z). Concavity of scalar x^z on these d roots yields

    sum rho_j^z <= d^(1-z) (sum rho_j)^z <= C_p (d/s)(n/s)^z S.

The factor n/s is comparable to c when ell>s/2. For d/s>=1/2 the earlier c^z bound suffices. At m=n residual zero; at rank<=m trivial. This proves the upper (W).

For the matching lower, choose a real n-by-s isometry V by coordinate replication: replicate each coordinate basis vector at least floor(n/s) times, dividing each copy by the square root of its number of copies. Every row has squared norm <=2s/n; V V^T is rational. Set A=I - V V^T + tau V V^T. For any J=I^c of d rows, if V_J lacks full row rank, the residual of these m selected columns has a unit singular on an uncovered direction and the relative power diverges as tau->0. Otherwise Schur inverse shows that residual squared singular values divided by tau² converge to eigenvalues of (V_J V_J^T)^-1. Their trace-power is at least d(n/(2s))^z by Jensen on the d positive eigenvalues, whose sum is <=2ds/n. Divide by the optimal s tau^p tail; this gives (d/s)(n/(2s))^z, sharp for ell>s/2. When ell<=s/2, instead use an active input with effective tail s0=min(s,2ell+1), n0=r+s0, and pad zero columns and rows. Then d0=s0-ell≥s0/2, s0 comparable ell+1, so ratio >=c_p[(m+1)/(ell+1)]^z. Any m-set with fewer than m active columns can be extended to m active columns and projection only improves, so zero padding does not defeat the lower. All lower families are real and rational for rational positive tau; the asymptotic ratio is a lower bound on the supremum. This proves (W).

## 5. Deterministic polynomial-bit selection, not a random expectation-only guarantee

For a fixed prefix S of an ordered volume sample of size m, conditional on S the remaining (m-|S|)-set has volume law of the actual Schur residual K_S on the remaining labels, because det K[S union I]=det K[S] det K_S[I]. Every prefix on the positive-volume path is independent. Uniform random ordering of the eventual unordered sample realizes these conditionals, without needing to enumerate them. For the near-one guarantee use the potential tr[(E R_leaf | S)]^z. Compute the conditional expected matrix by (1) for the residual K_S and the remaining cardinality, embedded back in original coordinates. It is the weighted mean of child conditional expected matrices. Trace concavity shows the weighted child potentials average no larger than the parent's, so some positive-probability child does not increase it. At each step deterministically choose such a child (or approximately smallest); leaf potential is the actual residual trace-power. Zero-probability branches are recognized by exact rank and positive principal pivots. For (W) use instead the factorization-root potential of the conditional polynomial (8); log Jensen and the positive integral imply the same weighted child-potential inequality, and again the leaf is exact residual trace-power. For z=1 use the first coefficient. Both scans need only O(nm) polynomial matrix/characteristic computations.

For ordinary rational or Gaussian rational A with entry height B, K=A*A rational and the exact residual K_S recomputed from the original principal inverse with polynomial coefficient height (clearing a common denominator of polynomial bits in n, row count and B, fraction-free linear algebra). Avoid repeated rational expression growth by recomputing from original. Compute e_m by Newton identities and derivative matrix by the classical Newton transform G_m=sum_(j=0..m-1)(-1)^j e_(m-1-j)(K) K^j, all polynomial bit height by bounded degree and exact powers. For polynomial potential (8), form counterpart in x with roots rho_j via x^(n_remaining-m_remaining) L(-1/x), factor exact zero powers, and isolate positive roots by standard rational square-free/Sturm isolation or other polynomial-bit real-root methods. For any fixed rational z in (0,1], matrix traces of the form tr X^z on PSD rational X can be approximated additively to any dyadic tolerance with polynomial work in input height and log tolerance inverse: isolate roots after a common rational scaling, use monotone bounded algebraic bisection for x^z (fixed rational numerator/denominator). All nonzero eigenvalues of the rational PSD matrices in the original problem are bounded away from zero by 2^-H for polynomial H, from the first nonzero characteristic coefficient and a polynomial-bit norm cap. Thus if S>0 use a known positive rational lower bound on S=T_p; if rank<=r, return an exact basis. The chosen child with smallest approximate potential increases the true potential by at most twice its additive error per step. Allocate the additive tolerance across <=n steps. For (T) with epsilon>0 the above constants allow a strict error margin proportional to epsilon*S, or use the finite-dimension branch with strict margin at least c_p S/n. At epsilon=0 choose the latter with sufficiently larger absolute constants or all columns. For (W) choose an additive tolerance small enough relative to its explicit positive factor (or return all columns when d=0); constants absorb it. This produces the claimed ordinary polynomial-bit algorithm for fixed rational p, and exact-real existence for every fixed real p. No exact radical comparisons or hidden infinite precision.

The checker records literal rational PSD Schur residuals with singular omissions, conditional expected matrix and Newton derivatives, determinant-polynomial coefficients, tail-label probabilities and Newton/Hölder guards (rational exponents on selected controls), block lower and reciprocal residual identities, and actual deterministic nuclear potential descent with certified spectral-sum intervals. The analytic inequalities and asymptotic bounds are proved, not established by finite fixture results.
