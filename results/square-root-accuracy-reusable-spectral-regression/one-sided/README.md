# Spectral reduced-rank regression at the ordinary low-rank approximation accuracy cost

**Theorem (exact-real arithmetic, randomized).** Given arbitrary real or complex explicitly sparse A (n-by-c), B (n-by-d), and rank k, let OPT=min_{rank X<=k}||AX-B||_2. For 0<epsilon<1/2, with constant high probability one can return actual coefficient factors X=L R of rank at most k attaining (1+epsilon)OPT, using

    soft-O((nnz(A)+nnz(B)+n+c+d+c²) k/sqrt(epsilon)
          + (n+d+c)k²/epsilon + c^omega)

arithmetic operations, where the tilde hides polylogarithms in dimensions, 1/epsilon, failure probability and max(2,||B||_F/OPT) for positive OPT. Rank-deficient A and B, spectral ties, and an OPT=0 exact branch are included. No ordinary MM exponent or fixed-precision hardware claim. The two leading sparse work dependences improve the COLT2021 Kacham–Woodruff bounds nnz(A)*k/epsilon^1.5 and nnz(B)*k/epsilon to (nnz(A)+nnz(B))*k/sqrt(epsilon); the ordinary B low-rank approximation routine and small-basis overhead remain as in standard randomized block Krylov. Thus the extra full polynomial factor in accuracy of the original nested weighted Krylov reduction is removed, with no new claims of improving ordinary spectral-LRA complexity or linear-system solver lower bounds. The abstract reduction is to ONE ORDINARY (unweighted) approximate spectral LRA of B, spectral-norm estimates, k ordinary moderately conditioned positive solves, and standard projections onto col A. It avoids any weighted singular-vector calculation or iterated inverse square-root approximation.

**Direct priority gate (Dec28 2026).** Sou–Rantzer (2012) [On a generalized matrix approximation problem in the spectral norm](https://www.sciencedirect.com/science/article/pii/S0024379511007038) establish the exact feasibility/rank characterization and weighted truncation solution. Kacham–Woodruff [COLT21, primary PDF](https://proceedings.mlr.press/v134/kacham21a/kacham21a.pdf), §1.1 equations and §3 Corollary 5, §4 Lemmas 6–7, give precisely the optimum formula and an efficient sparse implementation by applying randomized Krylov to AA^+ B (beta²I-Delta)^(-1/2). They identify one extra 1/epsilon factor in accuracy compared with the standard LRA/linear solving costs. Their published leading terms are nnz(B)k/epsilon and (nnz(A)+c²)k/epsilon^1.5, plus (n+d)k²/epsilon and c^omega up to logs; [their code](https://gitlab.com/praneeth10/operator-norm-reduced-rank-regression) implements that approach. We claim NO novelty of the optimal value, existence of weighted truncation, standard sketch preconditioning or ordinary gap-free block Krylov (Musco–Musco [1504.05477](https://arxiv.org/abs/1504.05477)). The new mechanism is the unweighted feasible-subspace transfer F=C W^-1 E below and its robust approximate-span bound; it eliminates the nested filtered LRA. Current arXiv/GitHub/2025–26 direct searches for improvements of COLT21 and the reformulation found no equal-scope faster general operator-norm regression. No new standalone spectral LRA/query lower or speed over latest ordinary LRA is asserted.

## 1. Exact unweighted projector transfer, and stability without the condition of F

Let P be the exact orthogonal projector onto col A, C=PB and D=(I-P)B. For any orthogonal projector Q with range in col A,

    (B-QB)^*(B-QB) = D*D + C*(I-Q)C.

Set W=beta²I-D*D positive definite. The lower bound OPT>=max(||D||,sigma_(k+1)(B)) is immediate from range/rank. For any E of at most k orthonormal columns satisfying ||B(I-EE*)||<=beta, we have C*C<=W as quadratic forms on E-perp. More generally the same holds with any W>0 such that C*C<=W on E-perp and W+D*D<=beta² I. The following is the main new observation.

**Lemma.** Let C and W be arbitrary, W positive, and C*C<=W on E-perp. Put F=C W^-1 E. For any orthogonal projector Q with range containing F, we have
    ||(I-Q) C W^-1/2|| <= 1.                                  (1)
Indeed for any y perpendicular to Q set w=W^-1 C*y. Then E*w=F*y=0, hence ||Cw||²<=w*Ww. The nonnegative real number S=w*Ww equals y*Cw. Cauchy gives S<=||y|| sqrt(S), so y*C W^-1 C*y<=||y||². This is equivalent to (1). Thus Q=proj(col F), rank<=k, gives the exact regression error <=beta, not merely a weighted low-rank existence theorem. In effect a good *unweighted right* approximation to B can be transferred by only k inverse applications, without any Krylov iteration on the weighted target. It works on every E satisfying the ordinary spectral error, with no exact singular-vector assumption. If beta>max(||D||,sigma_(k+1)(B)), choose E top ordinary right singular bank to prove the well-known optimum formula directly. The formula is credited to Sou–Rantzer.

**Robust form.** For any orthogonal Q with ||(I-Q)F||<=h, still take a unit y perpendicular to Q. For w above let w1=EE*w, w0=w-w1. Then ||w1||=||F*y||<=h, w0 in E-perp, and
    ||Cw|| <= ||Cw0||+||C||h
             <= sqrt(S)+(||W||^(1/2)+||C||)h.
Consequently S<=sqrt(S)+(||W||^(1/2)+||C||)h. If sqrt(S)>=1 then S-sqrt(S)>=sqrt(S)-1, yielding
    ||(I-Q) C W^-1/2|| <= 1+(||W||^(1/2)+||C||)h.             (2)
In particular if W<=beta²I and W+D*D<=beta²I then
    ||B-QB|| <= [1+(beta+||C||)h] beta,
provided Q is physically in col A. No smallest singular value of F appears, including rank-deficient transfer coefficients. One may use an actual approximate F' in col A, take Q its exact range, or discard a small singular tail by choosing ||(I-Q)F'||<=h0 and paying ||F-F'||+h0. This is an actual approximate-subspace transfer, not an inverse perturbation estimate for projectors of ill-conditioned columns.

## 2. Standard sparse projector and the positive OPT branch

Use a constant-distortion oblivious subspace embedding of col A with soft-O(c) rows and polylogarithmically many entries per column, as in standard sparse least-squares preconditioning (Clarkson–Woodruff 1207.6365, Nelson–Nguyen OSNAP 1211.1002; same preconditioning primitive used by the COLT21 algorithm). Sketch setup soft-O(nnz(A)+c^omega); reveal exact column rank in the small sketch and retain a true independent column subset A0 of A. The sketch is injective on col A, so the exact rank and subset carry to the physical bank, including rank deficiency. Sketch QR or a small fast rank-revealing Gram factorization yields a nonsingular coefficient preconditioner R0 so T=A0 R0^-1 has T*T spectrum in [1/2,2] after a constant rescale. The matrices T,R0 are interpreted as actions, never form dense T. Each T/T* application costs O(nnz(A)+c²+n+c), including triangular/coefficient operations. Random sketch failure is included in the theorem probability. Standard arithmetic model permits orthogonalization and square roots, exact rank decisions; no fixed-bit condition claims.

For every requested rho>0 define one literal symmetric projector surrogate
    P_rho = T [ (1/4) sum_{j=0}^{J-1} (I-T*T/4)^j ] T*,
with J=O(log(1/rho)) chosen so (7/8)^J<=rho. Its spectrum in col A is 1-(1-lambda/4)^J, hence
    0<=P_rho<=P, P P_rho=P_rho, ||P-P_rho||<=rho.             (3)
It produces actual vectors in col A and the associated coefficient vector in A0 (retain R0^-1 times the small series). P_rho is the SAME linear operator during each subsequent solve; no adaptive inexact-matvec assumption. A rank-zero A has trivial X=0.

Before positive-OPT processing, handle zero exactly. If B=0 return X=0. Draw k+1 Gaussian test columns and form B Omega, with almost surely rank min(k+1,rank B); cap k+1 by dimension, handle k=0 trivially. If its rank r<=k, form exact basis Y of its range and exact coefficients Z=Y^+B. With probability one Y spans B, so B=YZ. Compute candidate coefficient U for A U=Y via the same sketched independent-column preconditioner (exact solve on SA0,SY); if Y lies in col A this is exact. Check AU=Y literally. If true return X=UZ (embed zero coefficient rows for A0 as needed). Else OPT>0 on the rank event. If rank B>k then OPT>0 by Eckart–Young. These checks/operations cost O(nnz(A)k+nnz(B)k+(n+d+c)k²+c^omega) up to standard polylogs. A full dense output is not required: return the factors. No exact dense Gram of the full tall A is needed to verify the zero branch.

Now set a small internal accuracy delta=epsilon/200. Use the ordinary credited Musco–Musco randomized block Krylov spectral LRA of B to produce an actual E of rank <=k with orthonormal columns and
    r_E=||B(I-EE*)|| <= (1+delta) sigma_(k+1)(B).
When rank B<=k we already have its exact row bank, use that E and r_E=0. This step uses the full given B only, and the known arithmetic bound soft-O((nnz(B)+n+d) k/sqrt(delta)+(n+d)k²/delta). We use standard randomized extremal singular-norm estimates on actual linear operators and their adjoints: with probability as close to one as prescribed, give an upper estimate <=(1+delta) true norm using soft-O(1/sqrt(delta)) applications (standard polynomial Lanczos/block Krylov, or the k=1 Ritz bound at accuracy O(delta); scale its lower Ritz estimate upward). The exact zero map is detected almost surely by a nonzero Gaussian probe (if its image is zero then the operator is zero almost surely); test the exact zero case and otherwise run the extremal norm estimator. The residual B(I-EE*) is actual, and the estimate rhat_E is computed with this routine, not assumed free. For an E from exact Gaussian Krylov this also handles ties. These are standard explicit linear-algebra primitives, not new spectral-query results.

Let M_B=||B||_F (actual sparse scan). Iterate rho=1/2,1/4,... using (3). Define
    D_rho=(I-P_rho)B,
    D_rho*D_rho = D*D + B*(P-P_rho)² B.                     (4)
The exact identity uses P P_rho=P_rho and orthogonality of P,I-P. D_rho and its TRUE adjoint are available as fixed linear actions, so estimate its norm by ordinary exact-oracle norm estimation with fresh randomness. Let
    b0=max(rhat_E, dhat_rho),   dhat_rho in [||D_rho||,(1+delta)||D_rho||].
Stop when rho M_B <= delta b0. Since b0>=max(sigma_(k+1)(B),||D||)=OPT>0 this occurs within O(log(max(2,M_B/OPT)/delta)) trials. On all norm-good events,
    OPT <= b0 <= (1+delta)[(1+delta)OPT+rho M_B] <= (1+5delta) OPT.
Each randomized call has failure budget O(.01/(j+1)^2) (including E and fixed residual estimates) so the events are simultaneous by union bound, even with adaptive stopping. The operation bound and correctness are on this constant-high-probability event; no expectation of uncontrolled failed runs is asserted.

Take beta=(1+4delta)b0. Then beta<= (1+10delta)OPT, and the actual SPD matrix
    H=I-D_rho*D_rho/beta²
has spectrum in [delta,1]. Normalize C0=C/beta, D0=D/beta, and let W=H. On E-perp,
    C0*C0 + D_rho*D_rho/beta²
       = (B*B+B*(P-P_rho)²B)/beta²
       <= (b0²+rho² M_B²)/beta² I <= I.
Also H+D0*D0<=I by (4). Thus the lemma's hypotheses hold for the EXACT H we will apply; no perturbation of a tiny true W is needed. It has condition at most 1/delta.

## 3. Actual solves, reconstructed factor and cost

Let K=max(1,M_B/beta). The transfer would be F=C0 H^-1 E. Use k Chebyshev approximate inverse applications (or CG with known spectral enclosure [delta,1]) to compute actual columns of U approximately H^-1 E, each to Euclidean error at most
    tau = delta/[100 k (K+1)²].
These are standard SPD solves and use O(delta^-1/2 log(1/(delta tau))) H applications per column by the usual Chebyshev residual polynomial on [delta,1]. The operator H has an exact fixed action through B/B* and P_rho in (3); each application therefore uses soft-O(nnz(A)+nnz(B)+n+c+d+c²) arithmetic. No inverse square-root action is nested inside a low-rank iteration.

Form the actual short bank
    F' = P_rho2 (B/beta) U,
using a NEW independent tolerance (same preconditioner), rho2=delta²/[100 k (K+1)²]. This latter projector is used only to assemble the bank, not to change H inside a solve. Keep its actual coefficient bank Z0 with F'=A Z0 via (3). Indeed
    ||F'-F|| <= K sqrt(k) tau + rho2 K (1/delta + sqrt(k)tau)
              <= delta/[20(K+1)].
Here ||H^-1 E||<=1/delta; both inequalities follow by the column error/Frobenius bound and K>=1,k>=1. Choose Qhat with orthonormal columns spanning F' exactly (rank<=k); alternatively retain singular directions of F' above a small threshold so ||(I-Qhat Qhat*)F'||<=delta/[20(K+1)], which avoids amplifying tiny transfer singular values. The proof permits exact rank detection in this small bank, not a numerically unstable assumption of full rank. Set Q=Qhat Qhat*. Every retained column is physically in col A. By (2) with beta normalized to 1, W=H and h<=delta/[10(K+1)],
    ||(I-Q) C0 H^-1/2|| <=1+delta/10.
Using H+D0*D0<=I, the actual residual satisfies ||B-QB||<=beta(1+delta/10)<(1+epsilon)OPT. No hidden spectral gap, smallest transfer singular value, exact weighted SVD, or relative accuracy oracle on a cancelled projection is needed.

Compute any coefficient matrix Z1 with A Z1=Qhat using the retained known relation Qhat=F' J, Z1=Z0 J. For instance exact QR of an independent subbank or retained thin SVD gives J with the indicated relation; a thresholded basis admits bounded inverse scales. Then actual X=Z1(Qhat*B), output in factored form, so A X=QB exactly and rank<=k. Its assembly uses O(k nnz(B)+(n+d+c)k²) classical arithmetic in addition to the preconditioned actions; if basis rank zero return 0. No extra full-rank least-squares solve is needed.

The total leading work for norm estimates, ordinary B spectral LRA, and the k transfer solves is soft-O((nnz(A)+nnz(B)+n+c+d+c²) k/sqrt(epsilon)). The polylogs absorb the actual rho stage count, projector truncation lengths, Chebyshev target tolerance, K and failure probability. Add the ordinary LRA small-space overhead soft-O((n+d+c)k²/epsilon), and the one sparse preconditioner setup soft-O(nnz(A)+c^omega). Preprocessing rank and zero branch are within this bound. This proves the claimed epsilon dependence on the full explicit input. No attempt to improve the ordinary unweighted B LRA or its complexity is made here; the novel result is the precise reduction with no accuracy factor lost to a weighted inner Krylov stage.

## Exact support

The rational fixture checks actual real and Gaussian-rational regression instances, exact Gram inequalities on E-perp, actual transfer projector and factor reconstruction, cases where ordinary projected rank truncation fails, exact rank-deficient transfer, perturbed physical span and inverse solve, literal fixed surrogate P_rho and robust residual ledger. Its controls are independent finite exact arithmetic checks, not a comparison of native BLAS timing or a proof of the cited randomized primitives.
