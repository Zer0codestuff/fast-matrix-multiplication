# Complete barrier-existence classification for invariant positive-definite matrix domains

Part of the [barrier classification and obstruction packet](../README.md). Cross-references by proof name: [foundation](../foundation/PROOF.md), [sharp-inradius](../sharp-inradius/PROOF.md), [hyperbolic-existence](../hyperbolic-existence/PROOF.md), [thin-diameter](../thin-diameter/PROOF.md), [curved-projection](../curved-projection/PROOF.md), [invariant-symmetric](../invariant-symmetric/PROOF.md), [kempf-ness](../kempf-ness/PROOF.md).

December 25, 2026. **A constructive unconditional full self-concordant barrier for every conjugation-invariant geodesically convex positive-definite matrix domain of bounded determinant-normalized projection and no complete scalar line**, combined with the negative result of the companion proof to give an exact existence characterization even relative to the weaker along-geodesics convention. The explicit parameter is O(m(1+R)^2), where m is real dimension of the matrix variable and R is the bounded trace-free logarithmic radius. No dependence on raw determinant range, no input-domain thickness constant, and no spectral gap assumption for this existence theorem. Raw barrier evaluation may be expensive for an arbitrary domain, so no bit-work or practical performance claim.

## Theorem and unconditional scope

Use affine-invariant metric on real SPD(n) or complex Hermitian PD(n), n>=2. Let D be a nonempty open geodesically convex domain invariant under orthogonal (unitary) conjugation. It may be unbounded. For P in D put
    X=log P, X°=X-tr(X)I/n, R=sup_{P in D} ||X°||_F.
A complete scalar line means {e^t P:t∈R} fully in D for some P. The following are equivalent:
1. R<infinity and D contains no complete scalar line.
2. D admits a finite FULL self-concordant barrier.
3. D admits a finite WEAK along-geodesics barrier.

In fact if condition 1 holds one can take theta<=C m (1+R)^2 with an absolute constant, m=n(n+1)/2 real and m=n² complex. For a conjugation-invariant domain in the determinant-one manifold (relative open), the necessary-and-sufficient condition simplifies to boundedness, with m reduced by one. The same applies to any fixed determinant slice by scalar congruence. This links domain geometry to barrier existence and extends beyond ball/Karcher domains.

The necessity 3=>1 is the new independent companion thin-diameter §§1--4: every finite weak barrier on arbitrary (not necessarily invariant) D has bounded determinant-normalized projection, and a complete line is impossible. The 1=>2 proof below is unconditional and constructive as a mathematical barrier formula. It uses the classical Euclidean universal barrier theorem in MATRIX Euclidean dimension, not a conjectural spectral-lifting theorem or an arbitrary-domain Riemannian universal barrier. 

Literature gate direct: HNW *Interior-Point Methods on Manifolds: Theory and Applications*, FoCM July2026 DOI 10.1007/s10208-026-09756-8, https://link.springer.com/article/10.1007/s10208-026-09756-8, proves PD squared-distance SC, ball and epigraph constructions, explicitly seeks improved noncommutative barrier mechanisms. CNW *Negative curvature obstructs the existence of good barriers for interior-point methods*, https://arxiv.org/html/2604.07319v1 §5 discusses the difficulty of barriers on general Kempf--Ness sets and domain diameters. Their Corollary1.2 following question asks which convex hyperbolic domains admit finite barriers. Companion foundation/hyperbolic-existence answers that hyperbolic shape question and thin-diameter addresses higher-rank necessity; no general arbitrary noninvariant PD sufficiency is claimed here.

Important newest comparator: Peña--Sendov, *Spectral Self-Concordant Barriers: A Proof of a Conjecture by Tunçel*, October 12 2026, https://arxiv.org/html/2610.17442v1, proves the old Euclidean spectral-lifting conjecture, especially scalar divided difference inequalities Lemma3.4 (3.9)/(3.10) and Lemma3.6. It is not about the affine-invariant metric or the nonlinear log chart. We explicitly do NOT need to assume their new unrefereed theorem: choose a Euclidean universal barrier already on the full Euclidean log-spectral matrix domain and derive the only needed mixed slope estimates straight from its unitary invariance, Euclidean SC and scalar transposition. This avoids re-proving the general lift of an arbitrary supplied diagonal barrier as a claimed discovery. The new ingredient is the affine-invariant Hessian transport and trace-free weighted commutator control, and the domain characterization including unbounded scalar scales. Classical Lee--Yue, *Universal Barrier is n-Self-Concordant*, Math. Oper. Res. 46(3) 2021 1129--1148 DOI 10.1287/moor.2020.1113, https://arxiv.org/abs/1809.03011, proves the Euclidean universal barrier gradient parameter equal at most to Euclidean space dimension for any proper convex domain (including unbounded no-line cases), with Nesterov--Nemirovski framework credited. Classical Ky Fan majorization, matrix spectral calculus and SPD Levi-Civita connection credited. Fresh primary arXiv/GitHub/2025--26 searches before this direction and novelty check found no matching affine-invariant classification or bounded-shape SC transfer. Search not proof of absence.

Convention: barrier respectively full satisfies |(nabla H)(W,U,V)|<=2||W||_H||U||_H||V||_H, weak only equal triple, positive definite Hessian H, gradient |dF(U)|<=sqrt(theta)||U||_H, and closed epigraph in ambient manifold times R. Gauge |W| denotes Frobenius in normalized SPD tangent, not Hessian unless subscripted. All matrices here actual real or complex Hermitian, adjoints transpose/conjugate. The conjugation action on real Euclidean Hermitian matrix space preserves Frobenius metric and volume.

## 1. Ordinary convexity of the log-spectral domain and an invariant Euclidean barrier

Let K=log(D) in the Euclidean real vector space of symmetric/Hermitian matrices. Since D is conjugation-invariant, K={X:lambda(X) in Q}, where Q is its symmetric diagonal logarithmic spectrum set. Geodesic convexity applied to commuting diagonal SPD matrices gives ordinary convexity of Q: their geodesic in logs is the line segment. It is open, possibly in the trace-fixed affine hyperplane in determinant slice. For any X,Y in K, ordinary eigenvalue majorization (Ky Fan variational principle and total trace equality) gives lambda((1-t)X+tY) majorized by (1-t)lambda(X)+t lambda(Y). By the elementary characterization of majorization as membership in the convex hull of permutations, symmetric convex Q contains that spectrum. Thus K is ordinary convex and open in corresponding matrix space. If R<infinity, an affine line X+tZ in K requires Z°=0 (otherwise trace-free norm diverges), so it would be a scalar line corresponding to complete e^t P geodesic in D. By condition 1, K has no complete affine line and is a proper convex Euclidean domain. In a determinant-fixed slice it is bounded and proper.

Take the standard Euclidean universal barrier G0(X)=log vol((K-X)^polar) on that matrix space (use relative trace-zero shift and relative volume in determinant slice). It is smooth, positive Hessian, full Euclidean self-concordant, parameter <=m, and diverges at every finite boundary of K by the classical theorem above. K invariant under conjugations, those maps are linear Euclidean isometries, so polar volume and G0 are invariant. We do NOT invoke the then-new general spectral-lifting theorem to obtain SC of G0: its Euclidean SC is already guaranteed in the whole matrix domain. Analytic smoothness of G0 also follows from the polar-volume support integral: at an interior X gap h_K(v)-<v,X> has positive uniform lower on all finite-support unit directions, so local integration of reciprocal powers has uniformly convergent derivative expansions. Smoothness at repeated eigenvalues is inherent because G0 itself is a smooth matrix function, not assumed from singular eigenvector differentiations.

Put L=1+R, beta=L^-2, and
    G(X)=G0(X)+ (beta/2)||X°||_F²,   M=D²G.
G is still Euclidean fully 1-self-concordant (third derivative unchanged and Hessian increased), invariant, and the quadratic adds no boundary divergence cancellation. The gradient condition becomes
    |DG(Z)|<= (sqrt(m)+sqrt(beta)R) sqrt(M(Z,Z))
             <=(sqrt(m)+1)||Z||_M.                                  (1)
Also M(Z,Z)>=beta ||Z°||_F². This correction intentionally does not penalize the common log-eigenvalue trace, which may have unbounded range.

At diagonal X=D0=diag(d_i), write f(d)=G(diag d), denote scalar Hess norm ||u||_f on diagonal directions. For trace-fixed Q interpret f gradient components on trace-free space, defined up to common scalar; all differences below invariant. If d_i!=d_j set
    A_ij=(f_i-f_j)/(d_i-d_j).
By standard spectral Hessian formula (or directly second eigenvalue perturbation of X+tZ),
    M(Z,Z)=||diag Z||_f² + sum_(i!=j) A_ij |Z_ij|².                  (2)
A_ij extend continuously to repeated values; true G matrix Hess is smooth. Throughout A_ij>=beta, by convex G0 and shape quadratic; equivalently, use M>=beta on offdiag. Also ||v^o||_2<=L||v||_f. We may do calculations first at distinct eigenvalues, dense even in trace-fixed space; uniform final estimates then extend by smoothness of G and matrix log.

## 2. Two weighted slope inequalities using SC of the entire Euclidean matrix barrier

They are the only extra estimates needed. For every i!=j,
    ||e_i-e_j||_f <= (|d_i-d_j|+sqrt(2)L) A_ij <= C L A_ij.          (3)
Indeed assume d_i>d_j, gap Delta. Consider straight diagonal segment moving from d to the midpoint with swapped i,j coordinates, writing d-t(e_i-e_j), 0<=t<=Delta/2. Remains in convex symmetric Q. Directional derivative in direction e_i-e_j decreases to zero there by symmetry; initial value Delta A_ij. The 1D SC Hessian lower h(t)>=h(0)/(1+t sqrt(h(0)))², h(0)=||e_i-e_j||_f², gives
    Delta A_ij >= (Delta/2) h(0)/(1+(Delta/2)sqrt(h(0))).
Solve quadratic in sqrt(h(0)): <= Delta A_ij + sqrt(2 A_ij). Since A_ij>=L^-2 and Delta<=2R, (3) follows. This is the classical transposition-segment argument also seen in the new Peña--Sendov proof, derived here from our own Euclidean SC. Repeated gap by continuity.

For any THREE DISTINCT labels i,j,k,
    sqrt(A_ij) <= C L sqrt(A_ik A_kj).                               (4)
Proof direct from Euclidean matrix SC, not a recent preprint dependency. Invariance of G under unitary/orthogonal conjugation implies
    D³G([K,D0],U,V)+M([K,U],V)+M(U,[K,V])=0
for skew-Hermitian K by differentiating the invariant Hessian bilinear form at identity conjugation. Take K real skew with K_jk=1,K_kj=-1, take U=E_ij+E_ji, V=E_ik+E_ki (also allowed in complex Hermitian). Then [K,U]=-V, [K,V]=U, [K,D0]=(d_k-d_j)(E_jk+E_kj). From (2) and mixed SC of G:
    2|A_ik-A_ij| = |D³G([K,D0],U,V)|
                <=4 sqrt(2) |d_k-d_j| sqrt(A_ij A_ik A_kj).
If A_ij<=2 A_ik, its ratio sqrt(A_ij)/sqrt(A_ik A_kj)<=sqrt(2)L. Otherwise A_ij/2<|A_ij-A_ik| and cancellation yields ratio <=4sqrt(2)|d_k-d_j|<=C L. This proves (4), including repeated values by continuity. This elementary Hessian invariance proof uses an actual existing Euclidean MATRIX SC function; it is not an attempted proof of the arbitrary diagonal-to-Euclidean-matrix barrier conjecture, so not superseded by Peña--Sendov.

## 3. Exact Riemannian Hessian and parallel-frame derivative

Define F0(P)=G(log P). We seek SC after multiplying by a single constant. At P=e^D0 a normalized tangent U corresponds to actual tangent e^(D0/2) U e^(D0/2). Define scalar functions, with removable limits at zero,
    h(x)=(x/2)coth(x/2), h(0)=1,   s(x)=sqrt(h(x)).
On a Hermitian-matrix coordinate frame D define S_D=s(ad_D), ad_D U=[D,U], via functional calculus on complex matrix space (ad_D self-adjoint in Hilbert--Schmidt inner product). The even real functions map Hermitian matrices to Hermitian; diagonal entries fixed. At diagonal D, offdiag (S_D U)_ij=s(d_i-d_j) U_ij. Exact Hessian formula:
    H_F(U,U) = M_D(S_D U,S_D U).                                     (5)
For clarity differentiate eigenvalues along actual affine-invariant geodesic e^(D0/2)e^(tU)e^(D0/2). At t=0 lambda_i=e^d_i, lambda_i'=lambda_i U_ii, lambda_i''=lambda_i (U²)_ii+2 sum_(j!=i) lambda_i lambda_j |U_ij|²/(lambda_i-lambda_j). Thus log eigen derivative d_i'=U_ii and second d_i''=sum_(j!=i) coth((d_i-d_j)/2)|U_ij|². Chain rule on f gives (5) with h as displayed, including all factors of two (each unordered pair occurs twice in (2)). The gradient is df(diag U), hence by (1)
    |dF0(U)| <= (sqrt(m)+1)||U||_{H_F}.                              (6)
H_F positive definite by M and invertible S_D; formulas invariant under frame changes.

To compute covariant derivative along direction W use E(t)=e^(D0/2)e^(tW/2), P(t)=E(t)E(t)^*. The affine-invariant Levi-Civita connection makes U(t)=E(t) U E(t)^* parallel, as direct substitution into nabla_t U=dot U - (dot P P^-1 U+U P^-1 dot P)/2 verifies. Likewise V. In this normalized frame put D(t)=log(E(t)^* E(t))=log(e^(tW/2)e^D0 e^(tW/2)). This is the log of a matrix unitarily conjugate to P(t), and normalized-tangent coordinates in E frame are literal U,V. Formula (5) therefore evaluates H_F(U(t),V(t)) as M_{D(t)}(S_{D(t)}U,S_{D(t)}V). By first divided-difference matrix log formula,
    E_dir:=D'(0)=h(ad_D0) W,
since normalized derivative of Gram is (W e^D0+e^D0 W)/2. We use E_dir here for a matrix tangent, not the frame E(t). Thus the exact mixed third is
    T_F(W,U,V)
      =D³G(D0)[E_dir,S_D U,S_D V]
       +M_D(S'_D[E_dir]U,S_D V)
       +M_D(S_D U,S'_D[E_dir]V).                                    (7)
All three terms must be bounded in the H_F metric, not ordinary coordinate Hessian norm.

We will use the elementary scalar facts
    1<=h(x)<=1+|x|/2,   |h'|<=1/2,
    h(x-y)<=h(x)+h(y),
    |s[x,y]| sqrt(h(x-y))<=1/2,                                    (8)
where s[x,y] is divided difference, s'(x) when x=y. Indeed h'=(coth q-q csch²q)/2 for q=x/2>=0, numerator lies between 0 and 1 (use sinh q cosh q>=q and (1-e^-2q)/2<=q), and h>=max(1,|x|/2). Lipschitz bound gives subadditivity as written. Finally s[x,y]=h[x,y]/(sqrt h(x)+sqrt h(y)) and sqrt h(x-y)<=sqrt h(x)+sqrt h(y). In particular |s[x,y]|<=1/4. The refined last estimate prevents losing a needless additional factor sqrt(R) in the Hessian transport bound.

## 4. Weighted derivative lemma, including trace-zero diagonal cancellation

Claim, with absolute C:
    || S'_D[h(ad_D)W] U ||_M <= C L ||W||_{H_F} ||U||_{H_F}.         (9)
Proof in diagonal frame. Write x=d_i-d_j. For arbitrary Hermitian E_dir the standard divided-difference derivative of a scalar matrix function on self-adjoint operator ad_D, in its matrix-unit eigenbasis, gives Z=S'_D[E_dir]U with
    Z_ij = sum_k s[x,d_k-d_j] E_dir,ik U_kj
           - sum_k s[x,d_i-d_k] U_ik E_dir,kj.                      (10)
This follows from D(ad_D)[E_dir]=ad_E_dir and applying the first divided difference between input/output matrix-unit eigenvalues. All s real analytic on real line (h positive), so formula valid also for repeated differences. Here E_dir,ik=h(d_i-d_k) W_ik exactly. Use weights B_ij=sqrt(h(d_i-d_j) A_ij) on distinct labels. By (5), offdiag Frobenius of B*W, B*U (Hadamard entrywise product) bounded by respective H_F norms; diagonals measured in ||.||_f. We bound output in M metric whose offdiag weights are sqrt(Aij).

For distinct i,j,k, multiply first summand by sqrt(Aij). From (4),
    sqrt(Aij) |s[x,d_k-d_j]| h(d_i-d_k) |W_ik U_kj|
       <= C L ( B_ik |W_ik|)( B_kj |U_kj|)
             * |s[x,d_k-d_j]| sqrt(h(d_i-d_k))/sqrt(h(d_k-d_j))
       <= C L ( B_ik |W_ik|)( B_kj |U_kj|),
using x-(d_k-d_j)=d_i-d_k and (8), h>=1. The second summand uses x-(d_i-d_k)=d_k-d_j and same estimate with roles swapped. Hence the distinct-index portion is bounded entrywise by C L sum of two ordinary products of nonnegative weighted absolute matrices with zero diagonals, in Frobenius norm. Frobenius submultiplicativity bounds its norm by C L product of H_F norms; no dimension loss.

For i!=j, the k=i,j portions combine exactly into
    s'(x)(W_ii-W_jj) U_ij + s[x,0](U_jj-U_ii) h(x) W_ij.
Do NOT bound the diagonal entries separately, since raw trace direction can have arbitrarily small Hessian on an unbounded determinant range. Differences obey |W_ii-W_jj|<=sqrt(2)L||diag W||_f by trace-free quadratic, similarly U. The first weighted term needs |s'|/sqrt(h)<=1/4; second needs |s[x,0]|sqrt(h(x))<=1/2 (8). Each whole offdiag portion thus bounded by C L product norms.

For i=j, evenness of s gives s[0,-x]=-s[0,x]. The output diagonal is consequently a sum over unordered pairs i<k of
    2 s[0,d_k-d_i] h(d_k-d_i) Re(W_ik conjugate(U_ik)) (e_i-e_k).
This is an exact cancellation of the common trace component, also for complex Hermitian. By (3) and |s[1]|<=1/4, the f-norm of this sum is bounded by
    C L sum_(i<k) h(d_k-d_i) A_ik |W_ik||U_ik|
    <= C L ||W||_{H_F}||U||_{H_F}
by Cauchy. Combine diagonal norm and offdiag weighted Frobenius to obtain (9). In particular no need a lower bound for Hessian in trace direction, any separate eigenvector gap, or upper bound for Euclidean Hessian near boundary. The argument is dimension independent at this stage. This weighted operator derivative bound is the main new metric transfer.

Return to (7). By h<=1+R=L, ||E_dir||_M <=sqrt(L)||W||_{H_F}. The first term by Euclidean mixed SC of G thus bounded by 2sqrt(L)||W||||U||||V|| in H_F. Other two terms by (9) and exact ||S_D U||_M=||U||_{H_F}, giving
    |T_F(W,U,V)| <= C L ||W||_{H_F}||U||_{H_F}||V||_{H_F}.           (11)
This is FULL SC up to absolute times shape radius L=1+R, not dependence on raw scalar log spread.

Let lambda=max(1,C² L²/4), set F=lambda F0. Scaling yields full 1-self-concordance, and (6) yields theta=lambda (sqrt(m)+1)²<=C' m (1+R)². Smooth positive Hessian from (5). As P approaches any finite boundary in SPD, log P approaches boundary of K, G0 diverges there and trace-free quadratic bounded on shape. Closed epigraph holds. This proves 1=>2 and completes classification with companion necessity. The bound also applies to bounded invariant domains that are arbitrarily thin or nonsmooth at boundary; it is an existence theorem via Euclidean universal barrier, not a uniform finite-time representation of arbitrary convex-set oracle.

## 5. Exact controls

The exact checker verifies Euclidean mixed commutator/invariance algebra on literal real and complex rational matrices and independently chosen symmetric spectral polynomials (C³ G), finite weighted product slope implications, the divided-difference derivative formula for actual even polynomials with mixed normalized tangent Gram log jets, the opposite-pair diagonal cancellation on explicit even polynomials, and the optimized scalar bound (8) on certified rational hyperbolic-exponential points. These complement the analytic universal-barrier theorem and above estimates; no finite numerical data used as proof of all barrier functions. No numerical timings or new ordinary matrix multiplication exponent.

