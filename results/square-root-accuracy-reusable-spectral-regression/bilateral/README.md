# Two-sided spectral reduced-rank regression at the ordinary low-rank approximation cost

December 28, 2026. **Theorem.** For arbitrary explicitly sparse real or complex matrices A (n-by-c), B (n-by-d), and C (e-by-d), let OPT=min_{rank X<=k}||AXC-B||_2. For 0<epsilon<1/2 there is a randomized exact-real arithmetic algorithm, including arbitrary rank deficiency, spectral ties, and exact OPT=0, returning actual coefficient factors X=L R of rank at most k attaining (1+epsilon)OPT with high probability. Its cost is

    soft-O((nnz(A)+nnz(B)+nnz(C)+n+d+c+e+c²+e²) k/sqrt(epsilon)
          +(n+d+c+e)k²/epsilon + c^omega + e^omega).

The tilde hides polylogs in dimensions, 1/epsilon, failure probability and max(2,||B||_F/OPT) when OPT>0. As usual, k=0 is trivial, and a requested rank beyond min(n,d,c,e) can be clipped. The only accuracy-sensitive large computations are ONE ordinary (unweighted) spectral low-rank approximation of B, spectral norm estimation, and TWO sequential banks of <=k positive solves, each with condition O(1/epsilon). Crucially, NO solve occurs inside another solve or inside a weighted low-rank Krylov iteration; no dense tall projector, weighted SVD, or ill-conditioned singular basis is needed. This matches the usual leading square-root accuracy cost of ordinary spectral LRA, extending the one-sided improvement (audited [one-sided proof](../one-sided/README.md)). The factorized output contains physical left and right coefficient maps. The claim is arithmetic complexity, not a native floating-point speed or new ordinary MM exponent, nor a new LRA/linear solving algorithm.

**Prior gate, Dec28 2026.** The exact optimal value and rank-feasibility theorem are OLD: [Sou–Rantzer 2012, primary paper](https://lucris.lub.lu.se/ws/portalfiles/portal/2260898/2293516.pdf), Proposition 3.1, 3.2 and Theorem 3.1, give feasible rank via the ordinary singular-value count and an exact transformed SVD solution. Related [Minimum Rank Solutions to the Matrix Approximation Problems in the Spectral Norm](https://doi.org/10.1137/110851134) handles exact optimal-boundary solutions. [Generalized Matrix Nearness Problems](https://doi.org/10.1137/22M1526034) studies generalized rank and other constraints with dense decompositions, not this sparse square-root accuracy compiler. The strong one-sided comparison is [Kacham–Woodruff COLT21](https://proceedings.mlr.press/v134/kacham21a/kacham21a.pdf), §1.1, §3 and §4, plus Kacham's [CMU 2024 thesis](https://csd.cmu.edu/sites/default/files/phd-thesis/CMU-CS-24-131.pdf), §6.1.1. The thesis explicitly isolates the extra factor 1/epsilon over ordinary spectral LRA/linear solving; the paper's leading sparse costs are nnz(B)k/epsilon and (nnz(A)+c²)k/epsilon^1.5. We improve those in the one-sided specialization and give the same leading dependence for arbitrary bilateral constraints. The classical optimum formula, Schur complements, standard sparse least-squares sketch preconditioning, Musco–Musco ordinary block Krylov [1504.05477](https://arxiv.org/abs/1504.05477), and Chebyshev positive solves are credited primitives. Direct current arXiv/GitHub/2025–26 searches for generalized spectral rank-constrained approximation and improved operator-norm regression found no equal-scope faster general sparse bilateral result. In particular Turri–Kostic–Novelli–Pontil [2026 randomized reduced rank operator regression](https://doi.org/10.1137/24M1632097) concerns regularized empirical risk (Hilbert–Schmidt), not spectral norm approximation of an arbitrary B. No firstness claim for the old optimum/rank formula. The new mechanism is the **unweighted harmonic subspace transfer and rank-stable physical decoder** below, avoiding a weighted SVD or nested solves. No stronger lower-bound or PCA/ordinary spectral LRA claim.

## 1. Harmonic subspace transfer: an exact algebraic reduction to two positive solves

Use normalized B with requested error bound 1 for the moment. Let L=col A on the left physical space and R=col C* on the right, with orthogonal projectors P_L,P_R. In the direct sum physical space embed L,R orthogonally and let T=(L+R)^perp, O=L^perp=R+T, V=R^perp=L+T. All complements and embeddings hereafter are in this direct sum. Define the actual Hermitian dilation K=I−H with H=[0,B;B*,0]. Norm error <=1 for a physical correction Y with col Y⊂L, col Y*⊂R is precisely K+[0,Y;Y*,0]>=0. Each such rank<=k physical Y is also AXC with rank X<=k (apply left and right pseudoinverses conceptually; an efficient actual coefficient construction follows).

Assume for some 0<g<1 that both forbidden norms ||(I−P_L)B|| and ||B(I−P_R)|| are <=1−g, and that an ordinary orthonormal right bank E of <=k columns satisfies ||B(I−EE*)||<=1. Let E'=(0,E), embedded in O. Then K is positive on (E')^perp as a quadratic form: any (u,w) there has w⊥E, and 2 Re u*Bw <= ||u||²+||w||². The restrictions K_OO and K_VV lie in [g I,2 I], because their cross off-diagonal blocks are just the two forbidden maps. K_TT, as a principal restriction of both, obeys the same bounds. Empty restrictions use the unique empty blocks and inverses.

Eliminate T by its positive Schur complement. In L+R the remaining Hermitian block has the form

    G = [G_L, Z; Z*, G_R] = K_SS − K_ST K_TT^-1 K_TS, S=L+R.

G_L,G_R are positive with g I<=G_L,G_R<=I, using the respective positive restrictions K_VV,K_OO: each is a Schur complement, bounded below by min energy of the corresponding restriction, and above by its original identity diagonal. These are conceptual analysis blocks: the algorithm does not form any dense G.

For y in L, put v(y)=(y,−K_OO^-1 K_OL y), the unique K-harmonic extension into O. Successively eliminating T then R, or directly completing the square over O, gives

    v(y)*K v(y) = y*(G_L−Z G_R^-1 Z*) y.

Its E' overlap is F*y where

    F = − K_LO K_OO^-1 E'.                                      (1)

Thus G_L−Z G_R^-1 Z* is nonnegative on F^perp. If Q_F is ANY orthonormal bank in L containing col F, set

    X_L=G_L^-1 Q_F,  M=Q_F*X_L,
    N=Z*X_L,       Y = −Q_F M^-1 N*.                            (2)

(The letter X_L in this internal formula is a physical short bank, NOT the output regression coefficient X.) M is in [I,g^-1 I], independently of the conditioning or rank of F. Let P project onto col(G_L^-1/2 Q_F) and L0=G_L^-1/2 Z G_R^-1/2. For a unit x⊥P, y=G_L^-1/2 x is perpendicular to F. The harmonic inequality gives x*L0 L0*x<=1. Hence ||(I−P)L0||<=1. By (2), G_L^-1/2(Z+Y)G_R^-1/2=(I−P)L0. The whole corrected G is positive, and completing the square with K_TT proves K+H(Y)>=0. Taking Q_F to span F, rank Y<=k. This is NOT a weighted SVD, and E may be an arbitrary admissible ordinary approximate bank. As a byproduct it recovers the classical optimum formula for unnormalized B,

    OPT=max(||(I−P_L)B||, ||B(I−P_R)||, sigma_(k+1)(B)),            (3)

by applying (1)–(2) at every beta strictly above this maximum with top ordinary E. The lower bound is immediate from range constraints and rank; the infimum is attained because physical rank-constrained corrections form a closed subset of finite-dimensional space and a bounded residual bounds their norm. Every physical feasible rank Y has a coefficient X of no greater rank. Equation (3) is the credited Sou–Rantzer result, not a novelty claim.

## 2. Robust transfer with no smallest singular value and no nested solve

Still normalized, let K0=max(1,||B||_F). For ANY orthonormal Q_F in L (including zero columns) put h=||(I−Q_F Q_F*)F||<=1 and define (2) using this Q_F. For unit x⊥P, y=G_L^-1/2 x has norm <=g^-1/2, Q_F*y=0, hence ||E'^*v(y)||<=h/sqrt(g). Also ||v(y)||<=(1+K0/g)||y||<=2K0/g^(3/2), because ||K_OL||<=K0. On splitting v=v0+E'E'^*v with v0⊥E', use K nonnegative on v0 and ||K||<=2K0 to obtain

    v*K v >= −2||K|| ||v|| ||E'^*v|| − ||K|| ||E'^*v||²
           >= −20 K0² h/g².                                     (4)

The first (slightly loose) inequality also follows by expanding v0=v−E'E'^*v. So ||(I−P)L0||²<=1+20K0² h/g². Let theta=20K0² h/g². The corrected normalized off-diagonal is bounded by sqrt(1+theta)<=1+theta; thus corrected G>=−theta I, since diag(G_L,G_R)<=I and the normalized block has unit diagonal. Completing the square over T gives K+H(Y)>=−theta I in the FULL physical space: the extra negative energy is only −theta||v_S||², bounded below by −theta||v||², no condition amplification. Since K+H(Y)=I−H(B−Y), this implies the literal error ||B−Y||<=1+theta. Any approximate bank Fhat physically in L can use exact QR of its range (rank<=k), giving h<=||Fhat−F||, or drop a small singular tail and add its norm. No relative accuracy or F pseudoinverse condition is required for correctness.

More important: the two banks of SPD solves can be computed without any inner Schur solve. First solve the K_OO system for E' to obtain (1). After obtaining Q_F, perform just ONE bank of solves of K_VV, with RHS Q_F extended by zero into T. Write U=K_VV^-1 Q_F=(X_L,−K_TT^-1 K_TL X_L) in V=L+T. Then exactly

    X_L=P_L U,   M=Q_F* U,   N=P_R K U.                           (5)

Indeed the first block equation gives G_L X_L=Q_F, and the R readout is Z*X_L. U is physically extended by zero on the omitted R. Thus both diagonal-score and off-diagonal readout come from the same positive solve, with no explicit G or weighted inverse root. Equation (5) is a direct identity, not an instruction to invert G_L using an approximate K_TT inverse in a Krylov loop.

## 3. Sparse fixed positive actions, actual coefficients, positive and zero branches

For each of A,C* independently use a standard constant-distortion oblivious subspace embedding (Clarkson–Woodruff 1207.6365, Nelson–Nguyen OSNAP 1211.1002) with soft-O(c) or soft-O(e) rows and polylog sparsity. Reveal an actual independent column subset of each input in the injective sketch, then build its small preconditioner (as in COLT21) so A0 R_A^-1 and C0* R_C^-1 each have Gram in [1/2,2]. The same simple polynomial projector surrogate works on either side: given Z0=T0 S0^-1 with preconditioned Gram in [1/2,2], let

    P_rho= Z0 [(1/4) sum_{j=0}^{J-1}(I−Z0*Z0/4)^j] Z0*,
    (7/8)^J<=rho.

Then exactly 0<=P_rho<=P, P P_rho=P_rho, and ||P−P_rho||<=rho. P_rho has actual physical range in the appropriate allowable side and actual retained coefficient bank via S0^-1 times the small series, with no dense projector formed. It costs per action soft-O(nnz(A)+c²+n+c), resp. nnz(C)+e²+d+e. Setup soft-O(nnz(A)+nnz(C)+c^omega+e^omega). For complex, a real OSE on the real span of real and imaginary parts of the input columns is an OSE in the complex norm on their complex span, of dimension at most twice the indicated real size. All rank tests and small orthogonalization are exact arithmetic. Rank-zero allowable spaces or requested rank zero give trivial solution. One may clip k by the actual allowable ranks as well as ambient dimensions.

Zero OPT is decided without an accuracy search. Unless B=0, form B Omega for k+1 Gaussian probe columns (full right dimension if smaller). Almost surely it has rank min(rank B,k+1). If <=k, form exact basis Y_B and right coefficient bank Z_B with B=Y_B Z_B, so row B=row Z_B. Solve A U_B=Y_B and C* V_B=Z_B* in their same small injective sketches and test literal actual equations. If both succeed, output X=U_B V_B*, with zero padding to original coefficient indices, rank<=k, and exactly AXC=B. If either fails, the rank event and actual test imply positive OPT. Rank B>k is also positive by (3). These operations cost at most O(k(nnz(A)+nnz(B)+nnz(C))+(n+d+c+e)k²) plus small setup and polylogs.

For positive OPT choose delta=epsilon/200. Obtain the ordinary orthonormal right spectral LRA bank E with residual r_E=||B(I−EE*)||<=(1+delta)sigma_(k+1) by ordinary Musco–Musco block Krylov, using actual B only. If rank B<=k we already have its exact row bank, use it. Standard randomized extremal singular-norm lower Ritz estimates, scaled upward, give estimates rhat_E, dhat_L(rho), dhat_R(rho) in [true norm,(1+delta)true norm] using soft-O(delta^-1/2) actual products with each operator and its true adjoint. Here the two residuals are (I−P_L,rho) B and B (I−P_R,rho), with spectral norms dominating the exact forbidden norms by orthogonality (left or adjoint applied to right). A Gaussian probe detects the exact zero case almost surely. These are standard norm/Krylov primitives. Let M_B=||B||_F, and for rho=1/2,1/4,... stop as soon as rho M_B<=delta b0 where b0 is the max of the three upper estimates. On simultaneous good events, by (3)

    OPT<=b0<=(1+delta)[(1+delta)OPT+rho M_B]<=(1+5delta)OPT.

There are O(log(max(2,M_B/OPT)/delta)) trials on this event; use fresh randomized estimates with summable per-trial failure budgets O(0.01/(j+1)^2) to ensure a high-probability bound even with adaptive stopping. Set beta=(1+4delta)b0<=(1+10delta)OPT. From now on normalize B by beta, put g=delta and K0=max(1,M_B/beta). The forbidden norms and regular residual are <=1/(1+4g)<=1−g, so §1–2 hold with strict margin. This step uses estimates on explicitly fixed linear actions, not an exact projector or exact B tail norm for free.

For either restriction O or V let R0 denote its true direct-sum orthoprojector, one block I and the other I−P_L or I−P_R. Define the fixed padded matrix

    M_0 = I−R0 H R0,

whose restriction is the corresponding K block and whose remaining orthogonal space has identity action. It is in [g,2]. Approximate R0 by the selfadjoint contraction R_rho obtained replacing the one P by its polynomial surrogate; it need not be a projector. Define the actual fixed M_rho=I−R_rho H R_rho, so ||M_rho−M_0||<=2K0 rho. When rho<=g/(4K0), M_rho lies in [g/2,3], and inverse difference satisfies

    ||M_rho^-1−M_0^-1|| <= 4 K0 rho/g².                          (6)

Choose a new tolerance s=g³/(1000 K0²), rho=g² s/(100 K0²) (this rho is independent of the earlier norm search). Every actual solve bank with <=k orthonormal RHS columns, via Chebyshev residual polynomial on [g/2,3], computes Uhat within Frobenius error s/(100 K0) of M_rho^-1 RHS by using per-column accuracy s/(100 K0 sqrt(k)). Equation (6) then gives operator error at most s/(10 K0) from M_0^-1 RHS. The solve uses soft-O(g^-1/2) applications per column, with logarithms in K0,k,accuracy, and all actions use the same fixed M_rho during that solve; no preconditioner change or adaptive inexact-matvec assumption. Both RHS banks lie physically in the intended restriction, so M_0^-1 RHS is the correct zero-extended solution.

First compute Uhat for M_O with RHS E'. Set Fhat=−P_L,rho K Uhat (taking just the actual left component output), retaining its physical coefficient bank. The exact target is (1); ||K||<=2K0 and exact inverse norm<=1/g. Consequently

    ||Fhat−F|| <= 2K0 [s/(10K0)] + rho*2K0/g <= s/2.

Take any exact orthonormal basis Q_F of its actual range (rank<=k), simultaneously retaining L_F with A L_F=Q_F via the known Fhat coefficient bank and the applied column basis conversion. If empty, return zero (the same robust bound proves its error). No full rank or smallest singular value assumption. Next solve M_V with RHS Q_F embedded in L. Compute actual Mhat=Herm(Q_F* Uhat) and right bank Nhat=P_R,rho K Uhat with actual coefficients R_F such that C* R_F=Nhat. Again ||Nhat−N||<=s/2 and ||Mhat−M||<=s/(10K0). Since M>=I, Mhat>=I/2 and ||Mhat^-1−M^-1||<=2s/(10K0); ||N||<=2K0/g. Thus the literal physical correction Yhat=−Q_F Mhat^-1 Nhat* satisfies

    ||Yhat−Y|| <= s+ 2s/(10K0) * 2K0/g <= 2s/g.

Return the factors X=−beta L_F Mhat^-1 R_F*, with actual rank<=k and AXC=beta Yhat. Section 2 yields theta<=20K0² s/g²=g/50, and normalized residual ||B−Yhat||<=1+theta+2s/g<1+g. Unnormalizing and using beta<=(1+10g)OPT gives (1+epsilon)OPT. All required physical subspaces are enforced by the literal positive projector surrogates, including rank-deficient cases. Only the small Gram inverse after an exact basis choice is used, never a relative inverse of F. The factorization may be ill-conditioned in coefficient space because A,C can be; this theorem does not claim uniform bit/forward coefficient conditioning.

Norm estimates, ordinary B block Krylov and the two sequential positive solve banks each use soft-O(k/sqrt(epsilon)) large explicit actions. Each action costs soft-O(nnz(A)+nnz(B)+nnz(C)+n+d+c+e+c²+e²). Orthogonalization, coefficient-bank conversion, actual product readouts and the ordinary LRA's Krylov-basis overhead cost soft-O((n+d+c+e)k²/epsilon). Add sparse sketch setup as described. All runtime bounds hold on the same good event; no expectation over unconstrained bad runs is assumed. The rank test and actual output factors are part of the bound. This completes the bilateral reduction. It is independent of the old dense exact weighted truncation and uses the ordinary spectral LRA algorithm without feedback from weighted solves.

## Exact support

An independent exact rational/Gaussian-rational fixture exercises actual oblique allowable subspaces, ordinary admissible non-eigenvector E banks, Schur block and harmonic identities, exact and imperfect transfer banks, both direct solve formulas and actual physical coefficient products. The finite checks support the algebra, not the randomized primitive or native implementation speeds.
