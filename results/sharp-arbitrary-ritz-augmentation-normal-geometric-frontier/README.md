# Sharp stability and sharp obstructions for arbitrary enlargement of approximate invariant subspaces

**Theorem (December 28, 2026).** This resolves the deterministic arbitrary-enlargement question in Amsel et al., [Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop, arXiv:2602.05394v3, Problem 3.4](https://arxiv.org/html/2602.05394v3#S3.SS3). With a completely arbitrary r-dimensional augmentation, the eigenvalues of a diagonalizable target restriction can be matched to distinct Ritz values with angle exponent 1/(r+1), improved to 2/(r+1) for a reducing target; both exponents are unimprovable even if the whole input has a constant eigenvector condition number and fixed target spectral gap. For a normal matrix, the complete geometric stability law for an isolated target eigenvalue of any multiplicity is much sharper: with fixed compact complementary spectral set E not containing the target λ, the optimal worst-case distance of the d-th closest Ritz value scales as follows (constants depend on E,λ, never d,r,angle).

| Geometry of λ relative to conv E | r≥1 |
|---|---|
| outside conv E | Θ(angle²) |
| inside a collinear conv E | Θ(angle) |
| boundary of a full-dimensional conv E | Θ(min(1,(r+1)angle)) |
| interior of a full-dimensional conv E | Θ(angle^(2/(r+1))) |

Here angle is its sine, in [0,1/2], and distances have the physical scale of E. With no augmentation (r=0), all normal cases have the quadratic law. Thus exponentially accurate eigenvectors may still produce no accurate ordinary Ritz value anywhere in a growing arbitrary augmented search space, even with perfectly normal input and a uniform spectral gap. Conversely polynomially accurate subspace angles suffice on the boundary and quadratic error is retained outside the complementary convex hull. Repeated target eigenvalues are counted with algebraic multiplicity, not merely set distance. All statements are exact arithmetic.

**Direct prior gate.** The August 2026 v3 workshop explicitly retains Problem 3.4; its update to the neighboring random-start Problem 3.5 credits Peng's diagonalizable obstruction, not deterministic arbitrary enlargement. The workshop cites Beattie–Embree–Rossi 2004 restarted Krylov convergence and Saad's classical Arnoldi analysis; these do not supply this arbitrary-augmentation sharp geometry frontier. Jia–Liu, [arXiv:2612.34678v1](https://arxiv.org/abs/2612.34678), Dec22 2026, addresses convergence for nonlinear eigenproblem invariant pairs, a different setting. Hermitian same-dimension squared-angle bounds of Argentati–Knyazev–Paige–Panayotov [math/0610498](https://arxiv.org/abs/math/0610498) and Knyazev–Argentati [math/0701784](https://arxiv.org/abs/math/0701784) and classical Bauer–Fike and Schur resolvent perturbation estimates are credited. Current targeted arXiv and GitHub searches for Problem 3.4, arbitrary augmentation, nonnormal invariant-subspace Ritz perturbation and sharp quantitative exponents find no equal-scope answer; the current OpenTorus workshop dossier lists it as open. We do not claim a solution to neighboring Problem 3.5, arbitrary rightmost eigenvalue queries, or a gap-free fast restarted eigensolver. The new mechanism is the explicit sharp dependence on the number of arbitrary extra directions and the complete normal convex-geometric phase law, including a finite normal dilation of a highly nonnormal physical compression. The elementary normal dilation below is standard positive-operator measurement dilation, not claimed novel.

## 1. Physical block reduction and all-target matching

Let V be a d-dimensional invariant subspace of A, U an orthonormal basis, and B=U*AU. Let Q span the actual enlarged trial space of dimension m=d+r, containing an approximate V of angle sine at most s. Then ||(I−QQ*)U||≤s. Assume 0≤s≤1/2 and M=||A||>0 (the zero case is trivial). Let W be an orthonormal basis of Q∩V^⊥, exactly r columns since Q*U has rank d. Principal angles give a basis X of the remaining d columns in Q, aligned to U, so X=UC+Z, C=(U*QQ*U)^(1/2), 0≤C≤I, ||I−C||≤s², U*Z=W*Z=0, ||Z||≤s. Explicitly X=QQ*U C^(-1). Physical trial compression in the basis [X W] is

    H = [ B+E0    F ]
        [ G       D ],   D=W*AW.

Invariance gives Z*AU=W*AU=0. Thus

    E0=CBC−B+C U*AZ+Z*AZ,
    F=C U*AW+Z*AW,    G=W*AZ.

Consequently ||E0||≤4Ms, ||F||≤M, ||G||≤Ms. If V is reducing then U*A Z=U*AW=0, so ||E0||≤3Ms², ||F||,||G||≤Ms. Put ξ=s in the invariant case and ξ=s² in the reducing case. In either case ||E0||≤4Mξ and ||F||||G||≤M²ξ.

Suppose B is diagonalizable with a diagonalizer of condition K≥1. Let H_t=[B+tE0,F; tG,D], t∈[0,1]. Its spectrum at t=0 is the disjoint multiset concatenation σ(B),σ(D), and at t=1 is the actual Ritz spectrum. Each diagonal block has norm ≤M (convexity), both off-diagonal blocks ≤M, hence ||H_t||≤2M. For |z|≤2M and z outside all disks of radius h around σ(B) and σ(D), the determinant/cofactor singular-value estimate gives

    ||(zI−B)^−1||≤K/h,
    ||(zI−D)^−1||≤(3M)^(r−1)/h^r   (r≥1).

Indeed the largest r−1 singular values of zI−D are ≤3M, and the product of all is |det(zI−D)|≥h^r. Schur complementation therefore excludes every such z from σ(H_t) if K[4Mξ+M²ξ(3M)^(r−1)/h^r]<h. Choose

    h=8M(Kξ)^(1/(r+1)).

If h≥M use the trivial distance≤2M; otherwise the first term divided by h is at most 1/2 and the second is 3^(r−1)/8^(r+1). For r=0 simply omit the Schur term. Strict inequalities hold on disk boundaries, so by continuity of roots every connected component of the union of closed h-disks retains its algebraic eigenvalue count throughout the homotopy. The diameter of a component with at most m disk centers is at most 2mh. Arbitrarily match all m starting labels to final Ritz values within their component and retain the d target labels. Therefore there exists a genuine injective matching with maximum error

    ≤ min(2M,16m M(Kξ)^(1/(r+1))).

This holds without a condition on augmentation D, its gap, or its eigenvector condition. It gives simultaneous convergence for any fixed d,r as s→0 and quantitative convergence for variable d,r.

For an isolated repeated target B=λI_d, a much stronger bound has no m factor (and no K). Translate λ to zero and now take M=||A−λI||. For r≥1 choose R=16M ξ^(1/(r+1)); if 2R≥M the trivial bound M suffices. Otherwise there is ρ∈[R,2R] such that

    ∏_{j=1}^r |ρ−|μ_j|| ≥ 2(R/4)^r,   μ_j∈σ(D).

This is the classical monic Chebyshev minimax bound on an interval of length R applied to the real monic polynomial ∏(x−|μ_j|). For every |z|=ρ, the reverse triangle inequality gives |det(z−D)|≥(R/4)^r. The Schur correction now has norm at most

    4Mξ + M²ξ(3M)^(r−1)(4/R)^r < R.

(The first divided by R is ≤1/4, the second ≤(12/16)^r/48.) The contour never crosses σ(H_t), so at least d Ritz values have modulus≤2R. For r=0 the bound 4Mξ follows directly. Thus in the repeated target case the upper bound is min(M,32M ξ^(1/(r+1))) independently of d. Zero angle is exact by block triangularity.

## 2. Optimal exponents even at perfect original conditioning and fixed gap

For r≥1 take A=0⊕P, where P is the cyclic permutation on r+1 coordinates w_1,…,w_r,z with w_i→w_(i+1), w_r→z, z→w_1. It is normal, target λ=0 simple, gap 1, norm 1. Take X=c e_0+s z, c=sqrt(1−s²), and trial [X,w_1,…,w_r]. Its actual compression is a weighted one-cycle with successive edges s,1,…,1,s. Hence its characteristic polynomial is x^(r+1)−s² and EVERY Ritz label has modulus s^(2/(r+1)). No arbitrary augmentation bound can improve the exponent, and choosing s=2^(-(r+1)) leaves every Ritz label at modulus 1/4. The r=0 witness is 0⊕1 with the same mix, giving Ritz s².

For general invariant (not reducing) targets use A=[0,b;0,P], with b supported on w_r and entry 1/2. This A is similar to 0⊕P via T=[1,bP^−1;0,I]; ||T||,||T^−1||≤3/2 and κ≤9/4, ||A||≤3/2, same gap 1. In the actual compression the last edge becomes s+c/2 while the first remains s; characteristic polynomial x^(r+1)−s(s+c/2), so for s≤1/2 every Ritz modulus is bounded below by (s/4)^(1/(r+1)). For r=0 take A=[[0,1/2],[0,1]], Ritz cs/2+s². Extra d−1 exact target directions can be adjoined to all witnesses: the d-th closest Ritz value still has the stated lower bound. If desired further complementary coordinates can be padded to satisfy r<n−d strictly without changing the construction.

These examples show the qualitative limit of the restarted-Arnoldi heuristic across arbitrary augmentations: a fixed original separation and global diagonalizability alone cannot prevent exponential angle requirements in r. They are actual orthogonal trial compressions, not ad hoc perturbed Jordan blocks.

## 3. Exact geometric normal law for an isolated target

Fix compact nonempty E⊂C and λ∉E. Translate λ to 0 and M=max_{e∈E}|e|>0. Consider all normal inputs with isolated eigenvalue 0 of multiplicity d and every other eigenvalue in E. Define the worst error as the supremum of the d-th smallest modulus of the actual m=d+r Ritz multiset, over all such finite matrices and trials containing an approximate target of angle sine at most s. Constants below may depend on E, not d,r or s. Normality makes the eigen-subspace reducing. Section 1 gives the universal repeated-target upper min(M,32M s^(2/(r+1))). For r=0 the compression is O(Ms²), and a mix with any complementary eigenvector gives a matching lower.

**Exterior.** If dist(0,conv E)=g>0 then W(D)⊂conv E, so ||(z−D)^−1||≤1/(g−|z|) for |z|<g. The Schur correction on |z|=ρ≤g/2 is bounded by (3M+2M²/g)s². Choose ρ=2(3M+2M²/g)s² if this is ≤g/2, and use the trivial bound M for larger s. Root count gives d Ritz labels of modulus O_E(s²) with no r dependence. Mixing one target with one complementary eigenvector and taking the remaining augmentation as orthogonal complementary eigenvectors realizes the lower c_E s².

**Collinear convex hull containing 0.** Rotate the line to the real axis. The entire normal matrix, after rotation, is Hermitian. Its trial compression differs from diag(0_d,D) by norm≤3Ms²+Ms=O(Ms). Weyl's theorem gives the injective matching for d target zeros, hence the upper O_E(s). Since 0∉E, there are a<0<b in E. Choose a real unit w in their two eigenvectors with w*Aw=0, and a unit z orthogonal to w in that plane. Then |w*Az|=sqrt(−ab)>0. Mixing one target with z and augmenting with w gives a two-by-two compression [s² z*Az,s z*Aw; s w*Az,0]. Its determinant is −s²(−ab) and trace O(s²). Both moduli are Ω_E(s). Pad all other directions by exact target and complementary eigenvectors. This is the lower for r≥1.

**Full-dimensional boundary.** Rotate the supporting line of conv E through 0 so Re e≥0 for every e∈E. The actual H is accretive. The target block trial X of §1 has ||HX_coordinate||≤Ms: indeed A U=0, so A X=A Z. Suppose fewer than d eigenvalues of H have modulus≤ρ. Select an invariant subspace F0 of dimension r+1 associated only with far eigenvalues (ordered Schur form, with multiplicity). Its orthogonal restriction L is accretive and invertible, and L^−1 is accretive because Re L^−1=L^{−*}(Re L)L^−1. In any unitary Schur triangular form T of L^−1, positive semidefiniteness of Re T gives |T_ij|≤2 sqrt(Re T_ii Re T_jj) for i<j. Diagonals have modulus<1/ρ, hence ||L^−1||≤||T||_F≤2(r+1)/ρ. F0 intersects the d-dimensional trial target block nontrivially by dimension count. On a unit vector in the intersection, ||H v||≤Ms yet ||H v||≥ρ/(2(r+1)). Contradiction for ρ>2(r+1)Ms. The upper is min(M,2(r+1)Ms), without a d factor.

Here is a matching lower which does not postulate arbitrary nonnormal perturbations. Since E is compact, 0 lies inside the supporting face segment joining two distinct E labels on the imaginary axis (otherwise the extreme point 0 itself belongs to E). There is a third E label with strictly positive real part. Their triangle contains {Re z≥0,|z|≤a_E} for some a_E>0. Every accretive matrix C of norm≤a_E is thus an orthogonal compression of a normal matrix with spectrum among those three labels: let l_i be the real affine barycentric coordinate functions on the triangle and put P_i=l_i(Re C,Im C) using linear substitution. Since W(C) is in the triangle, all P_i≥0, ΣP_i=I and Σe_iP_i=C. The isometry Jv=(P_1^½v,P_2^½v,P_3^½v) into the direct sum realizes C=J*diag(e_i I)J. This is the positive-operator dilation, with finite ambient dimension ≤3 dim C.

Put N=r+1≥2. Let v be the positive vector v_i=i(N+1−i), i=1,…,N, with v_0=v_(N+1)=0. Define an upper bidiagonal matrix B_N with diagonal b_i=(v_(i−1)+v_(i+1))/(2v_i)=1−1/v_i≥1/2 and superdiagonal −1. Its norm≤2, all eigenvalues b_i∈[1/2,1], and Re B_N≥0 with kernel v, by the exact quadratic identity

    x*(Re B_N)x = (1/2) Σ_{i=1}^{N−1} v_i v_(i+1) |x_i/v_i−x_(i+1)/v_(i+1)|².

Also B_N v=(v_(i−1)−v_(i+1))/2 at each coordinate, of magnitude≤N. Its Euclidean norm divided by ||v|| is ≤C0/N with an absolute constant, since ||v||²≥c N^5 (middle half indices, and N=2,3 checked directly). Because (Re B_N)v=0, B_N* v=−B_N v. With P=vv*/||v||² and S=I−P+sP, put

    α = c_E min(1,Ns),   C = α S^−1 B_N S^−1.

The PBP block is zero, both mixed blocks have norm≤C0/N. Thus ||C||≤α(2+2C0/(Ns))≤a_E if c_E is sufficiently small. C is accretive by congruence, so use the preceding finite normal dilation. Let u be its physical isometric image of v/||v|| and choose W as the image of its orthogonal complement. Adjoin a fresh target eigenvector e_0 of eigenvalue zero and use X=s u+sqrt(1−s²)e_0. Compression in the actual basis [X,W] is unitarily equivalent to S C S=α B_N. Every one of its N Ritz values is at least α/2 in modulus, proving Ω_E(min(1,Ns)). The original normal matrix has a positive spectral gap because its only other labels are in E. Add d−1 exact target directions for the full multiplicity statement. At s=0 the lower is zero and the formula with S^−1 is not needed.

**Full-dimensional interior.** There is a finite subset e_i∈E and strictly positive weights p_i summing to one with Σp_i e_i=0, whose affine span is the complex plane. Indeed select a finite polygon around 0 from E and express 0 in its interior as a convex combination positive at every vertex (average small positive vertex masses and a remaining interior convex combination). Solve the real linear system for vectors a_i,b_i with Σa_i=Σb_i=0, Σe_i a_i=1, Σe_i b_i=i. For sufficiently small fixed γ_E>0 every matrix C of norm≤γ_E is an exact compression of a normal diagonal block over those labels: P_i=p_i I+a_i Re C+b_i Im C≥0 and use the preceding isometry. Choose C=γ_E P_cycle, the cyclic permutation of N=r+1 directions. Mix one direction with a fresh target using sine s, append all other cycle directions, and exactly as in §2 get characteristic polynomial x^N−γ_E^N s². Thus every Ritz modulus is γ_E s^(2/N). The upper of §1 matches with constants independent of r. Add d−1 exact directions as before.

These exhaust all positions of 0 relative to the compact convex hull of E. The law holds for each fixed E, not merely a sequence of E with vanishing gap or increasing diameter.

## 4. Reproducibility and boundaries of the result

The exact verifier exercises the actual physical cyclic and nonnormal similar matrices, rational aligned rotations, polynomial characteristic identities, weighted-bidiagonal PSD Gram identity, exact kernel and normalized residual bounds, signed inverse Schur entry inequalities, and finite positive-operator barycentric compressions. It uses exact integer/rational arithmetic and symbolic square roots as needed. Its role is regression against algebraic errors, not a substitute for the quantified proofs.

The result gives an unconditionally valid deterministic answer to the stated arbitrary-augmentation setting and sharp worst-case geometry for one isolated normal eigenvalue including arbitrary multiplicity. For distinct clustered targets the simultaneous bound in §1 is proved with an explicit dimension factor; the sharper geometry law is stated only for a repeated target (and applies separately to isolated target groups when their resulting disks are disjoint). No claim that restarted Arnoldi actually picks an adverse augmentation, no fast method for choosing a favorable augmentation, no claim of finite arithmetic backward stability, and no new ordinary matrix multiplication exponent.
