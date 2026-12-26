# Gap-free conditioning inheritance for the complete complex Haar compression flag

## Theorem and prior gate (December 26, 2026)

Let A be any diagonalizable complex n-by-n matrix, with a diagonalization A=S D S^{-1} and K=||S||_2||S^{-1}||_2. Draw one standard proper complex Gaussian n-by-n matrix G, let G_k be its first k columns, and Q_k any orthonormal basis of range(G_k). Write H_k=Q_k^* A Q_k. For every 0<delta<1, with probability at least 1-delta SIMULTANEOUSLY for all 1<=k<=n, H_k has an eigenbasis of normalized columns and

    kappa_V(H_k) <= C K n^5 (sqrt(n)+sqrt(log(4/delta)))/delta.             (T)

C is absolute. For an individual k<n one can replace the dimension factor n^5 by n k^2(k+n), and sqrt(n) by sqrt(n)+sqrt(k). In particular all arbitrary normal inputs, including arbitrary complex off-circle labels, repeated labels and unbounded spectral spread, have polynomial-conditioned compressions along their entire nested Haar flag. No minimum gap, numerical-range inradius, normalized spectral diameter, input eigenvalue multiplicity or positive lower singular value beyond diagonalizability enters. The full k=n stage is unitary similarity, not a random regularization claim. We can take the infimum over S. This concerns independent Haar SUBSPACES (Gaussian full entry bank), NOT intermediate random-start polynomial Krylov subspaces. No unconditional area exponent, numerical runtime, finite-bit complexity, ordinary MM, or arbitrary defective-input global eigenbasis condition is claimed.

**Prior gate:** Direct [Shah, arXiv:2501.01418v1, Corollary 1.1 and Theorem 6.4](https://arxiv.org/pdf/2501.01418v1) concerns expected pseudospectral area of Haar compressions; its near-quadratic conclusions require geometric/singular assumptions on A and k<=n/2-8, and constants depend on input-dependent geometric data. It does not imply (T) uniformly without these assumptions. Our conclusion is condition inheritance, NOT a replacement for all of Shah's area results. [Simons workshop 2602.05394v3, Problem 3.5](https://arxiv.org/pdf/2602.05394v3) asks the different random-start Krylov question; the Aug2026 [two-step obstruction](https://yangpliu.github.io/repo/two-step-ritz-obstruction/paper.pdf) (prompt author Richard Peng, as credited by workshop) rules out unrestricted nonnormal Krylov. The [gap-free unitary random Krylov theorem](../unitary-krylov/README.md) and [arbitrary normal hyperplane theorem](../normal-final-and-hyperplane/README.md) apply to structured one-vector starts, not general k off-circle. [Banks–Kulkarni–Mukherjee–Srivastava 1906.11819](https://arxiv.org/abs/1906.11819) treats additive Gaussian perturbation, not Haar subspace compressions. [Shao 2604.01037v4, Oct2026](https://arxiv.org/abs/2604.01037v4) concerns randomized generalized Rayleigh–Ritz extraction for a prescribed subspace and simple target eigenpair; [Zhou–Tisseur 2612.15589v1, Dec5 2026](https://arxiv.org/abs/2612.15589v1) concerns Gaussian-sketch perturbations relative to already-computed ordinary Ritz values and residual norms. Neither addresses the simultaneous gap-free eigenbasis condition of all ordinary orthogonal compressions along a random Haar flag. Dec26 arXiv/GitHub/2025–26 searches on arbitrary normal Haar compression conditioning, eigenbasis condition and random Ritz matrices found no uniform gap-free all-dimension diagonalizable-input condition-inheritance result. Classical Haar Gaussian QR, discriminants, Rouché, Bloch's theorem and Gaussian norm bounds are not new. The proof below derives a full ENTRY gradient identity with independent Gaussian directions and a finite-valence omitted-value bound. It differs from the one-weight Krylov construction and does not rely on overlap between physical left/right vector entry supports.

## 1. Full parameter derivative in physical norms

First assume A has n distinct eigenvalues zeta_i. Fix 1<=k<n, drop subscript k, and use G of size n-by-k. G has rank k almost surely. Set M=G^*G, B=G^*AG, H=M^{-1/2} B M^{-1/2}=Q^*AQ, Q=G M^{-1/2}. Almost surely H has distinct eigenvalues, all different from zeta_i. Indeed F(z,G)=det(G^*(zI-A)G) is a polynomial in z and the independent REAL coordinates of G. Its leading coefficient is det M, a nonzero polynomial. Its discriminant is not identically zero: take columns of G to be any k distinct physical right eigenvectors of A. Then AG=G diag(selected labels), so F=det(M) prod(z-zeta_j) has distinct roots. Likewise for each zeta_i pick k right eigenvectors omitting that i (possible k<n); F(zeta_i,G) is not identically zero. Polynomial zero sets in the real Gaussian coordinates have measure zero, with complex coefficients handled by the real/imag parts. No normality assumed.

For an eigenvalue lambda of H, let physical right/left eigenvectors r=G b, l=G a, with ||r||=||l||=1, where b,a are the corresponding generalized pencil vectors, B b=lambda M b, a^* B=lambda a^* M. Put D=l^*r=a^* M b !=0, c_lambda=1/|D|, and u=(A-lambda I)r, v=(A^*-conj(lambda)I)l. Differentiate the generalized eigensystem in any real direction of G and multiply by a^*: derivative-vector terms cancel and

    D dot(lambda)= a^*(dot(G))^* u + v^* dot(G) b.                       (1)

In particular for real and imaginary parts x_ij,y_ij of one G_ij, exactly

    D partial_x lambda=conj(a_j) u_i + conj(v_i) b_j,
    D partial_y lambda=-i conj(a_j) u_i + i conj(v_i) b_j.

The parallelogram identity cancels the mixed terms, however small physical entrywise overlaps are. The sum over all 2nk real coordinates is

    ||grad_G lambda||_F^2 =2 c_lambda^2 (||a||^2 ||u||^2+||b||^2 ||v||^2).    (2)

Since ||a||,||b|| >=1/||G||, and ||u||,||v|| >= sigma_min(A-lambda I),

    ||grad_G lambda||_F >= 2 c_lambda sigma_min(A-lambda I)/||G||.

If d=min_i |lambda-zeta_i|>0, the actual diagonalization gives sigma_min(A-lambda I)>=d/K. Thus

    ||grad_G lambda||_F >= 2 c_lambda d/(K||G||).                        (3)

For nonunit r,l the exact formula (2) reads 2 (||a||^2 ||u||^2+||b||^2 ||v||^2)/|l^*r|^2, invariant under separate scalings. This is measured in the physical Euclidean metric, not an ill-conditioned preimage basis.

## 2. Finite-valence omitted-value bound (self-contained)

We need a local analytic lemma: if a holomorphic f on |z-z0|<r omits c, and any value has at most p distinct preimages there, then

    |f'(z0)| <= 64 pi p |f(z0)-c|/r.                                    (4)

It also holds for a constant f. Proof: rescale to the unit disk, choose holomorphic h=log(f-c) there, so h'=f'/(f-c). Here is a crude elementary Bloch argument. On the closed disk |z|<=1/2 choose z* maximizing (1/2-|z|)|h'(z)|; its value is at least |h'(0)|/2. If h'(0)=0 done; otherwise t=(1/2-|z*|)/2>0 and |h'|<=2|h'(z*)| on |z-z*|<=t. The analytic function (h'(z*+w)/h'(z*)-1)/3 is bounded by 1, vanishes at w=0, so Schwarz bounds its modulus by |w|/t. On |w|<=t/8 integration shows the deviation from h(z*)+h'(z*)w is at most (3/8)|h'(z*)||w|. On the boundary |w|=t/8, Rouché therefore puts the full OPEN disk of radius t|h'(z*)|/16 in the image of h. This radius is at least |h'(0)|/64. A disk of radius >pi p contains p+1 distinct points differing consecutively by 2pi i; their distinct preimages give the same exp(h), contradicting p-valence of f. This proves (4). In particular no sharp multivalent distortion theorem is needed; a missing point and finite valence suffice even when f is far from injective.

Fix all real coordinates of G except one, write its complexified scalar value t, and use the analytic polynomial F(z,t) with the conjugated matrix interpreted by formally conjugating coefficients, NOT conjugating t. Degree in t is at most TWO for every coefficient of z. By double Cauchy-Binet,

    det(G^*(zI-A)G)=sum_{|I|=|J|=k} det(G_I^*) det((zI-A)_{I,J}) det(G_J),

where the intended first minor is the k-by-k submatrix of G^* in columns I (equivalently adjoint of rows I). Both G determinants are affine in t since only one matrix entry changes, including when that entry is imaginary (derivative conjugated coefficient -i). The entire polynomial is quadratic in t even for arbitrary dense A.

For almost every conditioning on the other real coordinates, F's leading coefficient, discriminant in z, and F(zeta_i,t) for all i are nonzero univariate polynomials (each was globally nonzero by section 1; select a nonzero coefficient polynomial in the conditioned variables). The discriminant of a degree-k polynomial is homogeneous of degree 2k-2 in its coefficients (k=1 requires no discriminant). Thus the finite forbidden set B of complex t zeros of these polynomials has cardinality at most 2+(4k-4)+2n <=4(k+n). For an actual t0 let Delta=dist(t0,B), with Delta=infinity if B empty. The conditional Gaussian sample avoids B almost surely. In the disk |t-t0|<Delta/2 all degree-k roots are simple, finite, and avoid ALL original zeta_i. The proper unbranched covering of this simply connected disk by the roots splits into holomorphic branches: on compact subdisks the leading coefficient is bounded away from zero and all coefficients are bounded, so roots cannot escape. The implicit-function theorem gives the local covering and simple connectivity gives global branches.

A nonconstant branch f(t) is 2-valent there. For any proposed value z, the equation F(z,t)=0 has at most two solutions unless identically zero in t. In that exceptional case z is a constant root throughout the disk, and no nonconstant branch can take it (would collide with a constant branch, prohibited by simplicity). Constant branches have derivative zero. Applying (4) with p=2 and c ANY nearest-to-lambda input label gives at the actual sample

    |partial_t lambda| <= C d/Delta.                                   (5)

If Delta=infinity, use arbitrarily large disk radii to get zero derivative. Crucially this is for the SAME physical eigenvalue lambda in (3), simultaneously for every simple branch at the sample. No need to enumerate eigenvalue branches probabilistically. Even an arbitrarily tiny d cancels exactly between (3) and (5). For simple A we have the stronger pointwise local transfer

    c_lambda <= (C||G||/2) (d/sigma_min(A-lambda I)) sqrt(sum_j Z_j^2),
    Z_j=1/Delta_j,                                                       (6)

and hence every c_lambda is at most C K||G|| sqrt(sum Z_j^2). The role of every real AND imaginary direction is essential for (2); ordinary one-vector structured Krylov starts do not provide this full bank.

## 3. Probability and all dimensions, including repetitions

Each real Gaussian coordinate has density bounded by an absolute constant (proper complex variance 1 convention, real variance 1/2). Conditional on all others, the forbidden set has <=4(k+n) points. Intersection with the real line of disks of radius 1/u around these points has length <=8(k+n)/u. Therefore

    Pr(Z_j>u) <= C(k+n)/u                                                 (7)

also unconditionally. No independence of the various Delta_j is assumed. The same holds for all k in a nested Gaussian flag: when analyzing G_k, ignore later columns. Let S be sum of these tail constants over all real coordinates and all 1<=k<n, so S<=C sum_k 2nk(k+n)<=C'n^4. For one dimension, S<=C nk(k+n). To control the sum of squares despite only a weak-L1 tail, put T=8S/delta. Union bound gives Pr(max Z_j>T)<=delta/8. Also E[Z_j^2 1_{Z_j<=T}] <= integral_0^T 2u Pr(Z_j>u) du <=2 C(k+n) T. Markov gives, with probability >=1-delta/4 (including the union), sqrt(sum Z_j^2)<=C S/delta. This applies to the pooled bank; each k uses no more than this sum. Conditional forbidden degeneracies form a finite union of null sets.

Standard Gaussian operator norm bound (or an elementary 1/4-net on the complex unit spheres + scalar Gaussian tail and union) gives ||G_full||<=C(sqrt(n)+sqrt(log(4/delta))) with probability >=1-delta/4; ||G_k||<=||G_full||. For one rectangular bank use sqrt(n)+sqrt(k)+sqrt(log(4/delta)). Combining with (6) bounds all simple-root projectors by C K||G_full|| S/delta. Unit-norm right eigenvectors form a matrix V_k with ||V_k||<=sqrt(k); its dual rows have lengths c_lambda, so ||V_k^{-1}||<=sqrt(k) max c_lambda. Multiplication by k proves (T), with slack in the bad probability. For k=n, Q_n unitary. Normalize columns of S via V=S diag(1/||s_i||), so ||V||<=sqrt(n) and ||V^{-1}||<=max_i||s_i|| ||S^{-1}||<=K. Thus the normalized eigenbasis condition <=sqrt(n)K is absorbed by (T), including repeated labels directly.

Finally for any diagonalizable A including repetitions, keep the EXACT same S and approximate D by simple diagonal D_j -> D. For every fixed full-rank Gaussian flag, all H_k(A_j) converge entrywise (indeed in operator norm) to H_k(A). The class of k-by-k matrices with an eigenbasis of UNIT columns and condition <=B is closed: pass to subsequences of normalized eigenvectors (compact product of spheres) and bounded eigenvalues, with sigma_min(V)>=||V||/B>=1/B, so the limiting eigenbasis is invertible and satisfies the same condition. This holds simultaneously over the finite flag. The good events for A_j each have probability >=1-delta with uniform B, so the limsup has probability >=1-delta (each union of later good events has that mass; continuity from above). On its paths a convergent subsequence of all finite eigenbasis banks proves the same bounds for A. This avoids any assumption of generic simplicity for repeated input labels, without conditioning on a rare good event or prescribing arbitrary generalized eigenvectors of a defective limit. For arbitrary normal A use unitary S, K=1. The proof uses no bound on gaps, spectral diameter, or eigenvector perturbation sensitivity of input labels.

Exact test scope: physical arbitrary diagonalizable and genuinely nonnormal normal-compression examples with individually constructed known Ritz roots; independent determinant polynomial degree and implicit derivative matching, actual real/imag perturbations, exact gradient/residual transfer identity with rational norm bounds; finite forbidden degrees and repeated-label closure controls. Analytic probability statements are proved above, not inferred from numerical samples.
