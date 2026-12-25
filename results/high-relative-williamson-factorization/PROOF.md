# High-relative Williamson frames with exact symplecticity in represented finite arithmetic

December 25, 2026. **Theorem (positive-definite metric, arbitrary nonsingular real alternating form).** For real integer (or ordinary common fixed-grid dyadic) A=A^T>0 and nonsingular B=-B^T of even order N, let the positive symplectic magnitudes d_j be the moduli of the purely imaginary spectrum of B^{-1} A (one from each conjugate pair). For any admitted fixed-slack exact bounded-integer matrix multiplication bit exponent a, one can deterministically compute all d_j with individual relative accuracy eps, a compact positive paired diagonal D=diag(dhat_j I_2), and a finite exact rational factor expression S, with

    S^T B S = J,    (1-eps)D <= S^T A S <= (1+eps)D,

where J is the direct sum of [[0,-1],[1,0]]. The actual columns S D^{-1/2} are close in the A-energy metric to true aligned real paired Williamson cluster frames, with specified relative intercluster gap guard g. All scalar diagonal roots in the actual output can be dyadic, with D the literal square of the stored roots. The work to prepare the representation is soft-O(N^a(b+log(1/eps)+log(1/g))) bits, storage soft-O(N^2(b+log(1/eps)+log(1/g))), where b includes ordinary input heights and log N. No numerical condition or original scale ratio factor. The correction comprises a prescribed finite DAG of rational block products, Schur complements and inverses of uniformly well-conditioned normalized matrices. It is not a cheap expanded rational matrix: this complexity charges construction of the exact factor expression, not arbitrary future exact evaluation or materialization of highly graded physical coordinates. The result is a relative Williamson factorization with EXACT alternating-form preservation, not an exact diagonalization of A or an absolute eigenvector accuracy guarantee. This positive-definite section excludes semidefinite stiffness, which is treated in [the exact-chain extension](SEMIDEFINITE.md). No arbitrary independently astronomic exponents of matrix input, indefinite metric, new ordinary MM exponent or hardware claim. For the standard B=J this gives an exactly symplectic represented approximate Williamson frame.

## 0. Prior art and dependencies

Williamson's theorem, real skew normal form, Hermitian definite spectral reduction and realification, and symplectic Gram--Schmidt are classical. Houde--McCutcheon--Quesada, *Matrix decompositions in quantum optics: Takagi/Autonne, Bloch--Messiah/Euler, Iwasawa, and Williamson* (Canadian Journal of Physics, 2024, [arXiv:2403.04596v2](https://arxiv.org/abs/2403.04596v2), DOI 10.1139/cjp-2024-0070), gives classical constructive square-root/Schur-based algorithms. Idel--Soto Gaona--Wolf LAA 525 (2017), 45--58, and arXiv:2307.01078 block perturbation bounds address normwise stability of Williamson factors. Son--Absil--Gao--Stykel SIMAX 2021 DOI 10.1137/21M1390621 computes symplectic eigenpairs using trace minimization, Nguyen Thanh Son [2506.07560](https://arxiv.org/abs/2506.07560) studies the Brockett cost function, and Wang–Xiao–Liu [2604.19229](https://arxiv.org/abs/2604.19229) gives an exact quadratic penalty method, with numerical experiments on dense, sparse and sparse-add-low-rank SPD matrices. Neither is the relative actual-bit and exact represented all-mode factorization considered here. *Numerical stability of the symplectic LLT factorization*, Numerical Algorithms 2026 DOI 10.1007/s11075-025-02075-z, analyzes floating symplectic factorization for SPD inputs. Kamat--Mishra LAA 2026 DOI 10.1016/j.laa.2026.02.023 and Huang–Huang [2611.29967](https://arxiv.org/abs/2611.29967) concern structural semidefinite symplectic normal forms with symplectic kernels. Tonny–Kiran Kumar–John [2612.12542](https://arxiv.org/abs/2612.12542) studies the existence/uniqueness of Williamson normal forms in infinite-dimensional spaces, distinct from finite-bit construction. The inverse spectral problem arXiv:2601.11912 is distinct. Current GitHub SymplecticFactorizations.jl and The Walrus Williamson routines use conventional normal-form numerics. Fresh Dec25 2025--26 primary article/arXiv/GitHub searches found no matching finite-bit, all-relative, exact represented symplecticity theorem in this ordinary-input model. Negative search is not proof of absence. The classical eigenvalue relation or skew congruence alone is not claimed new.

Use the published [complete relative signed definite pencil theorem](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/b6f7e1ae68ec2589fc62ac3576e4c36c900853ca/results/complete-relative-signed-definite-pencil) §§1--5, including actual graph chart, matched G-energy frames and the exact paired identity H Y=G Z Lambda on nonzero modes. Use its [matrix-product-rate actual SPD whitening and compact modular products](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/a9b2d1a1c5bac69c7498754074fc9c2d003e605b/results/matrix-multiplication-rate-relative-spectral-decomposition), and the [bounded deterministic finite-bit Hermitian eigensolver](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/763fb37734261ad0e9dc17b56b9110c869ee5ed9/results/deterministic-logarithmic-precision-hermitian-eigendecomposition) for ordinary positive-gap subspace operations. We apply the definite-pencil theorem only to REAL ordinary inputs of doubled order. No unproved complex extension of its actual integer whitening and no general arbitrary nonnormal eigenalgorithm is needed.

## 1. Realified graph, and extraction of one complex frame rather than two unrelated real frames

Let H_c=i B Hermitian. Its generalized spectrum relative to A is real and symmetric under sign change (complex conjugation); invertibility gives exactly N/2 positive magnitudes lambda_j. B^{-1}A x=i/lambda_j x, so d_j=1/lambda_j. Realify into matrices of order 2N,

    H_r = [[0,-B],[B,0]],   G_r=diag(A,A),
    I_r = [[0,-I],[I,0]].

H_r is symmetric and nonsingular, G_r SPD, I_r orthogonal skew and I_r^2=-I. Both H_r and G_r commute with I_r. Realification is an isometry of real inner products; each eigenvalue is duplicated and its real eigenspace is I_r-invariant. Apply the real signed definite theorem to H_r,G_r, retaining its actual intermediate graph frames. Since H_r is invertible, all rank promises in that theorem are full and its algorithm is deterministic. Use internal accuracy delta sufficiently inverse-polynomially tightened in N,1/eps,1/g; all multiplicative corrections below are O(poly(N) delta).

For clarity its graph constraint and metric are

    C=[H_r,-G_r], M=diag(G_r,G_r), K_0=M+C^T C,
    I_g=diag(I_r,I_r).

I_g is orthogonal skew and commutes with M, K_0; C I_g=I_r C. The theorem obtains actual dyadic X with X^T K_0 X near I, exact chart L with C X L=0 and bounded M-normalized graph coordinates, and a compact graph frame X L V_E for each true signed relative magnitude cluster E. Its near-isometric actual physical banks Y_E,Z_E, with H_r Y_E=G_r Z_E lambda_c, are both G_r-close to the SAME aligned true G_r-isometric reference P_E (a real frame) in that cluster. A true graph frame has columns proportional to (p,lambda p) normalized by sqrt(1+lambda^2). The common cluster label lambda_c is used identically for every column.

Select only positive clusters. Their real dimensions are even, since I_r-invariance holds at every actual eigenvalue, including repeated ones. Any clustered cuts are made between eigenvalues, with the supplied relative-gap interface; true doubled multiplicities cannot be split. For each cluster construct an ordinary approximation of its exact reference skew complex structure

    K_E^* = P_E^T G_r I_r P_E,   (K_E^*)^2=-I,  (K_E^*)^T=-K_E^*.

How to do this WITHOUT dividing a tiny graph channel by a tiny lambda: take the graph cross-product

    K_E = V_E^T L^T (X^T M I_g X) L V_E.                        (1)

The central matrix is an actual exact bounded dyadic. By Cauchy--Schwarz, ||X^T M I_g X|| <= ||X^T M X|| because I_g commutes with M and is an isometry. It is skew, and has the common known fractional grid from actual X and ordinary integer M I_g. Compute by the same centered modular bounded-result product used for X^T M X in the definite theorem: reduce each factor on its common grid, multiply twice modulo a power of two larger than twice the signed output bound, and center. No huge intermediate physical mantissa. Bounded L,V_E evaluations and short matrix products approximate (1) to delta, then take the skew part. By the actual graph-frame angular error, this is delta-poly(N) close to K_E^*. To check the identity at the reference graph frame, take an exact generalized eigenbasis. The restriction P^T G_r I_r P commutes with the true diagonal lambda, because I_r acts within each eigenspace. The graph factors are diagonal alpha=(1+lambda^2)^-1/2 and beta=lambda alpha, hence alpha K^* alpha + beta K^* beta=K^* exactly. A common rotation within the magnitude cluster conjugates both sides; no assumption that all true lambda in the cluster coincide. This proves the claimed reference equality and error. The stacked central product, one cross-product and diagonal cluster blocks cost O(N^a) short arithmetic, by tiling or ∑ |E|^a<=N^a.

For a real orthogonal skew matrix J_* on a 2r-dimensional cluster, i J_* has r positive eigenvalues 1 and r negative -1. A true orthonormal complex basis W_0 of its +1 space satisfies J_* W_0=-i W_0 and W_0^T W_0=0: skewness gives W_0^T J_* W_0 both -i W_0^T W_0 and +i W_0^T W_0. Thus U_0=sqrt(2) Re W_0 has real orthonormal columns and [U_0,J_* U_0] is real orthogonal. Apply the bounded Hermitian eigensolver to i times the actual short skew approximation of K_E^*, and select the positive half across the constant gap around zero. Its returned approximately unitary positive columns W have an aligned exact W_0 with ordinary angular and column error O(poly(N)delta), by ordinary spectral projector perturbation across the constant gap followed by polar alignment. Construct actual short dyadic U close to sqrt(2) Re W, same U used in BOTH Y_E and Z_E.

Now interpret realification Y_E U and Z_E U as complex matrices Y_c,Z_c of N rows. Their true reference is the complex frame obtained by interpreting P_E U_0; the real basis of the positive space comprises P_E U_0 and I_r P_E U_0. Hence P_E U_0 has complex A-orthonormal columns (real inner products from G_r, imaginary from G_r I_r). Distinct positive clusters are A-orthogonal, and complex conjugates of all positive reference columns belong to the negative generalized eigenspaces, so they too are A-orthogonal to the positive frame. Both actual complex frames are A-energy close to the same aligned reference, by the realified energy isometry and actual matched pair accuracy. Multiplying by the same U within each cluster of constant returned lambda_c preserves the exact relation

    i B Y_c=A Z_c Lambda_c.                                     (2)

This obtains ONE complex positive frame with exact paired relation; merely taking half of an arbitrary realified positive basis would not justify complex orthogonality.

## 2. Bounded bilateral scaling and a skew form with grade-aware small errors

Choose a common actual dyadic approximation q to sqrt(2) to working tolerance. Let

    R_Y=q [Re Y_c, Im Y_c],  R_Z=q [Re Z_c, Im Z_c],

reordered into consecutive pairs. Define Lambda as the positive duplicated compact quotient list lambda_c, and J as the direct sum [[0,-1],[1,0]], with order [Re,Im] for each. The corresponding exact real reference from the complex frame is A-isometric: the real and imaginary Gram identities follow from complex A orthogonality of positive and conjugate negative true frames. The actual R_Y,R_Z are each A-close to that same real frame and satisfy

    B R_Y=A R_Z Lambda J,   M_Y=R_Y^T A R_Z=I+O(poly(N)delta).    (3)

The first identity is literal real/imag extraction of (2) (B Re Y=A Im Z Lambda and B Im Y=-A Re Z Lambda), so no absolute residual divided by a tiny label. Both A-Grams are near I.

Choose actual positive compact dyadic r_j approximating sqrt(1/lambda_c) relatively to delta. Duplicate within pair and set W=diag(r_j I_2), D=W^2 (actual dyadic squares), S0=R_Y W. Then Lambda D is diagonal near I, all D blocks commute J, all reciprocal magnitudes high-relative. Define M'=M_Y Lambda D, so ||M'-I||=O(poly(N)delta). Exact alternating form J0=S0^T B S0 obeys

    J0=W M' W^-1 J = J W^-1 (M')^T W.                          (4)

The first equality uses (3), the second uses skew symmetry. Consequently

    W J0 W^-1=J (M')^T,      W^-1 J0 W=M' J.                    (5)

Both similarity-scaled forms are uniformly bounded and close to J. Also each entry of J0-J is bounded by the max entry error of M'-I times min(r_i/r_j,r_j/r_i), by taking the better equality in (4) and using J a signed permutation preserving paired scales. Hence ||J0-J||<=N||M'-I||, not a naive bound involving max r/min r. Moreover

    W^-1 (S0^T A S0) W^-1= R_Y^T A R_Y near I.

The grade-aware two-sided identities (4)--(5) are why one can EXACTLY correct symplecticity while preserving a relative metric guarantee even for widely separated magnitudes.

## 3. Exact rational symplectification by paired block Schur elimination

Here is a separate elementary lemma. Let K skew of order N, W positive diagonal constant on each consecutive pair, J block standard as above. Assume ||K-J|| and ||W K W^-1-J|| <=e, e<1/10. There exists a finite explicit rational factor expression E=E(K) such that E^T K E=J exactly, with ||E-I|| and ||W E W^-1-I|| <=C e log(N+1) for e log(N+1) sufficiently small.

Split the consecutive pairs into nearly equal halves (atomic pairs never split). In a current skew Schur complement write

    K_I=[[A_I,F_I],[-F_I^T,C_I]],
    L_I=[[I,-A_I^-1 F_I],[0,I]].

Then direct multiplication gives L_I^T K_I L_I=diag(A_I,C_I+F_I^T A_I^-1 F_I). Recurse on both diagonal blocks. At a single pair, skew block is sigma J_2, sigma near 1; scale first coordinate by 1/sigma and leave second unchanged, rational exact. Return L_I times block-diagonal child corrections. Every local block is a principal restriction of a Schur complement of some earlier eliminated set of original pairs; nested Schur complements commute with eliminating the union. This includes the left subcall with no new elimination and right subcall after the left half, so no accumulated independent rounded perturbations.

For any pair-union index set, principal K block is within e of a direct sum of J_2, hence invertible with norm inverse <=1/(1-e). The same holds after similarity by that subset of W. Therefore each Schur on remaining coordinates differs from J by at most e+e²/(1-e), in BOTH ordinary and W-similarity norms. For the latter, W scales a Schur exactly, with offdiagonal blocks individually bounded e; no reliance on a transpose after nonorthogonal similarity. Restrictions preserve these bounds. Thus L_I-I and its W-similar version each have norm O(e), every leaf correction differs from identity by O(e) (W commutes on that pair), and all actual exact inverse descriptors are uniformly well-conditioned in ordinary and scaled norms. A direct sum has the max block error, and across O(log(N+1)) levels multiply factors with error O(e) to obtain the lemma. This argument works with skew rational expressions, does not take a symbolic eigenvector, matrix square root, or solve an implicit Riccati equation. It can store a DAG of O(N) nodes with block views, inverse/product/sum descriptors at each node, sharing each parent matrix expression. No expanded exact long inverse is assumed to cost one bit operation.

Apply lemma to K=J0 and e=poly(N)delta, and output S=S0 E. Since E^T J0 E=J, symplectic structure is EXACT. Its normalized A metric is

    W^-1 S^T A S W^-1
       =(W E W^-1)^T (R_Y^T A R_Y)(W E W^-1),

which is epsilon-close to identity for chosen delta. Also S W^-1=R_Y W E W^-1 is A-close to the true real aligned reference across all clusters. A small ordinary correction alone would NOT prove this weighted conclusion; it is the second norm in the lemma that matters. All S0 and E entries are finite rational expressions in actual dyadics, compact scalar reciprocals and explicit bounded inverses. The returned D is not a symbolic eigenvalue, and is the literal square of the stored W. For a common fixed-grid dyadic input, clear one common positive power-of-two denominator gamma from BOTH H_r and G_r before the definite-pencil computation. Its exact paired relations and every quotient lambda are unchanged for the original H_r,G_r. Reference frames then have unit metric norm for gamma G_r. Multiply BOTH physical banks by the same actual compact dyadic approximation to sqrt(gamma) to relative delta before the real/imag extraction in §2. Their original A-Grams are near I and their original paired identity is still literal. Since gamma is a power of two this approximation takes only ordinary logarithmic mantissa precision and compact exponent arithmetic; no huge grid factor is evaluated on individual entries. No independent approximate roots in identities (3)--(5).

## 4. Actual resource bound and scope

The real input dimension is only doubled, and full rank is known. The published graph-based definite theorem supplies the exact represented matched banks and graph frame in soft-O(N^a(b+p+log(1/g))) work with variable-height dyadic factors, actual product grids, and bounded inverse descriptors. The extra compact skew cross (1) is one bounded-result product identical in cost to its Gram acquisitions: modular center-lift of short remainders after the known common fractional grid, using ordinary exact multiplication. Cluster processing uses bounded ordinary matrices, polylog precision, sum of local orders N and sum of a-powers <=N^a. Actual U/q/W computed by finite ordinary or compact relative arithmetic. S0 and J0 are literal factor expressions; adding the exact rational correction DAG takes O(N log N) metadata bits beyond their shared inputs, with O(N) operations/views (not O(N) bit work to expand rational matrices). Every inverse's invertibility and uniform normalized conditioning follow from (5) and §3. Actual S, W and the factorization certificate are returned as expressions; no near-MM exact evaluation of every arbitrary long rational physical entry is claimed. The theorem gives a finite exact structure-preserving representation with good metric error, not merely a conceptual existence result, not a full expanded rational Williamson matrix, and not a performance benchmark.

## 5. Exact controls

The standard-library Python checker creates explicit rational positive metrics and nonsingular skew forms with nontrivial shears/scales, actual two-bank relations and widely separated magnitudes. It checks the paired realification extraction and graph complex structure identity, exact grade-weighted skew identities, recursive rational symplectic correction, literal S^T B S=J, and exact rational strict LDL tests for relative A-energy and both correction norms. These finite controls supplement the algebraic proof and audited spectral dependencies; not a runtime test or a full eigenvalue implementation. The proof has received independent hostile review; the exact finite regression stream is checked by the packet replay.
