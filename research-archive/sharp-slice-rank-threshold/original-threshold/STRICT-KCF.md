# Full strict Kronecker pencil normal forms at matrix-multiplication arithmetic cost

Local research candidate pending independent adversarial review and exact replays. No publication.

**Theorem.** Let A,B be arbitrary m-by-n matrices over a field K and N=max(m,n), with no regularity, square, rank, or semisimplicity promise. For any admitted matrix multiplication exponent a>2, one can compute the full rational Kronecker canonical pencil, **and literal constant nonsingular change-of-basis matrices U in GL_n(K), V in GL_m(K)** giving A U=V A_can, B U=V B_can, in soft O(N^a) scalar field operations. The same bound gives the inverse changes of basis. By rational Kronecker form we mean the right and left singular shift pairs at their minimal indices, the finite regular pair (direct sum of rational Frobenius companion blocks,I), and the infinite pair (I,direct sum of nilpotent companion blocks). No algebraic root factorization or extension-valued output is demanded. Over a field with access to N+1 distinct constants the algorithm is deterministic. For a finite field too small, deterministically construct a finite extension of degree O(log N) for one internal Fitting split and return all transformations over the original field. In a standard explicit finite-field representation, the entire algorithm is deterministic with soft O(N^a) base-field operations. The theorem counts exact field operations, not the bit growth over Q, numerical stability, or the matrix multiplication exponent itself.

The key distinction from computing Kronecker **invariants alone** by polynomial Smith data/minimal nullspace bases is to construct the entire constant equivalence, with all crossed singular-regular blocks removed inside the same cost. We give a direct simultaneous purification using segmented matrix-powered affine scans, rather than a scalar step per chain length. The classical Kronecker theorem, fast kernel bases, determinants and matrix Frobenius transforms are all credited, not re-proved as new. A bounded primary comparison appears at the end.

## 1. Canonical conventions and minimal polynomial bases

Use P(x)=A−xB. A right singular pair of minimal index e has column dimension e+1, row dimension e, and literal coefficient matrices

    A_R=[0,I_e],  B_R=[I_e,0].

Its kernel polynomial is (1,x,...,x^e)^T. A left singular pair of index h is the transpose of this convention (row dimension h+1, column dimension h). Zero indices (empty row/column) are permitted. The classical strict Kronecker theorem over any field decomposes P into a direct sum of these pairs and a regular square pencil; the latter splits into a finite part with B invertible and an infinite part with A invertible and A^-1 B nilpotent. Finite matrices can be represented by their rational Frobenius forms, so the canonical form and transformations can be kept over K even for nonsplit polynomials.

Compute a minimal polynomial basis of the right kernel of P and of the right kernel of P^T, interpreting the latter as left kernel rows. Use Zhou–Labahn–Storjohann, *Computing Minimal Nullspace Bases*, ISSAC 2012, Corollary 4.6 (author primary https://cs.uwaterloo.ca/~glabahn/Papers/ZhouLabahnStorjohannIssac2012.pdf, p. 8): unshifted minimal right nullspace basis of a polynomial matrix of degree one at soft O(N^a) field operations. To satisfy the row<=column hypothesis, pad the input and its transpose by zero rows/columns to N-square. A right kernel of a zero-column-padded input has the original kernel plus dummy constant coordinate directions. Project the computed polynomial columns onto actual coordinates and, among degree-zero columns, take a maximal independent subset of their projected constant columns. Keep all original positive-degree columns after projection. The analogous left step uses actual row coordinates. Correctness of this padding convention follows from the degree argument below. This costs at most fast rank-profile elimination and O(N²) coefficient access (total sum of minimal indices <=N by the classical dimension formula). No pencil Kronecker routine assumed as a subroutine.

### 1.1. The coefficient-chain basis lemma

Temporarily transform conceptually to an actual canonical pencil via constant changes of basis (not computed). Its right polynomial kernel is the free K[x]-module with generator columns N_i(x) supported on separate right blocks, consisting of (1,x,...,x^{e_i}) on block i; left and regular blocks have no right kernel. A computed polynomial minimal basis is N(x)=N_0(x) T(x) in these coordinates, with T polynomial unimodular. This uses the actual polynomial module basis property of the minimal kernel routine, not just a basis of rational-function vectors. Since the supports of N_i are disjoint, the degree of column j is

    d_j = max_i(e_i+deg T_ij), ignoring zero T_ij.

The column degree sum of a minimal basis is exactly sum_i e_i: some nonzero determinant permutation term of T gives sum_j d_j>=sum_i e_i, and N_0 achieves equality. In that permutation term, all individual differences d_j−e_i are nonnegative integers and their sum is zero. Thus the computed degree multiset is exactly the e_i multiset. Sort degrees compatibly. T_ij=0 whenever e_i>d_j, and when e_i=d_j it is constant. In particular T is block upper triangular by increasing degree, with square constant diagonal blocks invertible from unimodularity.

Consequently the matrix formed by **all coefficient vectors** of the computed basis columns has full column rank and spans the canonical right-block source space: coefficients in smaller degree groups may mix via polynomial shifts, but each equal-degree diagonal block acts by the same invertible constant change of generators independently at every coefficient position. The coefficient map is therefore block triangular with invertible diagonal. This argument also proves the padding convention: zero-column padding contributes only extra degree-zero canonical right blocks, and projecting away their literal dummy-coordinate span kills only those degree-zero directions. The projected degree-zero columns span the original constant kernel; select any independent spanning subset. All projected positive-degree columns retain unchanged invertible diagonal degree groups and hence, together with those constants, form the original minimal polynomial basis. Their degree is preserved because of the nonzero diagonal degree group. The same holds on the left.

Return to actual coordinates. Write the right basis columns q_j(x)=sum_{t=0}^{e_j} v_{j,t} x^t. Their coefficient blocks satisfy

    A v_{j,0}=0, A v_{j,t+1}=B v_{j,t}=w_{j,t} (0<=t<e_j),
    B v_{j,e_j}=0.

Put U_R=(all v_{j,t}) and W_R=(all w_{j,t}, t<e_j). We proved U_R has independent columns; W_R does too: in the conceptual canonical coordinates its equal-degree blocks act by the same invertible constant mixtures on the first e_j image coefficients, and smaller degree shifts cannot create a higher-degree component. Equivalently W_R spans the canonical right-block target space because A maps the entire source space onto that target, with A v_{j,t+1}=w_{j,t}, and the number of w coefficients equals this target dimension. Thus A U_R=W_R A_R, B U_R=W_R B_R, with literal direct sum of the right shift pairs above. Computing W_R uses one ordinary rectangular product padded to N.

Similarly write left-kernel rows q_i^L(x)=sum_{t=0}^{h_i} ell_{i,t} x^t. Define zeta_{i,t}=ell_{i,t} B=ell_{i,t+1} A for t<h_i, with ell_{i,0} A=0, ell_{i,h_i} B=0. Stack all ell rows into D_W, all zeta rows into D_U; by transposing the preceding argument each stack has independent rows and spans exactly the dual left-block space of its respective target/source. These rows annihilate the canonical right and regular subspaces, even if the chosen polynomial bases are arbitrary. Hence

    D_W W_R=0, D_U U_R=0,
    D_W A = A_L D_U,   D_W B = B_L D_U,

where A_L,B_L are the direct sums of literal transposed shifts.

## 2. Produce a triangular pencil with known diagonal singular pairs

Compute ordinary constant kernel bases of D_U and D_W; they are the right-plus-regular subspaces in conceptual canonical coordinates. Extend the independent U_R,W_R within their respective kernels to bases (U_R,U_G) and (W_R,W_G), using fast rank-profile elimination. Compute right inverses U_L of D_U and W_L of D_W by selecting independent columns and solving unit-rank pivot systems. Thus U0=[U_R,U_G,U_L] and V0=[W_R,W_G,W_L] are invertible. This uses only O~(N^a) ordinary field operations (zero spaces allowed). Ordering rows and columns by right, regular, left groups gives

    A' = V0^-1 A U0 = [[A_R, C_RG, C_RL],
                      [  0,   A_G, C_GL],
                      [  0,     0,  A_L]],
    B' = V0^-1 B U0 = [[B_R, D_RG, D_RL],
                      [  0,   B_G, D_GL],
                      [  0,     0,  B_L]].

The bottom rows follow from the D_W,D_U identities because D_W V0=[0,0,I], D_U U0=[0,0,I]. The first block column follows from the actual right chains. The middle block is regular square: in conceptual KCF coordinates the kernels of both left dual row maps are precisely right-plus-regular, their quotient by the right blocks is the regular pair, and the chosen complements represent that same quotient. The dimensions follow directly, also for a rectangular or entirely singular input. Thus the classical existence theorem has been used only to prove structural properties of our directly constructed bases; no unknown canonical transforms are used in any computation.

## 3. Exact regular split, including small fields and nilpotent infinity

If the regular block has size g>0, compute its nonzero degree<=g determinant polynomial det(A_G−x B_G) by Labahn–Neiger–Zhou, J. Complexity 42 (2017), 44–71, *Fast, deterministic computation of the Hermite normal form and determinant of a polynomial matrix*, Theorem 1.1 (author primary https://cs.uwaterloo.ca/~glabahn/Papers/HermiteFinalPaper.pdf): degree-one determinant costs soft O(g^a) field operations. Evaluate at g+1 distinct constants by fast polynomial multipoint evaluation, and choose s with nonzero determinant. If K is a finite field of cardinal q<=g, construct a finite extension K' of the least degree r with q^r>g. Thus r=O(log(g+2)) and q^r<=q(g+1)<=g(g+1). Enumerate the q^r monic degree-r polynomials over the explicitly represented finite field and test for irreducibility by modular Frobenius powering and polynomial gcd (e.g. x^(q^r)=x modulo f and gcd(x^(q^(r/l))−x,f)=1 for each prime divisor l of r). There is at least one irreducible such polynomial. Each test uses poly(log(g+2)) base-field operations because r and log q are logarithmic; enumeration therefore costs O~(g²), and extension arithmetic costs polylog overhead. No randomness is required. If K already supplies enough distinct constants take K'=K. Use the original determinant polynomial over K' to find s, not a random unverified regularity hypothesis.

Compute T=(A_G−sB_G)^-1 B_G over K'. Compute T^g by repeated squaring, ordinary bases of ker T^g and im T^g, and their complementary projector Pi onto im along ker. These are complementary because by the conceptual regular Weierstrass decomposition over K the finite pair has B=I and T similar to an invertible (F−sI)^-1, while the infinity pair has A=I, B=J nilpotent, and T similar to (I−sJ)^-1 J nilpotent. The actual right strict equivalence acts on T by conjugation, so its kernel/image spaces are the literal right infinity/finite spaces of the original core, independently of choice of s. Crucially these are defined over K; the complementary projector also has entries in K (conjugate the literal diag(I,0) by the conceptual base-field right basis). Therefore extract Pi's base-field coefficients exactly from the extension representation. We never try to descend arbitrary singular-basis vectors or an algebraic-field Frobenius similarity. The extension is only used for this one intrinsic projector; exact base-field extraction is unambiguous.

Choose independent columns U_f,U_inf of Pi,I−Pi, respectively, over K, and set W_f=B_G U_f, W_inf=A_G U_inf; their concatenation gives an invertible target basis by the same conceptual finite/infinite block description. Then with U_g=[U_f,U_inf], V_g=[W_f,W_inf],

    V_g^-1 A_G U_g = diag(F', I), 
    V_g^-1 B_G U_g = diag(I, J'),

where J' is nilpotent (F' arbitrary, including zero eigenvalues). This is a literal exact equality over K. Compute rational Frobenius form together with change of basis for F' and J' using Neiger–Pernet–Villard, ISSAC 2024, *Computing Krylov iterates in the time of matrix multiplication*, Corollary 5.2 (arXiv:2402.07345v2), deterministic O(g^a loglog(g)^2) operations. Companion blocks of J' are monic powers of x, so they give nilpotent shifts (reverse each basis if preferring upper Jordan convention). Change both U_g,V_g by the same blockwise companion similarity. Apply these new regular bases to the entire triangular pencil by block diagonal strict equivalence, updating the R-G, G-L crossings with ordinary matrix products. The regular diagonal pair is now canonical; split it in two computational slab types for which respectively B_G=I or A_G=I, neither requiring invertibility of F' or J'. All costs soft O(N^a), including the small extension if used. No characteristic-zero, separability, irreducible factorization or simple-spectrum assumption. Tiny/empty regular block is immediate.

## 4. Batch purification of the constant strict equivalence

Denote the updated triangular pencil coefficients again A',B'. Want block-unit-upper-triangular constant source Q and target L so

    A' Q = L diag(A_R,A_G,A_L), 
    B' Q = L diag(B_R,B_G,B_L).

For first superdiagonal pairs (R,G) and (G,L), determine X=Q_ij and Y=L_ij from

    A_i X−Y A_j = −C_ij,    B_i X−Y B_j = −D_ij.              (1)

For remaining (R,L) use instead RHS −C_RL−C_RG X_GL, −D_RL−D_RG X_GL, as follows by literal block multiplication; these extra RHS products cost O(N^a). Then Q,L invertible because three strictly upper blocks nilpotent, and both equalities hold. Importantly each pair system here is always solvable and has a fast algorithm; one does NOT form a dense N²-variable Sylvester/Kronecker matrix.

### 4.1. Right shift versus regular block: segmented affine scans

Let the RHS rows of (1) be c_t,d_t, and row vectors x_0,...,x_e for X and y_0,...,y_{e−1} for Y in one right shift block of length e. For a regular slab (A0,B0),

    x_(t+1) − y_t A0 = c_t,
    x_t − y_t B0 = d_t,          0<=t<e.

For B0 invertible choose x_0=0, compute T=B0^-1 A0, and

    x_(t+1)=x_t T + c_t−d_t T,
    y_t=(x_t−d_t) B0^-1.

For A0 invertible choose x_e=0, run backward with T=A0^-1 B0,

    x_t=x_(t+1) T + d_t−c_t T,
    y_t=(x_(t+1)−c_t) A0^-1.

Our slabs have B0=I (finite) or A0=I (infinite), but the displayed formulas verify signs and the general invertible-coefficient case. These exact affine recurrence solutions always work, including e=0 where no equations occur and the lone row can be zero.

Naive one-row-at-a-time recurrence would cost O(N³). Instead for each slab concatenate the rows of ALL right chains, oriented forward or reversed for the respective formula, with independent zero starts. Total nontrivial rows <=N. Compute h_t=c_t−d_tT (or d_t−c_tT) simultaneously in one matrix multiplication. For the sequence within chain define

    H^(s)_t = sum_{j=0}^{2^s−1} h_(t−j) T^j

with zero outside its own chain. Compute powers T^(2^s) by repeated squaring. Update

    H^(s+1)_t = H^(s)_t + H^(s)_(t−2^s) T^(2^s),

with a literal shifted-row bank of at most N rows, zeros when the referenced row crosses a chain start. There is one rectangular multiplication padded to N per level, all shifts and additions O(N²), O(log N) levels. For length e<=N, final H_t gives the exact prefix recurrence values x_(t+1) (and reverse for the other orientation). The Y bank from the displayed equation uses one further matrix product. No dependence on number of chains beyond row budget. This computes all R-G crossing subblocks at soft O(N^a). For G-L, transpose (1), exchange unknown roles X'=Y^T,Y'=X^T and negate RHS; this becomes the same right-versus-regular problem on A0^T,B0^T. Transpose outputs back and exchange roles. Same complexity and exactness.

### 4.2. Right shift versus left shift: scalar grid paths

For a right length e and left length h, unknown X has dimensions (e+1)×h, Y e×(h+1). Since A_L=[0;I_h], B_L=[I_h;0], (1) reads in zero-based indices

    X_(t+1,j)−Y_(t,j+1)=C_(t,j),
    X_(t,j)−Y_(t,j)=D_(t,j),      0<=t<e, 0<=j<h

where C,D already denote the desired signed RHS. For j<h−1 eliminate Y to obtain

    X_(t+1,j)−X_(t,j+1)=C_(t,j)−D_(t,j+1).

This is a disjoint family of path recurrences along anti-diagonals of the rectangular X grid; set a starting endpoint of each path zero and propagate. There are no cycles, because each edge increments t and decrements j. It fixes all required differences, with remaining isolated cells zero. Then set Y_(t,j)=X_(t,j)−D_(t,j) for j<h and Y_(t,h)=X_(t+1,h−1)−C_(t,h−1). The other first equations hold by the recurrence. When e or h=0 no nontrivial equations, choose zero matrices. Cost O((e+1)(h+1)), summed over all right and left blocks at most O(N²) by the total source/target dimensions. This solves the last crossing regardless of the two earlier solutions, including their extra RHS product. No nonfield division, polynomial inverse or compatibility oracle used.

Finally U=(U0 times regular basis changes) Q and V=(V0 times regular basis changes) L implement the actual canonical pair. Return them and optionally their exact inverses; two dense identity product tests and ordinary rank tests give explicit certificates in O(N^a). This certifies strict equivalence, not merely block-size lists or numerical approximate decoupling. The entire field-operation count soft O(N^a) sums a fixed number of fast kernel, rank and Frobenius subroutines, and logarithmically many bounded-dimension products.

## 5. Scope and bounded primary comparison

The classical KCF and regular finite/infinite split are standard. Storjohann–Villard, *Computing the Rank and a Small Nullspace Basis of a Polynomial Matrix*, ISSAC 2005 (author report RR2005-03 §2, https://cs.uwaterloo.ca/~astorjoh/RR2005-03.pdf), explicitly reports the then-best O(m²n) field operations for KCF and distinguishes its own small nullspace basis from the stronger minimal-basis problem. Fast computation of polynomial minimal nullspace bases alone is already solved by Zhou–Labahn–Storjohann (ISSAC 2012), and invariant-factor/Smith/determinant algorithms similarly provide many invariants at fast arithmetic cost. This paper does not claim to invent fast computation of these invariants separately. The new algorithmic question here is cost of constructing the **constant strict equivalences** for the whole pencil, not polynomial unimodular equivalence of a polynomial matrix or recovering only degree lists. Classical Beelen–Van Dooren, *An improved algorithm for the computation of Kronecker's canonical form of a singular pencil*, LAA 105 (1988), 9–65, describes O(m²n) computation of the Kronecker structure using unitary staircase transformations. No numerical stability comparison is asserted. Noferini–Van Dooren, *On computing root polynomials and minimal bases of matrix pencils*, LAA 2023, DOI 10.1016/j.laa.2022.10.025, uses staircase structure for root polynomials/minimal bases. The recent rank-updating minimal-index work, *A rank-updating technique for the Kronecker canonical form of singular pencils*, Appl. Numer. Math. 2025, concerns numerical index computation, as distinct from our complete explicit strict transforms. Karathanasi–Karampetakis (IMA J. Math. Control Inform. 37(3), 2020, DOI 10.1093/imamci/dnz031) also constructs strict transformation matrices, for full-row-rank pencils; we do not attribute generality or a matrix-multiplication complexity bound to this special-input method. Generalized pseudospectral shattering FoCM2024 is a backward approximation algorithm, not this exact arbitrary singular pencil task. A focused primary search for a matched soft-O(N^a) algorithm constructing full constant strict equivalences has not yet located one; further primary and adversarial audits required and no absolute priority claim.

This is a general dense algebra reduction to matrix multiplication over the base field, not new omega, not bit-complexity/conditioning bound for rationals, and not a practical floating-point KCF routine. No release.
