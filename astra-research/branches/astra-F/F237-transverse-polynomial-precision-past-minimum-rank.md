# F237 — Polynomial p-adic precision beyond minimum rank on a transverse chart

**Claim.** Let T be an integer n×n×m tensor. Fix a prime p, r=n+s with 1≤s≤n/3, and a base linear combination A of the slices which is invertible modulo p. A proposed r-slot formula modulo p^k must have *all* r decoder scalars at A units modulo p. Put N_i=adj(A)B_i for the original slices; the three indices 1,2,3 below can be any nominated distinct indices. Suppose the following **residue-field** hypotheses hold:

* For each pair ij of the triple (1,2,3), and of every triple (1,2,i) for i≥4, rank [N_i,N_j] = 2s modulo p.
* The sum of the images of any two commutators in each such triple has dimension 3s modulo p.

Then a polynomial in the integer input bit length (also in n,m,s and the given A's bit length) suffices for k: existence of the stated formula at such precision implies existence over Z_p with all its original factors preserved modulo p. This covers genuinely overcomplete charts up to r=4n/3. It does NOT prove a uniform precision bound for nontransverse overcomplete charts, arbitrary tensors, or even all fixed-slack n+1 tensors. The leading-unit condition concerns each trial decoder, not just det A. It is not automatically satisfied over a small residue field. The effective input includes A and the chart indices; they do not depend on k.

The field version of the commutator extraction is essentially Koiran's commuting-extension algorithm, [arXiv:2401.01302](https://arxiv.org/abs/2401.01302), Thms. 1/11/13. The result here is the **uniform p-adic finite-precision transfer across the overcomplete chart**: no invocation of a field theorem on a nonfield; the factors are recovered integrally with prescribed residues via the exact rational extension. The same proof works with normalization/height over a fixed unramified field, but base descent in that case is not asserted here. No priority claim is made.

If A is itself one of the explicit input slices, omit it from the commutator tests: its normalized slice is det(A) times identity, so its extension is prescribed to be det(A) times the enlarged identity, and its decoder follows from the same reconstruction. Equivalently one can take the input to be an explicit unit reference slice A and a list of other slices. The independent replays in f237-replay/ use this equivalent convention.

## 1. Approximate formula -> approximate split commuting extension

Over R=Z/p^k, write B_i=L diag(c_i) R0, with dimensions n×r, r×n for L,R0. Define c_A by the same combination. Then U=A^(-1)L diag(c_A), V=R0 satisfy UV=I_n, and A^(-1)B_i=U diag(c_i/c_A) V. Both the image of V and the kernel of U split R^r, and the latter is free of rank s. Indeed the split surjection U has a unit n-row/column minor; elimination explicitly gives a free basis of its kernel. If W=(V|a kernel basis), set

    Z_i = W^(-1) diag(det(A) · c_i/c_A) W .

The upper-left block of Z_i is N_i. All Z_i commute and are simultaneously diagonal modulo p^k. Write the other blocks X_i,Y_i,D_i (upper-right, lower-left, lower-right). Then

    K_ij = [N_i,N_j] = X_j Y_i - X_i Y_j,
    X_j D_i - X_i D_j = N_i X_j - N_j X_i.

Thus K_ij factors with at most 2s columns, and the joint image of any two K from a triple factors with at most 3s columns. All larger minors vanish in R by Cauchy–Binet. The integer K_ij have entries bounded by H0=2n(max(1,|entries of N|))². If p^k>(n max(1,H0))^n, every allegedly vanishing larger minor is exactly zero over Z, by Hadamard. Since the requisite smaller minors are units, all these ranks over Q now equal their mod-p values.

## 2. Rational chart extraction with **unit pivots**, even on an approximate input

Over R, each relevant [X_i X_j] has a unit size-2s minor, and the corresponding stack of Y blocks a unit size-2s minor: reduce the displayed factorization of K_ij to Fp and use rank 2s. Likewise each relevant [X_i X_j X_l] has a unit size-3s minor. The upper image of K_ij is exactly the image of [X_i X_j] over R: the stacked Y coefficients are split surjective. Thus the intersections of the two K-images with common i equal the image of X_i, by split injectivity of [X_i X_j X_l]. This also proves each individual X_i column bank and Y_i row bank has a unit minor.

Compute rational bases S_i of these intersections as follows. Select unit minors in the integer K_ij and use their columns as bases. Their concatenation has the same exact and residue ranks by §1, so ordinary elimination on a unit minor yields its relation kernel, preserving reduction at **every** precision. The kernel consists of pairs of column coordinates giving the same vector (minus sign on the second bank); applying the first coordinates to the first bank yields a basis of the intersection. Its columns are independent even modulo p, by the same dimension and split-injectivity. For i≥4 use the triple 1,2,i; for i≤3 use 1,2,3. We can conjugate the approximate extension by block diag(I_n,G) with G invertible so that X_1=S_1 in R. This leaves its upper-left block and normalized input tape unchanged, because the conjugation acts on the complement only.

Compute candidate rational blocks using these rules:

* For ij=12,13,23, solve K_ij=S_i a_ij+S_j b_ij on any 2s rows of [S_i S_j] giving a unit pivot. This need NOT be a globally consistent equation over Q at this stage. In R it is consistent because [S_i S_j] spans the appropriate image. Thus the solved terms agree modulo p^k with the gauged approximate blocks.
* Recover Y_2=−a_12, solve X_3Y_2=S_3 b_23, recover Y_1 from X_3Y_1=S_3 b_13, set Y_3=−a_13, solve X_2Y_3=−S_2 a_23. Use a unit column minor for a Y-bank equation, and a unit row minor for an X-bank equation. Each exists because the earlier solutions agree with the approximate extension at every entry modulo p^k.
* Solve X_3D_2−X_2D_3=N_2X_3−N_3X_2 on unit pivot rows, then X_2D_1−X_1D_2=N_1X_2−N_2X_1 for D_1 on unit pivot rows of X_2.
* For each i≥4 independently, solve K_1i=S_1 a_1i+S_i b_1i on pivot rows, set Y_i=−a_1i and solve X_iY_1=S_i b_1i. Then use X_iD_1−X_1D_i=N_1X_i−N_iX_1 on unit pivot rows of X_1 to get D_i.

Each candidate block agrees modulo p^k with the corresponding approximate block: induction using unit pivots at every move. We never infer exact consistency of a discarded equation from residual-field data alone. That issue is resolved instead by the exact diagonalization test in §3. Only a fixed depth of rational linear-algebra operations is used (extra slices attach directly to the anchor pair, not in a long chain). Every output is p-integral, since all divisions are by units. The integers in reduced numerators and denominators have polynomial bit length: every solve is a Cramer determinant ratio of dimension ≤2n after one outer denominator clear; the common denominator for any polynomial-size matrix is bounded by the product of its entry denominators; Hadamard bounds determinants and matrix products. Iterate this polynomial bound through the fixed number of stages. Unit pivot choices are determined by the residual data, not by high digit approximations. The resulting matrices are denoted Z_i^*.

## 3. Apply the minimal-length precision theorem at the extension dimension

Let d be the product of denominators of entries of all Z_i^*, a p-unit positive integer. The integer matrices d Z_i^* have a polynomial bit-height H*=max(1,max abs entries). Modulo p^k they are simultaneously diagonalizable by the same gauged trial basis as the approximate extension. If

    p^k > (2 r H*)^(2 r²),

F235 (applied to the identity slice in dimension r) gives simultaneous diagonalization over Z_p, with an eigenbasis P agreeing modulo p with the supplied trial basis. The latter residue preservation is exactly the F235 proof using commuting spectral projectors applied to the trial columns (also explained in F236). This does not assume the rational candidate already commutes: the F235 precision argument forces it. Upper-left compression yields

    N_i = U* diag(lambda_i/d) V*,

where U* is the first n rows of P and V* the first n columns of P^(-1). If g_j is any unit lifting the supplied trial c_A,j mod p, set
    L*=A U* diag(g)^(-1),  R*=V*,  c_i^* = diag(g) lambda_i/(d det A).
Then these banks exactly reconstruct B_i over Z_p and have the prescribed residue factors. In particular complement conjugacy in §2 has no effect on the n retained rows/columns. A smaller formula cannot meet the saturated 2s commutator profile on this chart; the theorem does not require that any arbitrary smaller formula normalize at the same A.

Both displayed thresholds have polynomial bit bounds (use a uniform bound on the candidate output of §2 across all unit pivot choices). H* itself can be computed without any formula: the gauge and all pivots depend on input residue and on a fixed deterministic ordering. Thus there is a concrete, inspectable sufficient precision for each transverse input; no hidden growth with the requested k. This theorem concerns integral formulas and retains mod-p slots, not the entire mod-p^k tape. No publication.
