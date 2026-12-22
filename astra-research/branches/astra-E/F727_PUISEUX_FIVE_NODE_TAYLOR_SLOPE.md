# F727. A moving-quotient obstruction to nonlocal five-node degenerations

Private mathematical checkpoint. For the triangular width-t tensor

    (a x + b y + d w, c x + d y, c w),

the following is a lower bound for a constrained architecture, not for general border rank. Take all entries of x,y,w in a common t-dimensional width space W. Let z_i be the five distinct fifth roots of unity and restrict the first factors to the five packets

    ε² a + ε² z_i b + z_i² c + z_i³ d.

Within a packet allow any paired matrix Q_i, over the fraction field of a DVR containing the constant field, with ε of positive valuation. Assume P_i=ε² Q_i regular and the tensor sum tends to the given target (equivalently all coefficient errors have positive valuation). This allows arbitrarily ramified Puiseux arcs and nonlocal mixing. Then

    Σ rank(Q_i) ≥ 4t + ceil(t/5).

This replaces the integral-Taylor 4t+ceil(t/41) of F726. Distinct fifth roots and 5 invertible are sufficient; the statement extends through ground-field extension to reach the roots. Section 5 gives a general five-pencil form and precisely states its scope.

## 1. Leading spectral decomposition

The four moments of P_i at ε=0, with exponents 0,1,2,3, respectively equal the top-x identity, top-y identity, 0, and 0. Fourier inversion, with the remaining kernel sequence z_i, gives

    z_i^(-1) P_i(0) = e_top ⊗ [(z_i^(-1)/5)I,(z_i^(-2)/5)I,0] + Z.

For each i let K_i⊂W* be the kernel of the top output rows of P_i(0), i.e. the forms v for which v^T P_i(0)|top=0. Each K_i lies in a distinct eigenspace of the transpose of Z_top,x, because its eigenvalue is −z_i^(-1)/5. Hence the K_i are in direct sum. Extend them to a direct sum decomposition of W* and use the dual basis to identify W with the sum of corresponding W_i of dimensions d_i=dim K_i, and a remainder W_* of dimension e=t−Σd_i. Use the same coordinates on input and output width spaces. Write D=Σ d_i and G=⊕ W_i.

In the top rows of W_j, P_i(0) has only x,y columns of W_j, with coefficients

    A_ij=(1−z_i/z_j)/5, B_ij=(z_i^(-1)−z_i z_j^(-2))/5.

This follows from all three defining equations of K_j; at i=j both coefficients vanish. For i≠j, A_ij≠0 and B_ij/A_ij=z_i^(-1)+z_j^(-1).

Set r_i=rank Q_i over the fraction field. Put σ_i=r_i−(t−d_i)≥0 from the top rows, and u=Σr_i−4t. Then Σσ_i=u−e, in particular e≤u.

## 2. Rank-controlled residual and a regular gauge

For each i pivot on top rows in G_i=⊕_{j≠i}W_j and their matching x columns. The minor is a unit. Gaussian elimination over the DVR gives

    P_i = U_i V_i + R_i,

where V_i is the whole array of pivot rows of P_i, U_i has identity on the pivot rows, and rank R_i=r_i−(D−d_i)=e+σ_i. The size-zero pivot simply gives R_i=P_i. All factors are regular by the unit minor. Superscript g denotes projection onto good top rows G, superscript 3 onto third output W. With E_i=U_i^g:G_i→G, the leading E_i is the natural inclusion.

For each j with d_j>0 select any i_j≠j. Choose H:G→W regular with

    H E_{i_j}|W_j = U_{i_j}^3|W_j

simultaneously. Indeed the columns E_{i_j}|W_j assembled over j form a matrix reducing to I_G, so admittable invertible over the DVR; multiply the analogous array of U_i^3 by its inverse.

Let S be the sum of images of R_i^3−H R_i^g over the fraction field. Each image is a left linear projection of R_i, hence

    dim S ≤ Σ(e+σ_i) = u+4e ≤ 5u.

S intersected with W over the DVR is saturated: the quotient is torsion-free, hence free, so this is a direct summand. Choose a regular quotient π:W→free module with kernel that summand. Its residue still has rank t−dim S. We now have exact equations

    π(P_i^3−H P_i^g)=Δ_i V_i,
    Δ_i=π(U_i^3−H E_i),
    Δ_{i_j}|W_j=0.

The basis choice in the quotient and the gauge H may move with ε. No division by a nonunit is used in their matrix coordinates.

## 3. Moment map has a unit left inverse on the gauged columns

In the x,y input columns, the c and d coefficients of both the good top and the third output are zero at the target. Thus, for k=2,3,

    Σ_i z_i^k Δ_i V_i|_(x,y) = o(ε²),

where o(ε²) means entrywise valuation strictly greater than 2 val(ε). Consider the regular coefficient map here on the full array of Δ_i satisfying its exact zero-column gauge. We show the reduction is injective, even keeping only the good x,y input columns.

With j fixed, its reduction for terms i≠j is given by the four moment rows z_i² A_ij,z_i³ A_ij,z_i² B_ij,z_i³ B_ij. The first three span the rows with powers 1,2,3 weighted by nonzero A_ij, since B_ij/A_ij=z_i^(-1)+z_j^(-1). Those three Vandermonde moments of four distinct nonzero z_i have rank 3. Their kernel on the original Δ_i,j coordinates is exactly the constant sequence: the constant sequence satisfies them because all sums Σ_i z_i^k(1−z_i/z_j) vanish for k=1,2,3, and i=j contributes 0. The fourth row kills that constant as well. The gauge at i_j excludes it, giving injectivity independently on every j. This includes the case G=0 by the empty-matrix convention.

A full-column-rank reduction yields a regular left inverse, by choosing a unit minor. It follows that every Δ_i=o(ε²). This argument involves no integral Taylor index and survives any ramification.

## 4. Contradiction on the w input

The V_i are regular. Their w moments therefore give

    Σ_i z_i² Δ_i V_i|_w = o(ε²).

But after division by ε² this must reduce to the residue of π composed with I_W: the c coefficient on w is zero in the top output and I_W in the third output. The residue of π is surjective, so it can be zero only if dim S=t. Therefore t≤dim S≤5u. Summing ranks of the five Q_i is a lower bound on the number of ordered bilinear products in these packets, independent of how each Q_i is decomposed.

## 5. Coefficient-stable generic five-form version

Replace z_i data by fixed columns (a_i,b_i,c_i,d_i) of a 4×5 coefficient matrix M, using first factors ε² a_i a + ε² b_i b + c_i c + d_i d. A sufficient condition for the same conclusion is the following explicit finite test:
- M has rank 4; let λ span its kernel and assume λ_i≠0 for all i.
- Solve M A=e_a and M B=e_b. Require A_i/λ_i to be pairwise distinct.
- For each j, set A_ij=A_i−λ_i A_j/λ_j and B_ij=B_i−λ_i B_j/λ_j. On i≠j the 4×4 array with four rows c_i A_ij,d_i A_ij,c_i B_ij,d_i B_ij must have rank 3.

The definitions are independent of adding a multiple of λ to A or B. Indeed the leading affine solution is P_i(0)=e_top⊗[A_i I,B_i I,0]+λ_i Z by the same four moment equations. This gives exactly the spectral decomposition in §1, followed by the same residual and gauge in §2. Use c_i,d_i as weights in §3. The four rows annihilate the constant sequence by M A=e_a, M B=e_b, M λ=0, and rank 3 gives its uniqueness. Finally use the c_i moment in §4. The tests form a nonempty Zariski-open condition: for example the displayed root-of-unity pencil passes it (in characteristics other than 5). This does not claim that a general border algorithm can be put in that open pencil, that first factors may separate further within packets, or that higher-order poles or exceptional pencils obey it.

Comparison: the general masked tensor has all-characteristic border lower 4t+1 from F718; F722 provides a border-five one-cell witness. The result here has a stronger slope only inside the stated packet architecture. It neither settles its true asymptotic border slope nor affects unrestricted <2,2,t> directly.
