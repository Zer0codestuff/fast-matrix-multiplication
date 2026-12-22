# F726. Nonlocal slope barrier allowing arbitrary redistribution of the five packet ranks

Private refinement of F725. Applies only to the same five-node interpolation pencil and fixed integer-Laurent pole order as indicated; not an unrestricted border rank claim. It is independent of the finite-palette assumption of F723. Compared with F725, no node is designated exceptional and none of the five packet ranks is bounded individually.

Consider again the triangular masked width-t target
  (a x+b y+d w, c x+d y, c w)
with common a,b,c,d and arbitrary length-t columns x,y,w. Take distinct fifth roots z_i in characteristic zero and force the first factor of every product in packet i to be
  ε²a+ε² z_i b+z_i² c+z_i³ d.
Let Q_i(ε) be arbitrary nonlocal paired matrices on the 3t inputs/outputs, each with integer-order Laurent expansion and valuation at least −2. If the combination tends to the target, then
  Σ_i rank(Q_i) ≥ 4t+ceil(t/41).
All ranks here are over the Laurent field. Thus no rearrangement of the five packets achieves width slope 4 in this pencil with that pole schedule. Leading coefficients, arbitrarily dense mixing, and poles to order 2 are all allowed.

## 1. Spectral decomposition of the leading packets

Set P_i=ε² Q_i regular. The four leading Fourier equations imply
  z_i^(-1) P_i(0) = e_top ⊗ [a_i I,b_i I,0] + Z,
  a_i=z_i^(-1)/5, b_i=z_i^(-2)/5,
with one arbitrary common matrix Z. This is the Fourier inverse with free kernel sequence z_i, since moments 0,1 are the top x,y rows and moments 2,3 vanish at order0.

Let K_i be the kernel of the top-row restriction on the **dual width space**: v∈K_i if its linear combination of the top output rows of P_i(0) is zero. Put d_i=dim K_i. Each K_i is contained in the eigenspace of the top-x block Z_{top,x}^T for eigenvalue −a_i. The five a_i are distinct, so the K_i are linearly independent. Write D=Σ d_i≤t and e=t−D. Use K_i plus a common complement to choose a dual basis and corresponding physical decomposition W=⊕ W_j⊕W_* of dimensions d_j,e (same basis on input and output width spaces).

Write r_i=rank Q_i, σ_i=r_i−(t−d_i)≥0, and u=Σ_i r_i−4t. The inequalities already imply u≥0 and
  Σ_i σ_i=u−e,  e≤u.
In each good top row block W_j, the leading P_i row is zero if i=j. If i≠j it is supported solely on x,y input blocks of W_j, with coefficients
  A_ij=(1−z_i/z_j)/5, B_ij=(z_i^(-1)−z_i z_j^(-2))/5,
  B_ij / A_ij=z_i^(-1)+z_j^(-1).
This follows directly from v Z_{top,x}=−a_j v, v Z_{top,y}=−b_j v, v Z_{top,w}=0 on K_j. In particular no genericity of the leading matrices is assumed.

## 2. Rank-controlled residuals and leading bottom image

At packet i pivot on the leading top-good rows W_j for all j≠i against their corresponding x input columns. This is an invertible pivot of size D−d_i, and determines a rank-(D−d_i) matrix U_i V_i, with identity on the chosen top rows and V_i reproducing those entire rows of P_i. Its residual R_i=P_i−U_i V_i is regular and rank ≤ r_i−(D−d_i)=e+σ_i. Write
  B = Σ_i (e+σ_i) = u+4e≤5u.
There is no need for R_i(0) to vanish. The ranks of its order1 and order2 coefficient matrices are ≤2(e+σ_i), ≤3(e+σ_i), respectively: factor the regular rank-bounded matrix through a rank-(e+σ_i) free module over the DVR by Smith normal form, then expand the products of coefficients.

The bottom two leading row blocks of all P_i are scalar multiples of the corresponding blocks of Z, denoted Z_low. Their collective rank is at most B + min_i(e+σ_i) ≤ 6u. Indeed for any j, use packet j and project its leading row space to the three input blocks (x,y,w) of W_j. The pivot piece at leading order has zero there, so the projection of Z_low has rank≤e+σ_j. Projecting to W_* similarly gives rank≤min_i(e+σ_i). Sum the ranks over the disjoint coordinate bundles. In particular the row3 image of every leading U_i is contained in a common subspace of width ≤6u (the row3 image of Z_low).

Let S be the sum of that leading row3 image and the row3 images of all order1 R_i coefficients, so dim S≤6u+2B. Work in the quotient of the last output W by S. The target row3/w identity in that quotient has rank at least t−(6u+2B).

## 3. Moment cancellation on the quotient

For any good W_j, and i≠j, call G_{i,j} the order1 row3 block of U_i on its pivot coordinates W_j, projected to the quotient by S. Because order0 U_i and order1 residual projections are killed, the order1 row3/x,y c,d moment equations give
  Σ_(i≠j) z_i² A_ij G_{i,j}=0,
  Σ_(i≠j) z_i³ A_ij G_{i,j}=0,
  Σ_(i≠j) z_i² B_ij G_{i,j}=0.
Using the ratio B/A, these are the three Vandermonde moments of A_ij G_{i,j} with powers 1,2,3. There are four columns with distinct nonzero z_i and a one-dimensional nullspace. The constant sequence G_{i,j}=G_j is a solution since A_jj=0 and Σ_i z_i^k(1−z_i/z_j)=0 for k=1,2,3. So the projected sequence is constant.

For i≠j let V_{i,j,w}^{(1)} be the order1 pivot-row/W-input block of V_i attached to W_j. The top output W_j portion of its w moment is exactly that block. At the one nonpivot packet i=j, the corresponding order1 U_i V_i block is zero: those leading top rows of U_i are zero, while all leading V_i w columns are zero. The order1 contribution there is thus a residual of rank at most 2(e+σ_j). Subtracting the top/w c and d negative-order moment conditions shows
  Σ_(i≠j) (z_i²−z_i³) V_{i,j,w}^{(1)}
has rank at most 2(e+σ_j).

At order2, subtract the row3/w c and d moments in the quotient. The required result is the projected identity on width t. Terms from leading U_i are killed by S, and leading V_i w columns were zero. Therefore the main contribution is the sum over j of G_j applied to the preceding moment differences, of total rank at most 2B. The residual order2 terms have summed rank≤3B. Thus
  t−(6u+2B) ≤ 5B,  so t≤6u+7B≤41u.
No numerical optimization or prior-art rank equality is used. Fractional ε orders in this very pencil would require a separate valuation argument; the result is for the prescribed integer Laurent schedule.
