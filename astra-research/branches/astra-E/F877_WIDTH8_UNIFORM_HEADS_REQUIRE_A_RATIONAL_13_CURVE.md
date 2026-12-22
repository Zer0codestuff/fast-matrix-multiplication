# F877. Width eight at the double-pole boundary forces uniform heads onto a (1,3) curve

Private conditional theorem, **not** unrestricted border 25. Suppose a (3t=24)-term full width-eight arc has error order (m>0), maximum pole (P=2m), and its primitive short residue heads in the determinant quadric satisfy the following precise general-position condition: *any nine evaluations on (H^0(D,O_D(2,2))) are independent*. Then:

* ALL 24 labels have pole (2m).
* The 24 short residue heads lie on a smooth rational curve in (D\simeq P^1\times P^1) of bidegree ((1,3)) or ((3,1)). Equivalently their (O(2,2)) embedded points lie on one rational normal degree-8 curve.
* In particular a generic uniform list of 24 points on this quadric cannot occur at this double-pole boundary. A simple exact falsifier of the permitted chart is evaluation rank >17 in bidegree ((4,4)). The hypothesis says nothing about coalesced heads or poles above (2m).

This strengthens the boundary analysis of F876 to a concrete geometric classification. We use only elementary linear algebra for the short product-space argument; the relation to known critical product-space equality results is documented below.

## 1. Every label is maximal and every 16-label complement is extremal

Let (C_2\subset k^{24}) be the quadratic evaluations normalized as in F876. F851 gives rank-one residue heads, so their quadratic evaluations are exactly those of (O_D(2,2)). The dimension is nine by the hypothesis. On any subset of at least nine labels this space remains dimension nine and uniformly interpolates. By F876 `h≥2t=16`, then `h≥2t+9−1=24`; hence (H) is the entire label set. Also its fixed matrix R has no zero row or column: deleting such a label does not change any nullities, so the same bound would contradict having 23 remaining labels.

For every set Z of eight labels choose (q_Z\in C_2) agreeing with the normal jet values κ there. Let (e_Z\in C_2) be a nonzero vanishing direction on Z. It is nonzero at all 16 other labels, by the nine-wise hypothesis. On (S=Z^c), the equality case F876 §3 applies with (t=8). In particular
[
  \operatorname{rank}R_{SS}=8,\qquad
  R_{SS}\operatorname{diag}(e_Z|_S)R_{SS}=0.                         \tag{1}
]
For each pair (i,j), choose nine labels J excluding (i,j). The directions (e_Z) for (Z=J\setminus\{z_0\}\), (z_0\in J), form a basis, since evaluation on J is an isomorphism. For each of these directions the corresponding full entry ( (R\operatorname{diag}(e_Z)R)_{ij}) agrees with (1), as the deleted coordinates have coefficient zero. Accordingly
[
                  R\operatorname{diag}(q)R=0\quad(q\in C_2).       \tag{2}
]
The constant vector is present, so (R^2=0). The other equality in F876 §3 additionally gives (R\operatorname{diag}(\kappa)R=R): on each S complete its D to the full `κ−q_Z` (zero on Z) and use (2). This second equality is not needed for the curve classification, but its preservation matters in the control below.

## 2. Two orthogonal growth spaces of dimension eight

Write a full rank factorization (R=UV^T), with (U,V) each a 24×r matrix of full column rank. Denote their column spaces by (L,M\subset k^{24}). They are fully supported (R has no zero rows or columns). From (2),
[
                       C_2\cdot L\perp M,
                \qquad C_2\cdot M\perp L,                           \tag{3}
]
where the dot spans pointwise coordinate products. The equality block gives (r\ge8), while (R^2=0) gives (r\le12).

Choose an information set of size r for L and eight labels Z outside it. Multiplication by (e_Z) is injective on L (it is nonzero on the information set), giving r dimensions of (C_2\cdot L) vanishing on Z. On the other hand projection of (C_2\cdot L) to Z is onto: choose one vector of L nonzero in all coordinates, possible over the infinite field by full support, and use surjective evaluation of (C_2) on eight labels. Consequently \(\dim(C_2\cdot L)\ge r+8\), and (3) gives (r+8\le24-r). So (r=8) and both spaces in (3) have dimension 16. In particular (1) means that restrictions of BOTH L and M to any 16 labels are injective. This also follows directly by factoring (R_{SS}=U_S V_S^T) of rank eight. There is no assumption here that either space already has maximal distance.

## 3. Shorten on seven labels, obtaining compatible degree-seven Vandermonde lists

Now delete any seven labels Z and let (S=Z^c) (17 labels). Let (C_{2,Z}) be the space of quadratic evaluations vanishing on Z, restricted to S. It has dimension two and all its two-column restrictions are invertible, again by the nine-wise hypothesis. Choose two independent vectors (a,b) of it with all entries nonzero. The ratios (b_i/a_i) for (i\in S) are pairwise distinct; put (T=\operatorname{diag}(b_i/a_i)).

As projection of (C_2\cdot L) onto Z is surjective, its subspace vanishing on Z has dimension nine. Therefore
[
             \dim(L_S+T L_S)=\dim(C_{2,Z}\cdot L_S)\le9.
]
It cannot be eight: (L_S) has dimension eight, and a nonzero T-invariant space for diagonal T with distinct entries contains a coordinate vector (apply spectral projectors). But (L_S) contains no coordinate vector because a preimage would vanish on the other 16 labels, contrary to (1). Thus the dimension is precisely nine. The same holds for (M_S).

Elementary dimension-one growth lemma used here: for (T\) diagonal with distinct nonzero entries and a space (F\) of dimension r containing no coordinate vector, if `dim(F+TF)=r+1`, put (F_j=F\cap T^{-1}F\cap\cdots\cap T^{-j}F). Imposing the next condition on (F_j) adds at most one linear equation, because (T^j F_j\subset F) and (F\cap T^{-1}F) has codimension one in F. A nonzero equality (F_j=F_{j+1}) would make (F_j) stable under T and hence contain a coordinate vector. Therefore (F_{r-1}) is a line. Its generator (g\) satisfies (g,Tg,\ldots,T^{r-1}g\in F), and they are independent: a relation of smaller degree would give a nonzero T-stable subspace spanned by those powers. This gives a degree-(r-1) Vandermonde representation; (g) has full support whenever F does. Thus (L_S,M_S) are both weighted degree-7 evaluations on the SAME parameters (b_i/a_i).

## 4. Patch, dualize, and use the defining quadrics of the embedded surface

Fix global bases of L and M. On each S, their nonzero generator columns as projective points lie on rational normal curves in (P^7). If two seven-label deletions differ in only one label, their complements have 16 common positions, of distinct parameters. The curves for L in those charts coincide: every defining Hankel quadric of the first curve restricts to a degree-14 polynomial on the second and vanishes on 16 distinct points, hence vanishes identically; the Hankel quadrics cut out the rational normal curve. The same holds for M. The graph of seven-label deletions by single exchanges is connected, so the global curve for each is fixed. Furthermore the identifications of the two curves via their common Vandermonde parameters agree on neighboring S: each is an isomorphism of rational curves and they agree on ≥3 distinct shared points. Thus there is one global parameter sequence, with all 24 entries pairwise distinct since every pair appears in some S, for both L and M. Independent nonzero coordinate weights are allowed.

Their pointwise product space is therefore weighted degree-14 evaluations (dimension 15), and `C_2=(L\cdot M)^⊥` by (3) and dimensions. This dual is weighted degree-8 evaluations on the same sequence. For an explicit check, choose the parameter origin at infinity away from the finite list, use distinct finite (\alpha_i), and put (P(x)=\prod_i(x-\alpha_i)). If (w_i\) are the degree-14 weights, dual weights ( (w_i P'(\alpha_i))^{-1}) work by Lagrange interpolation: `sum f(α_i)/P'(α_i)=0` for degree (\le22), the missing top coefficient in interpolation. This proves the duality over all characteristics.

The columns of (C_2) are exactly the (O(2,2)) images of the short heads, so they lie on a rational normal degree-8 curve in (P^8). In (P^8) the image of (D) is cut out set-theoretically by quadrics: express a point as a 3×3 matrix of the two quadratic Veronese factors, impose all rank-one minors, and impose the binary conic equation on each row and each column. A nonzero row and column of a rank-one matrix give membership in those two conics. Every such quadric restricts on the degree-8 curve to degree 16 and vanishes at 24 distinct positions. Hence the entire curve lies on the embedded surface. Its inverse image is smooth rational, with bidegree ((a,b)) satisfying (2a+2b=8). Both a,b are positive (an integral reduced ruling has the other degree one, not four), and genus ((a-1)(b-1)=0) gives precisely ((1,3)\) or ((3,1)\). Equivalently the square of (C_2) has dimension 17, whereas the square consists of evaluations of (O(4,4)), since products of bidegree (2,2) monomials span that entire bidegree.

## Adversarial controls and literature

* A rational control of an *excluded* general-position list is ((x_i,y_i)=(i,i^5)) for (i=1,\ldots,24\) over Q. Its bidegree (2,2) evaluation uses the nine distinct powers of x of degrees (0,1,2,5,6,7,10,11,12); any nine positive distinct nodes give a nonsingular generalized Vandermonde matrix by Descartes' rule of signs (or Rolle plus induction). Bidegree (4,4) evaluations include all powers 0..24, so their rank is 24. The control demonstrates a genuine excluded open-type case, not a purported tape.
* Conversely ((x_i,y_i)=(i,i^3)) gives the permitted (3,1) geometry, degree-8 evaluations and degree-16 square. The **abstract** common-pencil identities themselves are consistent on this curve. Take L degree-7 ordinary evaluations, M weighted degree-7 with weights (1/P'(i)), and let (\kappa_i=i^{16}). For evaluation bases (U,V) one has (V^T\operatorname{diag}(q) U=0) whenever q has degree ≤8. But (J=V^T\operatorname{diag}(\kappa)U) is invertible: in zero-based monomial bases the entries with row+col<7 vanish by Lagrange, and the antidiagonal row+col=7 is one, forcing a nonzero determinant. Put (R=U J^{-1}V^T); then (R(D_\kappa-D_q)R=R), and ( (D_\kappa-D_q)R) is an idempotent of rank eight (the product factors have the invertible middle pairing). Therefore every pencil matrix in (1) has nullity eight. This is a falsification of any claim that the abstract pencil obstruction excludes the exceptional curve; it does not realize any R from an actual MM arc.
* Known product-space precursor: Mirandola–Zémor, *Critical pairs for the Product Singleton Bound*, arXiv:1501.06419, especially their dimension-two growth Lemma 4.4 and general equality theorem. Section 3 gives directly the special elementary argument used here, including over an infinite algebraically closed field, and sections 3–4 use the concrete overlap of 17-position punctures. Their theorem does not by itself yield these hypotheses from matrix multiplication or the curve restriction.

No bridge is assumed from collision-heavy Borel Quot points to these nine-wise independent residue heads. Nor does this remove the (P>2m) region. An unrestricted width-eight statement remains open.
