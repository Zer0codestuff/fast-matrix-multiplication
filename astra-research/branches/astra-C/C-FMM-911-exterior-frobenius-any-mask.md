# C911 · Intrinsic exterior-Frobenius lower bound for every output mask

Fix a field F of positive characteristic p, a nonempty simple bipartite graph G=(I,J,E), and independent width-w vectors at all physical vertices. The exact masked tensor asks for the dot products on all e=|E| edges. For $w\ge p+1$, write R for its exact ordinary rank and $d=R-e$. Then
$$
   \binom d p\ \ge\ e.
$$
For $p=2$ the stronger bound is $\binom d2\ge e+\binom w2-w$, by the sharper compound intersection in C897 and B's MULTILANE-PRIVATE-EXTERIOR-CORRECTION.md. In particular every ordinary integral or signed-ternary circuit works modulo 2 and for width at least three has excess $\Omega(\sqrt e)$ over the e-output flattening. This is now **intrinsic exact rank**, not a black-box restriction or a private-bank hypothesis. It is not a border-rank bound, not claimed sharp for this graph, and says nothing about rational/complex circuits without a compatible reduction.

The two changes from C897 are (i) projection onto every actual physical edge works even when edges share rows and columns, and (ii) in characteristic p use exterior p-th power and squarefree degree-p features instead of the second compound.

## Edge-block identity and common feature coordinates

Let a formula of r working products express all e outputs. Its e-by-r output routing W has full row rank: the e output matrices in the A–B pairing have distinct nonzero support blocks, and hence are independent. Regard each gate's rank-one A–B dyad as one column of a linear map on $F^r$. For edge i let $D_i:F^r\to\operatorname{Mat}_w(F)$ project that dyad to the width-w block of i. All $D_i(e_j)$ have rank at most one, even if variable factors mix different physical vertices arbitrarily. The coefficient identities say literally
$$
    D_i(W^{\mathsf T}e_\ell)=\delta_{i\ell}I_w .
$$
No condition on products at off-mask blocks is needed and edges can share either vertex.

Choose e coordinate indices on which $W^{\mathsf T}$ has an invertible submatrix and let H be the span of the remaining d coordinate vectors. Thus $F^r=\operatorname{im}W^{\mathsf T}\oplus H$. In this chart, for the j-th coordinate vector write the first component as $W^{\mathsf T}(\alpha_{ij})_i$ and the remaining component with H-coordinates $x_j$. Linearity gives
$$
     D_i(e_j)=\alpha_{ij}I_w+M_i(x_j).
$$
Every $M_i$ of a standard H-basis vector has rank at most one, since it is the image of the corresponding nonpivot gate. The e linear rows $(\alpha_{ij})_j$ are independent (they are the split-coordinate projection on $\operatorname{im}W^{\mathsf T}$). Consequently their Frobenius p-th powers are independent over F as witnessed by any nonzero e-by-e minor; F need not be perfect.

## Squarefree compound and extraction

Let $\Omega=\wedge^p F^w$ and $\rho_p(X)$ be the sum of applying X to one of the p wedge factors while leaving the others unchanged. The homogeneous degree-p map
$$
   x\mapsto \bigwedge\nolimits^p M_i(x)
$$
uses only **squarefree monomials**. To verify this without any polarization denominators, write $M_i(x)=\sum_a x_a u_a v_a^{\mathsf T}$ with zero allowed; apply the usual Cauchy–Binet formula to each p-minor as $U\operatorname{diag}(x)V^{\mathsf T}$. Thus the compound map is linear on the $\binom d p$ squarefree features $f(x)=(\prod_{a\in A}x_a:|A|=p)$. Call this induced linear map $L_i$.

For a rank-one matrix $D$ and scalar z,
$$
  \bigwedge\nolimits^p(D+zI_{\!w})
          =z^p I_\Omega+z^{p-1}\rho_p(D),
$$
because two factors in the one-dimensional image of D have zero wedge. Also $I_\Omega\notin\operatorname{im}\rho_p$: if $\rho_p(X)=I_\Omega$, then the sums of the p selected diagonal entries of X would all be 1. Comparing p-subsets differing by one element (possible since $w\ge p+1$) forces all diagonal entries equal. In characteristic p their p-fold sum is 0, contradicted by 1. These arguments use a fixed basis and no eigenvalue splitting.

Let $\mathcal E$ be the span of all squarefree feature vectors $f(x_j)$. By applying the above expansion with $D=D_i(e_j)$ and $z=-\alpha_{ij}$, and then a functional modulo $\operatorname{im}\rho_p$ taking $[I_\Omega]$ to 1, each $L_i$ extracts $(-\alpha_{ij})^p$. Independence of those e evaluation rows forces $\dim\mathcal E\ge e$. This proves the general characteristic-p bound.

## Width term: wedge-basis witnesses in the quotient

Put $U=\operatorname{im}\rho_p+F I_\Omega$. Since $\rho_p(I_w)=pI_\Omega=0$, $\dim U\le w^2$. Modulo U, each $L_i$ vanishes on $\mathcal E$. Fix one edge i. Its gate dyads span a space containing $I_w$ by the coefficient extraction above. Cauchy–Binet on a full-rank linear combination selects w dyads $u_jv_j^{\mathsf T}$ with both lists bases. For each p-subset J of these dyads, evaluate $L_i$ on $f(\sum_{j\in J}x_j)$. It is a scalar shift of the sum of those p dyads. Such a shift in general can change the p-th compound by lower-degree terms, so one must **not** quotient it away as for the second compound.

To remove the shifts rigorously, instead extract the coefficient of $\prod_{j\in J}t_j$ in
$$
   \bigwedge\nolimits^p\left(\sum_{j\in J}t_jD_i(e_j)\right).
$$
The expression with $M_i(x_j)$ in place of $D_i(e_j)$ is the same modulo the space generated by compounds involving one or more identity arguments, which at p>2 can have dimension larger than $w^2$. Thus the displayed width term $\binom w p-w^2$ is presently proved **only for p=2**. For p>2 the certified universal statement in this note is precisely $\binom d p\ge e$; no quotient-rank estimate for the additional width is claimed. This is a deliberate guard against overextending the second-compound proof.
