# C1079. A field-rational border separation for all nonsplit quaternion algebras

Let $K$ be any field of characteristic different from two, and $G$ a nondegenerate symmetric ternary form. Let $S_G\subset\operatorname{End}(K^3)$ be the slice space $K I+\mathfrak{so}(G)$. Then:
$$
 \operatorname{rank}_K(S_G)=\operatorname{brank}^{K[[t]]}_K(S_G)
   =\begin{cases}5,&G\text{ isotropic},\\6,&G\text{ anisotropic}.
    \end{cases}
$$
The formal notation means a Laurent sum with coefficients in $K((t))$ approaching the tensor modulo $t$, **without extending the residue field**; it is not the geometric border rank over $\overline K$, which is 5 in both cases. The same 5/6 statement holds for Euclidean/local-field topological border rank over $\mathbb R$ or nonarchimedean local fields of characteristic different from two (including characteristic-zero dyadic local fields). It also applies to ramification preserving $K$ as residue field.

Consequently, a nonsplit quaternion algebra over any $K$ of characteristic different from two has **formal border rank 8 over its own residue field**, though its geometric border rank is 7. Its multiplication with one input restricted to the reduced-trace-zero hyperplane has formal border rank at least 7. This strengthens the known ordinary-rank result of [Lysikov, arXiv:1206.5501](https://arxiv.org/abs/1206.5501) in a different direction, not a new ordinary eight-product algorithm. It specializes to the real statements C1074/C1075 and gives a genuine arithmetic-field distinction.

## 1. Exact rank classification

Use the selfadjoint/skew decomposition relative to $G$. No rank-one line lies in $S_G$, also over the algebraic closure: after multiplying by $G$, symmetrization of a rank-one matrix has rank at most two and is not the zero polynomial quadratic, whereas the only nonzero symmetric part available in $S_G$ is a scalar times the rank-three $G$. A five-term rank decomposition would give a five-dimensional dyad span $W=S_G+KH$ with $H$ a nonscalar $G$-selfadjoint operator. Normalize each dyad by its nonzero coefficient at $H$. Its symmetric quadratic is $G(H-dI)$ for an eigenvalue $d$ of $H$. There are at most two ordered dyads per eigenvalue (the two orders of the two linear factors of this nonzero quadratic; a repeated factor gives one).

Thus five distinct dyads require three different roots $d_1,d_2,d_3$ in $K$, and each resulting rank-two quadratic must split over $K$. With this simple spectrum the eigenbasis is $G$-orthogonal, say $G=\mathrm{diag}(g_i)$, and each $g_i$ is nonzero. Splitting at $d_i$ means that the ratio
$$
 -\frac{g_j(d_j-d_i)}{g_k(d_k-d_i)}
       =\frac{g_j f'(d_j)}{g_k f'(d_k)},\qquad f(X)=\prod_i(X-d_i),
$$
is a square. Thus all $g_i f'(d_i)$ have the same square class. It follows that $G$ is similar to $\mathrm{diag}(1/f'(d_i))$, which is isotropic by the Lagrange coefficient identity $\sum_i 1/f'(d_i)=0$. This rules out exact rank five for anisotropic $G$. For isotropic $G$, C1066 gives the explicit five-term construction (all isotropic ternary forms are similar).

For $|K|>3$ pick $s$ with $s^2\ne1$, and use the two ordered rank-one lifts of each split quadratic $Y_1^2-Y_2^2$, $Y_2^2-Y_3^2$, $Y_1^2-s^2Y_3^2$. Their symmetric sums span diagonals and their differences span the alternating forms in the $G$-multiplied space, so six terms contain $S_G$ for any diagonalized $G$. Over $F_3$ there is no anisotropic ternary case: mixed coefficient signs give an isotropic two-coordinate sum, and three equal signs give an isotropic three-coordinate sum. The Koszul rank-nine lower from C1066 over the algebraic closure supplies geometric lower 5 everywhere.

## 2. At every limiting five-space, either no rational dyad or a persistent nonrational pair

Assume $G$ anisotropic. For every $K$-rational $W=S_G+KH$ as above:
- If $H$ has no eigenvalue over $K$, $W$ has **no $K$-rational rank-one line** because normalized symmetrization would yield such an eigenvalue.
- If $H$ has a rational eigenvalue and an irreducible quadratic factor, that factor is separable (characteristic is not two). Its simple nonrational roots produce transverse geometric rank-one points. It suffices to keep any Galois-conjugate pair of distinct such points. Choose a finite separable field containing the roots and quadratic factors of the two rank-two forms.
- If all eigenvalues lie in $K$, anisotropy implies diagonalizability even at a repeated root: an eigenvector $v=(H-dI)w$ in a nontrivial Jordan chain satisfies $G(v,v)=G(w,(H-dI)v)=0$, a contradiction. For three distinct roots, §1 implies at least one of the rank-two forms is nonsplit, giving two distinct conjugate nonrational dyads at a **simple** root. If there are precisely two roots, the single eigenvalue whose multiplicity is one leaves the restriction of $G$ to the orthogonal double-eigenspace times a nonzero constant; that binary form is anisotropic, giving such a pair again. A single split eigenvalue would force $H$ scalar.

At a simple root the nonrational dyads are transverse as in C1074: fix the $H$ coefficient to 1, differentiate the determinant of the rank-two symmetric part in the scalar $G$ direction (nonzero derivative at a simple root), and observe that the rank-one tangent contains no alternating vector when the two factors are independent. In the $G$-multiplied matrix coordinates simultaneous congruence puts those factors at $e_1,e_2$ and the tangent on row 1/column 2. This argument works over the relevant separable field. The geometric intersection is finite for every $H$: all rank-one points normalize at $H$ and their symmetric quadratic factors into two linears, with one or two points at each of finitely many eigenvalues. At every proper section its scheme length is six (the Segre complete-intersection calculation in C1074).

## 3. Formal and local-field closure argument

Suppose a Laurent sum with at most five dyads approximated $S_G$ from $K((t))$. Its slice span has dimension four. Let $W_F$ be the dyad span, and reduce the saturated lattice $W_F\cap K[[t]]^9$ to obtain $W_0$ of the same dimension containing $S_G$. Every $K((t))$-rational rank-one direction specializes to a $K$-rational rank-one direction there, by making its two factors integral and primitive before taking the product. Therefore $W_F$ cannot have dimension four: $S_G$ has no rank-one line. It has dimension five and five independent rational dyads.

If $W_0$ has no rational dyad, immediate contradiction. In the other branch of §2 the special section has two distinct transverse nonrational points defined over a finite separable residue extension $L/K$. Formal lifting (elementary multivariate Hensel in Segre affine charts) gives two distinct points over $L[[t]]$ in the moving section with those respective reductions. Neither is $K((t))$-rational since a line over $K((t))$ has a $K$-rational reduction. The geometric generic section is finite by proper incidence semicontinuity and again has length six. Thus there are at most four distinct rational points there, contradiction. No assertion about residue extension is hidden in this argument.

For a real or locally compact nonarchimedean field, replace the saturated lattice limit by compactness of the Grassmannian and the integral specialization by compactness of the projective Segre. At the two simple nonrational points, the implicit function theorem over the finite extension yields persistent distinct nearby points with neighborhoods excluding the closed base-field projective locus. Finiteness and length six again give the contradiction. For the real extension here use $\mathbb C/\mathbb R$ as usual.

## 4. Quaternion consequence

A nonsplit quaternion algebra $D/K$ is a division algebra. Its reduced norm polar form is nondegenerate, and the trace-zero ternary restriction is anisotropic. The map $x,y\mapsto xy\bmod K1$ on $D\times D_0$ has short slice space $K I+\mathfrak{so}(G)$: on pure inputs the imaginary part of multiplication is half the commutator; the adjoint actions are skew for the trace form and span its three-dimensional skew algebra, by zero center on the trace-zero space and characteristic different from two. Thus this doubly cut algebra tensor has field-rational formal border six.

In a putative seven-term formal approximation of full multiplication, kill two different terms by a primitive second-input linear cut and a primitive output vector cut, then reduce. Under the norm-polar identification the first hyperplane is $b^\perp=bD_0$ for nonzero $b$ (norm multiplicativity); the second quotient removes a nonzero vector $c$. Since $b,c$ are units, substitution $X=cxb^{-1},Y=by$ turns the limiting map into $xy\bmod K1$. The cut would have formal border at most five, contradiction. The same proof for a single output cut of $D\times D_0$ gives lower seven. The ordinary upper for full multiplication is the existing eight-term formula for any nonsplit quaternion (Lysikov). Algebraic closure of the coefficients makes $D$ split as $M_2$, hence geometric border seven.
