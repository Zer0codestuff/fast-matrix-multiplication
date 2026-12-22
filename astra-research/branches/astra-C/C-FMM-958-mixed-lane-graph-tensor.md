# C958 — Mixed-lane graph tensor: an additive regrouping separation and lower bounds

Let G be a bipartite graph on N vertices each side (no isolates in the stated regular comparisons), with E requested edges. The standard width-two problem has coefficients (A_{i0}B_{j0}+A_{i1}B_{j1}). If we regroup its input *variables* as ((A_{cdot0},B_{cdot1})) and ((A_{cdot1},B_{cdot0})), the resulting ordinary bilinear tensor is isomorphic, by a sign on one side of the second factor, to the graph bracket
[
  mathcal A_G(x,y)_{ij}=x_i y_j-x_j y_i,qquad (i,j)in G.
]
Here x and y each have the entire graph's (2N) vertices as coordinates. This is a different tensor: merely permuting the three whole tensor modes would preserve rank. The regrouping statement is a commutative polynomial identity, not an ordered noncommutative upper algorithm on the original input split.

- Over any field, (R(mathcal A_G)le E+2N); over characteristic not two, (R(mathcal A_G)le E+2N-c_G) where (c_G) is the number of connected components after omitting isolated vertices.
- Over any field, (R(mathcal A_G)ge E+2N-alpha(G)), where (alpha(G)) is the independent-set maximum. In balanced regular graphs this is (E+N).
- Over characteristic not two, if G is D-regular with centered adjacency singular norm (lambda=o(D)), then
[
 R(mathcal A_G)ge E+	frac32N-O(lambda^2N/D^2).
]
For affine incidence (lambda=sqrt D), (D=Q,N=Q^2), the error is (O(Q)). These lower bounds are for the *mixed* tensor, not a lower bound for arbitrary quadratic circuits on the original split.

By the independently audited original-split C957 / B full-lane theorem, any balanced regular masks with D growing have a rank gap at least (N-O(N/sqrt D)) between the original and the mixed splits, already over every field. Equivalently a classical commutative quadratic tape on the original variables saves that many product gates relative to every bilinear tape respecting the original split. This is an additive separation on sparse graph masks, not a new identity for dense multiplication.

## 1. Upper bounds: keep the sign associations literal

Put (D_i=x_i y_i). For each oriented edge use
[
 (x_i+x_j)(y_j-y_i)=mathcal A_G(x,y)_{ij}+D_j-D_i .
]
One product per edge plus one diagonal product per active vertex proves the first upper. For characteristic not two, take a spanning forest. On its edges also use
[
 (x_i-x_j)(y_j+y_i)=mathcal A_G(x,y)_{ij}-(D_j-D_i).
]
Sum and difference give both target and diagonal difference at each forest edge, using fixed (1/2). Every other diagonal difference follows by adding the differences along the forest path across its connected component. Thus E plus the number of forest edges suffice. The original-split quadratic upper is just the width-two instance of Winograd's rearrangement; see [Bläser, Fast Matrix Multiplication, §4 Example 4.8](https://theoryofcomputing.org/articles/gs005/gs005.pdf). The graph bracket expression is related to structured matrix–vector multiplication (e.g. [Ye–Lim, §15](https://www.stat.uchicago.edu/~lekheng/work/struct.pdf)) but is not the full skew-matrix algorithm discussed there.

## 2. All-fields lower: common zero set gives a graphic isotropic space

Extend scalars to the algebraic closure. In any R-term bilinear decomposition write (T(x,y)=W(ell_i(x)m_i(y))_i), with rank W=E by output conciseness and each factor nonzero. Put (s=R-E). Alternation gives the pure polynomial vector (F(x)=(ell_i(x)m_i(x))_iin ker W) for every x, so the common zero locus is cut out by at most s homogeneous quadratics (choose a basis of (ker W)). By the dimension theorem for homogeneous affine equations, some component has dimension at least (2N-s). The common zero set is exactly a finite union of linear subspaces: choose for each gate either its (ell_i) or its (m_i) to vanish. Consequently a linear subspace U of dimension at least (2N-s) lies in it. Each gate vanishes on (U	imes U), since on that U one of its two factors vanishes identically; hence U is totally isotropic for *every* graph edge form.

For any such U, write (X) for the vertices whose coordinate functional on U is nonzero. At every edge of (G[X]), the two coordinate functionals are proportional (all their determinants on (U	imes U) vanish). Thus each connected component of (G[X]) contributes at most one dimension to the span of U's coordinate functionals. Choose one representative per component; representatives form an independent set in G because any edge between two would connect them in (G[X]). Thus (dim Ulealpha(G)). In a D-regular balanced bipartite graph with D>0, (alpha(G)=N) by a perfect matching (Hall via degree counting) and either whole side.

## 3. Odd-characteristic expander lower: two disjoint generic tangent kernels

Assume char ≠2 and write (J_x) for the derivative of the same pure-products map F at a generic x, and (U_x=ker J_x). Its dimension k is generically constant, with (kge2N-s), since (F) takes values in the s-dimensional (ker W). All (ell_i(x),m_i(x)) may be taken nonzero. For (uin U_x),
[
 m_i(u)=-rac{m_i(x)}{ell_i(x)}ell_i(u)
]
for each i. It follows that (T|_{U_x	imes U_x}) is symmetric. Since the graph bracket is alternating, char ≠2 implies (T|_{U_x	imes U_x}=0). Thus every generic U_x is graph-isotropic. For independent generic x,x', (U_xcap U_{x'}=0). If (ell_i,m_i) are independent, their ratios at the two points are different on a nonempty open, forcing both forms to vanish on the intersection. If they are proportional, the derivative condition already forces both to vanish, since 2 and (ell_i(x)) are nonzero. By conciseness (the (ell_i) alone span the first input dual), the intersection is zero. This argument genuinely needs char ≠2 and the generic choice of both points.

Suppose (kge N/2), since otherwise the desired bound is immediate from (kge2N-s). In the active graph of an isotropic U, let a,b be counts of components lying purely on each side and c the number meeting both sides. The count m=a+b+c is at least k. Independent representative sets can have exactly (a+j) left and (b+c-j) right vertices for each integer (0le jle c). Centered expander mixing implies (|P||Q|le M=(lambda N/D)^2) for any two no-edge sets on opposite sides. Since (M=o(N^2)), the representative counts cannot be balanced to within one of each other: that would give product (ge (m^2-1)/4). Thus one side's *maximum* representative count is below m/2, and choosing that maximum and using mixing shows that it is (le2M/mle4M/N). The dimension of U projected on that side is at most that side's count of active components, because within each component all nonzero coordinate functionals are proportional. In particular every generic (U_x) is low-dimensional on at least one of the two physical sides, (le 4lambda^2N/D^2).

The side can be taken the same for two independently generic points x,x': on the open chart where rank J is constant and a rational kernel basis is defined, each small-projection condition is closed by minors. Their union covers the chart, hence irreducibility forces one condition on the whole chart. If that small side is R, each (U_xcap L) has dimension (ge k-4lambda^2N/D^2). Two such subspaces for independently generic x,x' are disjoint inside an N-dimensional L, giving (kle N/2+4lambda^2N/D^2). The opposite side is symmetric. Since (sge2N-k), the claimed rank follows. This argument is specific to the regrouped alternating tensor and uses the field-independent graph mixing bound only for combinatorial no-edge sets.

## 4. Stronger all-field rank lower: quotient the common crossed output span

The zero-locus argument of §2 gives a stronger result than either preliminary bound there. More generally, for any alternating bilinear map (T:V	imes V	o C) of concise output dimension E and rank (R=E+s), the same split zero locus yields a subspace U of dimension at least (dim V-s) on which **each individual gate has an identically zero arm**. This additional fact is stronger than ordinary total isotropy. Consider the common output image
[
  C_U=operatorname{span}T(U,V)=operatorname{span}T(V,U)
]
of dimension h, equal in the two orientations by alternation. Terms that can contribute to (T(U,V)) and those that can contribute to (T(V,U)) are disjoint, because no gate can have both arms nonzero on U. Their respective output-factor spans each contain (C_U). In the quotient by (C_U), each group therefore loses at least h dimensions from its slot count; the other gates can contribute at most one dimension each. Since the total output span is E, we get (E-hle R-2h), or **(sge h)**. This is a rank-of-span argument, not an additive lower bound on two arbitrary tensors.

For the graph bracket with minimum degree D, choose k=(dim U) coordinate pivots for U. The pivot set is independent: adjacent active coordinate functionals on U are proportional, but pivots are independent. In (T(U,V)), by setting second-factor coordinates zero on the pivots, its projection to the edges incident to pivots consists of k independent first-factor coordinates times freely varying opposite-neighbor variables. Distinct simple edges give independent coefficients, also when vertices on opposite sides have common neighbors. Thus (h) is at least the sum of pivot degrees, hence (hge Dk). Combining (sge Dk) with (kge |V|-s) gives
[
 R(mathcal A_G)ge E+leftlceilrac{D|V|}{D+1}ightceil
]
for **any simple graph** with minimum degree D, and every field. This subsumes the odd-characteristic expander estimate on the balanced affine graph and yields (E+2N-O(N/D)) on every balanced D-regular graph, asymptotically matching the E+2N construction in its first additive order. In the complete bipartite case (D=N) the integer lower is E+2N−1; the odd-characteristic spanning-tree upper therefore gives equality. In char 2 for that case the interval is [E+2N−1,E+2N]. The main result for the mixed split is this stronger all-field bound; §3 records an independent exploratory tangent method, not a hypothesis of the result.
