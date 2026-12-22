# A lattice reduction criterion for paired 2-integral matrix multiplication formulas

Let a formula for the square matrix multiplication tensor over Q₂ be partitioned into pairs of complete summands exchanged by a projective physical involution ((G_0,G_1,G_2)). Assume the formula is integral in some physical lattices, meaning each whole summand tensor has integral coordinates, not necessarily each individual factor as initially normalized. After a finite extension and a change of physical lattices that preserves complete-atom integrality, the involution can be represented by three integral linear involutions. In residue characteristic two, the matrix multiplication target is in their tensor norm image if and only if at least one of the three physical involutions is free as an F[C₂]-module, i.e. every Jordan block there has size two. In dimension four, some physical vertex must therefore have rank two for (ar G_a-I). This is necessary for an integral paired formula, and does not by itself rule out that Jordan type.

## Invariant integral lattices: explicit midpoint, not a simultaneous factor normalization

Choose a finite extension containing square roots of the three projective square scalars, scale the (G_a) so that each satisfies (G_a^2=I), and if necessary further ramify so the relevant elementary divisor distances are even. Let (L_a) be three physical lattices in which all complete atoms are integral; the same is true for (L'_a=G_aL_a), since physical transport exchanges the atoms. The two lattices at each individual vertex admit a common basis with exponents (0,d_1,ldots,d_n): in this basis (L=sum mathcal O e_k) and (L'=sum pi^{d_k}mathcal O e_k). The symmetric midpoint is
[
  M(L,L')=sum_{i+jge0}(pi^iLcappi^jL')=
  sum_kpi^{d_k/2}mathcal O e_k .
]
Indeed the smallest possible exponent of coordinate k in an intersection is (min_{i+jge0}max(i,j+d_k)=d_k/2). The construction is canonical, hence (G_a M(L_a,L'_a)=M(L_a,L'_a)).

At these midpoint lattices every complete atom remains integral. In the common bases at the three vertices, a coefficient of a whole cyclic atom is a product of three individual matrix entries. Under a diagonal lattice change its valuation changes by the sum of the three column-exponent minus row-exponent differences. This is affine in the chosen exponents, so its midpoint valuation is the average of its two nonnegative endpoint valuations. A zero coefficient stays zero. This argument controls complete products without moving the separate reciprocal scalars.

## Exact binary norm criterion

Regroup the ambient coordinates by physical vertices into three endomorphism spaces. The target becomes (Iotimes Iotimes I), and the physical operator γ is simultaneous conjugation by the three reduced (g_a). The sum of a paired atom and its partner is ((I+\gamma)u) in characteristic two.

For one physical involution (g=I+N), (N^2=0). If its defining module has a size-one Jordan block, take the diagonal matrix-coordinate functional supported at that block. It is invariant under conjugation by (g) and takes value 1 on (I). If all three vertices have such a block, their product functional is invariant on the ambient tensor space and pairs to 1 with the target, so annihilation of all norms rules out the target being a norm.

Conversely, if every block at a vertex has size two, on each such block put (g=left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)) and (X=\left(\begin{smallmatrix}1&0\\1&0\end{smallmatrix}\right)). Direct multiplication gives (X+gXg^{-1}=I). Take the block sum of these X matrices and tensor it with the other two identity matrices. Its tensor norm is the target. This establishes the iff **for the target as a vector in the norm image**, not for a specified number of tensor-rank-one pairs.

For the marked exterior-torus components of D1001, the stronger unit-basis normalization fixes the binary physical type to a single transvection at all three vertices, so none is free. The midpoint theorem is independent of that geometry and clarifies the remaining requirement for applying a norm obstruction to other members of the full DPS48 pairing germ.
