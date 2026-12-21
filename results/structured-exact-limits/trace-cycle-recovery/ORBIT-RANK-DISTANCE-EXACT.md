# Sharp rank distance inside the matrix multiplication orbit

Let \(T\) be the ordinary multiplication tensor of sizes \(a,b,c\ge2\) over an arbitrary field \(K\). Let \(g=(g_A,g_B,g_C)\) be independent invertible maps on its tensor factors. Set \(d_A,d_B,d_C\) to the three flattening ranks of the difference \(gT-T\), and put \(m=\min(a,b,c)\).

**Theorem.** If \(gT\ne T\), at least two of \(d_A,d_B,d_C\) are at least \(m\). This is sharp over every field, including \(\mathbf F_2\). The least exact tensor rank, and the least border rank, of a difference between two distinct orbit tensors is \(m\): every flattening rank lower-bounds border rank, and the example below has a split expansion of length \(m\). This is about differences inside the orbit, not the unrestricted rank of either endpoint.

## Recovering matrix rank from a slice

Identify the dual variables with \(X\in K^{a\times b},Y\in K^{b\times c},Z\in K^{c\times a}\) so \(T(X,Y,Z)=\operatorname{tr}(XYZ)\). Evaluation of \(T\) at \(X\) is a bilinear form on \(Y,Z\) of rank \(c\operatorname{rank}X\), since it is multiplication of every column of \(Y\) by \(X\), followed by a nondegenerate pairing. Evaluation of \(gT\) at \(X\) has rank \(c\operatorname{rank}g_A^*X\). The rank of their difference is at most \(\min(d_B,d_C)\): the full difference lies in the product of its marginal subspaces, and contraction cannot increase their dimensions.

Assume two of the difference marginals, say \(d_A,d_B\), are less than \(m\). For each slice mode at least one of the opposite marginal ranks is below \(m\), hence below or equal to that mode's multiplier \(a,b,\) or \(c\), with strict inequality for the difference rank. The two ranks being compared are multiples of the multiplier and therefore agree. It follows that all three \(g_i^*\) preserve ordinary matrix rank. We may work over an algebraic closure, or directly over \(K\); equality of slice ranks holds on extension as well.

Here is the rank-preserver fact used below. On \(U\otimes V\), the maximal linear subspaces of rank-one matrices, including zero, are the two families \(u\otimes V\) and \(U\otimes v\). Two rank-one matrices with neither factor proportional have a rank-two sum, which proves this characterization. Two distinct subspaces from the same family have zero intersection, whereas opposing families meet in one dimension. A linear rank preserver thus preserves the two families or exchanges them, the latter possible only in square shape. In the first case, choose bases \(e_i,f_j\). The image of \(e_i\otimes f_j\) is \(\lambda_{ij}e_i'\otimes f_j'\), with \(e_i',f_j'\) each spanning a basis by invertibility. Rank preservation on \((e_i+e_k)\otimes(f_j+f_l)\) makes \(\lambda_{ij}\lambda_{kl}=\lambda_{il}\lambda_{kj}\). The nonzero multipliers factor into independent row and column scalings. This gives a sandwich map; composition with transposition handles the exchange case.

## Excluding transposes and completing the proof

The kernel of the difference's \(A\)-flattening has codimension \(d_A<m\) in the space of \(X\)'s. Fix any nonzero vector \(u\) of length \(a\). As \(v\) varies over length \(b\), the requirement \(uv^{\mathsf T}\) lie in this kernel imposes at most \(d_A<b\) independent linear conditions, so it admits a nonzero solution. Fix this rank-one \(X\). The \(Y,Z\) slices of \(T\) and \(gT\) now agree. The kernel of \(Y\mapsto T(X,Y,\cdot)\) is the space \(v^{\mathsf T}Y=0\). Since \(g_A^*X\) is rank one and \(g_C^*\) is invertible, a transpose-sandwich on \(Y\) would make the other kernel a space \(Yz=0\) instead. These spaces differ: choose a nonzero column in \(\ker v^{\mathsf T}\) and a row which pairs nontrivially with \(z\). Their outer product is in the first kernel but not the second. The same test on \(Z\), reversing the side of its fixed-vector equation, rules out transposition on \(Z\). Using \(d_B<m\) and rotating gives a rank-one \(Y\) slice and rules out transposition on \(X\).

The remaining sandwich maps give three invertible junction matrices:
\[
 (gT)(X,Y,Z)=\operatorname{tr}(X P Y Q Z R).
\]
Here \(P,Q,R\) have sizes \(b,c,a\). At the nonzero \(X\) in the difference kernel, equality for all \(Y,Z\) says \(RXP\,YQ=XY\). The linear operator on \(Y\) is a reshuffling of a simple tensor of matrices. In coordinates the equality reads
\[
  (RXP)\otimes Q^{\mathsf T}=X\otimes I_c.
\]
Both sides are nonzero, so \(Q\) is scalar. The nonzero \(Y\) in the difference kernel gives \(R\) scalar. Absorb these scalars into \(P\) and write the difference as \(\operatorname{tr}(X S Y Z)\) for \(S=P-I_b\) in the resulting normalization.

If \(S\) has rank \(s>0\), separate invertible changes of \(X,Y\) turn this tensor into ordinary \((a,s,c)\) multiplication with unused coordinates padded by zero. Its flattening ranks are \(as,sc,ca\), all at least \(m\), contrary to \(d_A,d_B<m\). Hence \(S=0\), proving the claim. Cyclic rotation covers any choice of the two small marginals.

**Sharp example.** Suppose \(c=m\) after rotating the physical indices. Change only the \(A\) factor, by \(g_A=I+uv^{\mathsf T}\), where \(u,v\) are distinct coordinate vectors. This transvection is invertible in every characteristic. The difference is \(u\otimes T(v,\cdot,\cdot)\), with marginal ranks \(1,c,c\). Thus the median is exactly \(m\).

## Low-rank defects cannot hide a change of multiplication chart

For arbitrary perturbations \(P_0,Q_0\) in the ambient tensor space, suppose
\[
 g(T-P_0)=T-Q_0.
\]
Then \(gT-T=gP_0-Q_0\). In each mode its flattening rank is at most the sum of the corresponding flattening ranks of \(P_0,Q_0\). If at least two of those sums are \(<m\), the theorem gives \(gT=T\) and then \(gP_0=Q_0\). Thus all isomorphisms between the perturbed tensors are already ordinary matrix multiplication symmetries carrying one defect to the other. The defects need not be literal triangles, sparse, or of bounded tensor rank.

In particular, at \(8^3\) no pair of tensors obtained by removing up to three arbitrary split bilinear products each can be deceptively isomorphic via a nonphysical linear change. The same holds for any two defects whose split-bilinear product counts sum to at most seven. For example, a chart found by removing four terms cannot be linearly matched to one formed by removing three unless the change fixes the ordinary tensor. This does not preclude unrelated new rank decompositions.

The statement also gives uniqueness of a nearby orbit tensor: if an observed tensor is within difference-flattening rank \(\le r\) on the same two marked legs of two distinct ordinary multiplication tensors of this format, then \(2r\ge m\), by subadditivity and invariance under the ambient invertible action. The successful decoding radius is sharp. In the example \(gT-T\) consists of \(m\) rank-one terms with the same first factor. Split it as \(U+V\) with \(\lceil m/2
ceil\) and \(\lfloor m/2
floor\) terms. The transvection fixes \(U\), so \(g(T-U)=T+V\); equivalently one observed tensor lies within \(\lceil m/2
ceil\) products of both distinct orbit tensors. At \(8^3\) this gives an exact four-versus-four collision. This is a uniqueness bound, not a reconstruction algorithm.

## Prior art and verification

Classical facts behind the proof are the classification of linear rank preservers (proved above for this use) and the slice rank of ordinary multiplication. The usual de Groote symmetry classification concerns equality \(gT=T\), not the distance question. The preceding theorem instead assumes only small flattening ranks for \(gT-T\). No historical priority claim is made. The companion note gives a different, support-based distance where concision rather than perturbation marginal rank controls the conclusion.

Run the standard-library Python program verify_orbit_rank_distance_v2.py to replay the literal sharp examples and the small exact falsification tests. The proof does not depend on these tests.
