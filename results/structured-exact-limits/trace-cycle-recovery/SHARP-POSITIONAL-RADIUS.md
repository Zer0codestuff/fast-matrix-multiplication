# Sharp unique-recovery radii depend on the distance between the marks

Let \(n\ge3\) and \(\ell\ge3\). A clean tensor is the trace of \(\ell\) independently charted \(n\times n\) matrices in a known cyclic order. The oracle tensor is arbitrary. Two **known** marked sites have residual marginal ranks at most \(r\), with no restrictions on the other marginals. Measure the distance between the marks by the length in edges of the shorter cyclic path.

| Distance | Unique completion is guaranteed exactly when |
|---|---|
| One, i.e. adjacent | \(2r<n\) |
| Two | \(r<n\) |
| At least three | \(2r<n^2\) |

Each guarantee means at most one clean tensor, not unique physical charts. The failures at the next integer radius have explicit integral witnesses, valid in every characteristic. The upper proofs apply over the algebraic closure, and thereby prove uniqueness for native fields. The earlier [separated decoder](ADAPTIVE-SUPPORT-DECODER.md) gives an algorithm for \(r<n\). This note does **not** give an algorithm throughout the larger uniqueness range \(n\le r<n^2/2\).

The adjacent guarantee follows by three-site contraction, proved below. The distance-two guarantee is the [four-site separated-marks theorem](PIVOT-LIST-DECODER.md). The larger third range does not require invertible vectors in the clean kernels. This is the point of using the two kernels separately instead of intersecting clean \(B,C\) conditions in one reference tensor.

## Far-separated uniqueness

Suppose \(F,F'\) are two clean completions. At each mark, intersect the annihilators of the two respective error marginals. Both intersections have dimension at least \(d-2r>0\), where \(d=n^2\). Choose nonzero inputs \(B_0,C_0\) in them. Then \(F=F'\) holding just \(B=B_0\) with *all* other inputs free, and also holding just \(C=C_0\) with all others free. Either fixed physical matrix can be singular.

Work with the first tensor's physical coordinates, and write \(f_j\) for the invertible relative chart in \(F'\) at each site \(j\). When the mark distance is at least three, every \(j\) is distinct from and nonadjacent to at least one marked site. Use the equality at that mark's fixed nonzero input. Keep \(j\) and its immediate predecessor and successor free, and fix all other charts at simultaneous generic invertible references except the marked input. In the two traces, obtain
\[
  \operatorname{tr}(P X Q M)
    =\operatorname{tr}(f_-(P) f_j(X) f_+(Q) M')
\]
for all \(P,X,Q\), with fixed nonzero \(M,M'\). They are products of the fixed marked matrix and invertible matrices, in known order. Let \(a,a'\) be their ranks. For fixed \(X\), the \(P,Q\) slice rank of the left side is \(a\,\operatorname{rank}(X)\), by the Kronecker formula. The right side gives \(a'\,\operatorname{rank}(f_j(X))\) because the \(P,Q\) charts are invertible. Choose generic \(X\) invertible in both charts to get \(a=a'>0\). Consequently \(f_j\) preserves all matrix ranks.

An invertible linear rank preserver of square matrices is a sandwich or a transpose-sandwich. To recall the elementary argument, its action permutes the maximal rank-one linear spaces. Those with a fixed image line are pairwise disjoint, as are those with a fixed row line, whereas one of each intersects on a rank-one line. The action preserves or exchanges the two families. In the preserving case its images on the coordinate matrix units have independent fixed left and right lines. The nonzero scaling coefficients factor into a row scalar times a column scalar, because the image of \((e_i+e_k)(e_j+e_l)^{\mathsf T}\) still has rank one for every \(i,k,j,l\). Absorb these scalars into the two bases. The exchanged case follows by composing with transpose.

In fact \(f_j\) cannot transpose. Restrict \(X\) to the rank-one ruling \(uv^{\mathsf T}\) with nonzero \(u\) fixed and \(v\) arbitrary, while \(Q\) also varies. The span of \(P\)-coefficient vectors on the left has dimension \(a\): they are \(P\mapsto w^{\mathsf T}P u\) with \(w^{\mathsf T}\) ranging over the row space of \(M\). If \(f_j(X)=L v u^{\mathsf T}R\), the right-hand coefficient span before \(f_-\) has both \(L v\) arbitrary and the covector ranging over the \(a\)-dimensional row space of \(M'\); its dimension is \(na\). The invertible \(f_-\) does not change the dimension. Since \(n>1\) these dimensions contradict the exact equality. Thus every relative chart is a sandwich.

Absorb sandwiches into invertible physical junctions \(K_i\) between consecutive sites, so \(F'\) is \(\operatorname{tr}(X_1K_1X_2K_2\cdots X_\ell K_\ell)\). Fix \(B=B_0\), and take any edge \(i\) not incident to \(B\). Keep only its two adjacent endpoint inputs free, choosing simultaneous invertible reference inputs at all other sites except \(B_0\). The equality is of bilinear forms \( (P,Q)\mapsto\operatorname{tr}(P Q Z)=\operatorname{tr}(P K_i Q Z')\), with nonzero \(Z,Z'\). After reshuffling coefficients, this is \(I\otimes Z^{\mathsf T}=K_i\otimes (Z')^{\mathsf T}\), up to the same permutations. Equality of nonzero simple tensors forces \(K_i\) scalar. Repeating with \(C=C_0\) forces all junctions not incident to \(C\) scalar. The marks are nonadjacent; an edge cannot be incident to both. Thus all \(K_i\) are scalar and their product is 1 by either nonzero fixed-mark equality. This proves \(F=F'\) despite not assuming an invertible \(B_0\) or \(C_0\).

A useful alternate statement is that **two distinct clean trace tensors cannot have their difference nonconcise at both far-separated sites**. Indeed any nonconcise marginal gives one fixed nonzero input where the difference vanishes, which is all the above argument needs. No algorithmic complexity assumption enters the proof.

## The adjacent half-radius proof

Keep the two marked sites \(B,C\) and one third site \(A\) free, fixing all others at simultaneous generic invertible charts. Let \(D\) be the clean difference. Each remaining matrix slice has rank at most \(2r\) in \(D\): at least one of the two marked modes is still a free row or column leg, and its error supports add. The two clean slice ranks are multiples of \(n\). Thus for \(2r<n\) the clean ranks agree for every contraction, in each of the three modes. In corresponding physical coordinates this means every relative chart preserves matrix rank, and is a sandwich or transpose-sandwich by the argument above.

For any one relative chart, choose a different free leg that is marked. Fix a rank-one ruling \(X=uv^{\mathsf T}\) on the selected chart, with the side held fixed chosen so the coefficient span on the marked leg is \(n^2\) in the first clean tensor. In the transposed orientation it is \(n\), because in that leg the coefficient always has one common fixed factor. Project the two spans by the fixed error-difference support in the marked leg. They must become equal; its dimension is at most \(2r\), so \(n^2-2r\le n\) would follow, impossible for \(n\ge2,2r<n\). This rules out relative transpose at every site.

Write the sandwiches as \(\operatorname{tr}(A P B Q C R)\). The common \(B\)-error kernel \(W_B\) has codimension at most \(2r<n\). For every \(B\) in it, the clean \(A,C\) pairings agree. Their Kronecker reshuffle is \(R\otimes(P B Q)=I\otimes B\), up to the same transpose conventions on both sides. Nonzero \(B\) forces scalar \(R\); then \(P B Q=\lambda B\) with fixed nonzero \(\lambda\) for every \(B\in W_B\). Choose invertible \(B_0\) in that space, using the dimension bound for singular subspaces. The matrix \(P\) commutes with \(W_B B_0^{-1}\); a space of codimension less than \(n\) has scalar common centralizer by the argument in the separated proof. Then \(Q\) is scalar too. The two clean triples are equal and generic references give equality of the full cycles.

## Integral witnesses at all three thresholds

Use coordinate identity charts and a single transvection at site \(j\):
\[
  X \longmapsto X + X_{00}E_{01}.
\]
It is an invertible integer chart, with inverse obtained by putting a minus sign before the added term. Write \(\Delta=F'-F\) for its change to the clean trace. It fixes the two physical indices leaving the altered matrix at \(0,1\) and uses the one raw \(00\) coefficient at that site. At every site adjacent to \(j\), the maximum marginal rank of \(\Delta\) is exactly \(n\), since it uses all entries of a fixed row or column. At \(j\) its marginal rank is one. At any other site the marginal rank is \(n^2\). For each used coordinate, some nonzero trace monomial uses it, and the sets of monomials on the other sites are disjoint for different used coordinates: the two neighboring raw labels identify the physical input/output indices, using the fixed altered-site edge when that neighbor is \(j\).

* For adjacent \(B,C\), take \(j=B\). Split \(\Delta\) into two coefficient packets by splitting its \(n\) used \(C\) coordinates into two groups of sizes \(\lfloor n/2\rfloor,\lceil n/2\rceil\). The observed tensor \(F+\Delta_{\mathrm{first}}\) is within \(r=\lceil n/2\rceil\) in both marked marginals of both \(F,F'\). The \(B\) caps are at most one.
* At distance two, take \(j\) to be the intermediate site on a shortest arc. Both marked marginals of \(\Delta\) are exactly \(n\). Use the observed tensor \(F\) and the two candidates \(F,F'\). This works even if both arcs have just one intermediate site.
* At distance at least three, take \(j=B\). Split its \(n^2\) used \(C\) coordinates into floor and ceiling halves. As above obtain a shared observation at \(r=\lceil n^2/2\rceil\), with the \(B\) caps at most one.

All statements concern general-purpose ordinary matrix trace cycles with separate input matrices. They give neither a faster scalar multiplication scheme nor a general tensor-isomorphism test. The positional change in unique radius concerns the exact promised recovery model, which differs from the uncorrupted isomorphism question of [Murthy, Nair and Saha](https://arxiv.org/abs/2006.08272).
