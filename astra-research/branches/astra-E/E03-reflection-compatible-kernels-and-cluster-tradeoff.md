# E03. Constructive rank/symmetry tradeoff using a reflection-compatible kernel

This gives explicit **positive** rank savings while retaining prescribed diagonal signs. It is an orbit-derived construction, not a search for minimal rank nor an improvement on the unrestricted local LITA or published rectangular schemes. The exact kernel below is over Q, and also valid when the field characteristic is neither 2 nor 3.

## Exact seven-product kernel stable under simultaneous reflection

Embed 2×2 matrix variables in 3×3 matrices with zero row and column sums. Let U have columns `(1,−1,0)` and `(1,1,−2)`, and L have rows `(1/2,−1/2,0)` and `(1/6,1/6,−1/3)`. Then LU=I, and A↦UAL preserves multiplication and trace. In this embedded form, write a_i=A_ii,b_j=B_jj,c_k=C_kk. Direct expansion using zero row and column sums gives

    tr(ABC)=tr(A) tr(B) tr(C)
           + Σ_(i,j,k distinct) (A_ij−a_i)(B_jk−b_j)(C_ki−c_k).

The mixed terms in the expansion vanish, and all three equal-index cases vanish individually in the sum of differences. The six remaining terms form one S3 orbit, and the trace product is fixed. Swapping the first two coordinate vertices acts on the U basis by R=diag(−1,1). Hence the seven individual simple tensors are permuted by simultaneous conjugation A,B,C↦RAR⁻¹,RBR⁻¹,RCR⁻¹. Its numerical rank count is the classical 7, not a new kernel rank claim; the construction certifies the exact symmetry in the chosen rational basis.

## Keep all, or deliberately break only a chosen number of, signs

Partition an n-dimensional index space into m=floor(n/2) ordered pairs and possibly a singleton. Partition the pairs further into synchronization clusters of sizes `q_1,...,q_s`. Within each cluster require the ratio of the two signs on a pair to be identical for all pairs. These relations have codimension `Σ(q_i−1)=m−s` among simultaneous signs modulo their common scalar. For every ordered triple of pair-blocks within the same cluster, apply the reflection-compatible 2×2 kernel to their three corresponding blocks. Otherwise use ordinary coordinate multiplication. If the three paired blocks are synchronized, their sign operators equal a common R or identity up to independent scalars; the scalars cancel around the trace triple. Thus the **individual projective term list** remains invariant under this subgroup.

The exact number is `n³−Σ_i q_i³`. At codimension budget `0≤c≤m−1`, the best cluster choice is one cluster of size c+1 and all remaining clusters singletons, giving

    R(n;c) ≤ n³ − ((c+1)³ + m−c−1).

For fixed cluster count this follows by convexity of q³ after shifting one unit from a smaller non-singleton cluster to a larger one. At c=0 it saves floor(n/2) products **under the full simultaneous sign group**. For 0<c≪n the saved quantity is cubic in the number of relaxed generators. For n=8 and c=2 this gives 484 products; examples in the JSON are exact comparisons to naive multiplication only.

Tensor products give a second tradeoff: for n=ab the diagonal sign group inherited from two such constructions has codimension `(a−1)(b−1)+c_a+c_b` and rank the product of their ranks. Its dimension is the sum of the factor subgroup dimensions, because only constant coordinate signs are lost to the tensor-product scalar ambiguity. For example n=8 at codimension 3 improves the cluster bound 448 to 434; at codimension 4 it recovers 343 products (three Strassen factors). The program reports the best of these explicit recursive operations; these are **upper bounds for a prescribed symmetry budget**, not minima.

## Rectangular independent signs

With m,n,p index spaces, partition each into pairs independently. For a cluster containing u,v,w paired blocks from the three roles, synchronize their internal reflections. It costs u+v+w−1 relations and saves exactly uvw products, giving `mnp−uvw`. Multiple disjoint complete clusters cannot do better than one within this **specific** rule: merge two clusters and drop one of the pooled blocks from the first role. The new first-role count `u+u'−1` is at least each old one separately, and `(v+v')(w+w')≥vw+v'w'`, so total savings do not decrease, while the synchronization cost is unchanged. The resulting integer maximization of uvw with capacities floor(m/2),floor(n/2),floor(p/2) is elementary. For (7,7,9) unconstrained capacities give 405 products, explicitly **not** a competitor for the 313 reference; the point is the witnessed retained independent coordinate-sign symmetry.

`python3 -B reflective_strassen.py` verifies all 64 kernel coefficients and the exact reflection permutation, runs 12 dense rational block comparisons, and emits the above rank/symmetry tradeoff. No external files or internet used. This constructive family is complementary to E01–E02: it shows precisely what some compression can coexist with, not that substantially faster algorithms can retain the same symmetry.
