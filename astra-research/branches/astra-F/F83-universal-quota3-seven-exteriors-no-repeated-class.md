# F83 — minimal quotient-three exterior case reduced to seven Fano singletons

In the same all-36-gauges family as F82, any binary rank≤48 candidate with quotient exactly three and exactly seven exterior pair dyads must have the seven distinct nonzero Fano quotient classes. This holds in each pair mode. In particular every occupancy with a repeated class is impossible; **the seven-singleton case is open**. This is a local F₂ obstruction, not an integral or unrestricted result.

## Geometry and relation injection

Write V for the native pair space W in F82, and let (P_1,\ldots,P_7) be the exterior dyads. Write (K\subset\mathbb F_2^7) for the kernel of (e_j\mapsto [P_j]\in\mathbb F_2^{16\times16}/W); its dimension is four. The coefficient map (T:(\mathbb F_2^{16})^*\to K) of the exterior contribution has image inside K. At least eight of the 49 native products are omitted, so their output coefficients belong to the row span H of T, which has dimension at most four. The dimension-three native capacity is five, so dim H=4. F71's complete threshold census shows that the only footprint attaining eight in dimension four comprises three collinear outer output directions and a common inner output 2-plane. At least eight of the nine rectangle slots are omitted; fix any eight if all nine are omitted.

The map (K\to H^*) induced by the exact coordinates of the corrective matrix (\sum_j v_jP_j\in W) at the eight omitted slots is an **isomorphism**: on omitting a native dyad, its coordinate functional on K pulls back under T to its native output vector, and those vectors span H. Thus for every nonzero (v\in K) the corrective coordinates at the eight slots are given by a nonzero covector on H. This argument applies to the actual case (k=7,q=3); no global minimum-exterior assumption is required.

If (P_i,P_j) share a true quotient class, (v=e_i+e_jin K\setminus\{0\}). Their sum has rank at most two. If rank zero, all eight corrective coordinates vanish. If rank one, F68 makes their sum a single native dyad: it has at most one nonzero coordinate in the rectangle, whereas a nonzero covector on a binary 3×3 Segre rectangle has at least four nonzeros (at least three after removing one slot). If rank two, the exact finite obstruction below eliminates it.

## Rank-two incidence obstruction

F77's complete rank-two atlas gives 701,487 endpoint pairs admissible for some choice of the seven inner gauge pair spaces. Their sums deduplicate to **233,829** different correction matrices in W*; each is stored uniquely as an array of seven 4×4 inner coefficient blocks. No omission of rank-two matrices is possible, because every binary matrix of rank two is a sum of two dyads with independent left and right masks, and the atlas exhausts that domain subject to membership in each leaf's space. During rectangle matching it suffices to enforce gauge membership in the three rectangle leaves; relaxing on the four others is safe.

Enumerate the three outer lines, 35 inner binary 2-planes, and the nine possible deleted slots. In each rectangle leaf, compare the two or three prescribed slot coordinates (looked up in every exact inner gauge containing the correction block) to the evaluation of a 2-bit inner covector on the prescribed directions. The three covectors (a,b,c) in the collinear outer leaves must satisfy (c=a+b). At least one of a,b is nonzero. The 486 geometrically/gauge-possible rectangles realize **174,960** total triples of independently admissible gauges. Across all 233,829 correction matrices, there is **no** nonzero admissible pair (a,b), even before enforcing that different correction matrices use the same gauges. This is stronger than the failure to obtain an independent rank-two corrective basis.

Consequently no pair repeats a true quotient class. Exactly seven nonzero directions are available in dimension three over F₂, hence they are all present once. Every line of these seven directions now gives a nonzero correction of matrix rank exactly three; the seven line vectors span K, and each is nonzero on the eight omitted slots. This is the next finite question.

## Replay

From `class-seeds/arbitrary-single`, after F74/F77:
```sh
clang++ -O3 -std=c++20 strassen_nested_quota3_minimal_rank2_rectangle.cpp -o strassen_nested_quota3_minimal_rank2_rectangle.run
for m in 0 1 2; do
  ./strassen_nested_quota3_minimal_rank2_rectangle.run strassen_nested_quota2_gauge_pair_union_m$m.txt \
    <strassen_nested_quota3_minimal_rank2_rectangle_m$m.in \
    >strassen_nested_quota3_minimal_rank2_rectangle_m$m.txt \
    2>strassen_nested_quota3_minimal_rank2_rectangle_m$m.log || exit
done
```
The mode 0 census suffices by the cyclic transport of F82. The per-rectangle ledgers contain the exact zero/nonzero histograms and count of compatible gauge triples.
