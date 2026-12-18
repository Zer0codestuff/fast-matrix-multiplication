# E24: exact packet ranks in the ordinary bulk

These are lower bounds on individual subtensors of the explicit E20 factor sum, not a lower bound for matrix multiplication itself. It remains possible that coupled replacements obtain savings.

## Three and four ordinary vertices

The 16-term packet with all terms on a single triple has rank exactly 16 (dimension 14 in each mode; commutator rank 4 after normalizing a nonsingular slice). The 64-term packet on all four triples of an ordinary tetrahedron has rank exactly **64**. Its modes have dimension 39. In an exact coordinate basis mod 10,000,019, a 5-dimensional projection of the first factor has p=2 Koszul matrix of dimensions 390x390 and rank 384. A rank-one term contributes at most C(4,2)=6. Independent projections to dimensions 7 and 9 give 1,280/20=64 and 4,480/70=64. The exemplar d27 is exact; it also yields a generic lower bound over Q(m) for the corresponding symbolic packet via its nonzero modular minor and the rational E20 evaluators. See bulk_tetrahedron_koszul.py and d27-bulk-4-vertices-projected-koszul.json.

The same lower certificate method shows the full 80-term tetrahedron plus all 16 terms from one adjacent anchored triangle has rank exactly **80** at d27. Adding any one cyclic 3-term edge or 2–3-term boundary block from the tested sites stays of full rank (see d27-bulk-mixed-four-lower-bounds.json). A tetrahedron plus all 12 terms of one oriented adjacent edge is not settled: projected Koszul currently gives at least 74 out of 76.

## The 12-term one-oriented ordinary edge packet is indivisible

An exact rational row-span check on the three factors of either orientation at d27 identifies each mode with an eight-dimensional abstract space with indeterminates u,v,w,s,t,p,q,n. It is the weighted cyclic tensor with triples
(u,v,w), (-u,s,t), (p,q,p+u+v), (-p,n,s),
where the three even cyclic placements of each triple have nonzero (possibly different) coefficients. The exact isomorphism assertion is independent of those coefficients; see certify_bulk_edge_cycle_isomorphism.py. Its rank is **12**, as follows.

Write the four triples, up to cyclic rotation and an absorbed sign, as (U_i,V_i,W_i), with W=(w,t,q,n), all four independent and disjoint from the base D=span(u,v,s,p). Thus (U,V) pairs are (u,v),(-u,s),(p+u+v,p),(s,-p). Both the U and V spans are 3-dimensional and each of the four families of rank-one tensors U_i⊗V_i and V_i⊗U_i is independent.

Take an arbitrary rank-r expression of the full tensor. The four W quotient coordinates in its first factor have rank four; choose four summands whose first vectors map to a basis of that quotient. Project the first factor onto D identically on D, killing those four first vectors. The resulting tensor S has rank at most r-4. It has terms of forms
  U_i ⊗ V_i ⊗ W_i, V_i ⊗ W_i ⊗ U_i, H_i ⊗ U_i ⊗ V_i
with arbitrary H_i in D and nonzero coefficients on the first two displayed types. In the B flattening, the four unique W_i contractions are independent, and the projection of remaining contractions to A⊗(C/D) has dimension 3 because the V_i span dimension 3. Thus the B support dimension is at least 7. Likewise C support is at least 7. If either dimension exceeds 7, rank S≥8 immediately. If both equal 7, their images in the W quotients are each all four-dimensional, and both base intersections have dimension 3. The 4×4 W×W corner is zero in every A slice; hence every 7×7 A slice has rank at most 6. A rank-seven tensor concise in these two 7-dimensional supports would instead have a generically invertible A slice (a diagonal expression in seven independent vectors in each of B,C), contradiction. Therefore rank S≥8 for every substitution, and r≥12. The supplied 12 products meet it.

The result does not apply to both orientations together: the exact B/C factor profiles for the combined 24 products are 13 with base span 7, special span 7, intersection 1. This is a genuine coupling avenue.

## Other negative results

The fixed 24-term collision component has no detected gain from 120 rank-23 ALS restarts (best relative residual about 0.1054 after whitening), which is not an algebraic lower bound. Larger projected Koszul searches still stop below its previously certified lower bound 20. The single ordinary vertex marked as exceptional in the cut scout did not beat the strongest d9 fixed-role seventh cut in any axis; see ordinary-vertex-cut-d9-from4.json. This covers the searched rule, not arbitrary oblique restrictions.
