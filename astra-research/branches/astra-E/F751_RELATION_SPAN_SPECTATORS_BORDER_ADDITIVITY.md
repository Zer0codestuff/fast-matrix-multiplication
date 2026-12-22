# F751. Non-scalar companions with exact border additivity beside full ⟨2,2,4⟩

Private continuation of F750; independent audit not yet requested, no publication. The conditions below are exact small linear rank tests on a proposed companion. Companions may share all four short inputs with M and cannot in general be split into scalar blocks.

Let A be four-dimensional. Let `S=Σ_(i=1)^r a_i⊗b_i⊗c_i` with a_i nonzero and both other factor sets spanning their legs B_s,C_s, which remain disjoint from both corresponding original legs of M=⟨2,2,4⟩. Put R_B=ker(k^r→B_s; e_i↦b_i) and R_C=ker(k^r→C_s; e_i↦c_i). For R in {R_B,R_C}, let ρ_i∈R* be its ith coordinate functional. Require
```
span_i { ρ_i ⊗ a_i } = R*⊗A                  (relation span)
```
for both relations. Then S has geometric border and ordinary rank both r, and M+S (sharing A and otherwise block diagonal) has geometric border rank **13+r**, over every field after geometric extension. A disjoint three-leg direct sum can also be handled by restriction whenever its spectator first factors admit such an assignment to A retaining the relation spans.

## 1. Proof of the exact spectator test

At x∈P(A), let Q=A/O(−1) be the universal rank-three quotient, U_i=im(a_i∧−:Q→Λ²Q). Away from x=[a_i], U_i is a rank-two vector subbundle, and at its center it is still the exact rank-two reflexive sheaf Q/O·a_i, included by wedge. Pair Λ²Q and Q by the perfect wedge pairing with values in det Q. The fiber plane U_i(x) off the center annihilates the image ā_i of a_i in Q(x).

The relation span condition is equivalent to injectivity of the coefficient evaluation
```
R_C⊗A* → k^r,     z↦((ρ_i⊗a_i)(z))_i.
```
For every x, it stays injective after restriction to R_C⊗Q(x)*, since Q(x)*⊂A*. Equivalently, if vectors v_i in Λ²Q(x) satisfy Σ_i c_i⊗v_i=0 and ā_i∧v_i=0 for all i, then every v_i=0. The equivalence uses the natural inclusion R_C⊗Λ²Q(x) into the list of v_i and twists by det Q(x) via the wedge pairing. The conclusion also holds over every residue field.

Away from all centers, this is precisely directness of the column image sum ⊕_i c_i⊗U_i(x). The analogous row statement follows from R_B. Hence the projected wedge of S factors through a rank-2r direct sum of term images, with both surjection to and injection from that sum at every noncenter. Its rank is 2r there, so the Koszul lower and the explicit decomposition give rank = border rank = r. The sheaf image is the injection from the direct sum generically, but near a term center one needs prove it has the same saturated cokernel as that direct sum; merely counting fibers there would be insufficient.

Let x be any shared center and J={i:x=[a_i]}. On the **output side**, temporarily enlarge the summands for i∈J from U_i to the entire Λ²Q. Keep U_i for i∉J (bundles on a neighborhood after removing other centers). This enlarged source maps into C_s⊗Λ²Q and is still injective on the fiber at x by the above coefficient test: for i∈J the wedge condition ā_i∧v_i=0 is automatic because ā_i=0; for i∉J it is precisely the unchanged restriction. The enlarged map is locally a split subbundle injection around x. In its source the actual sum of the U_i is coordinatewise wedge on J. It follows that its cokernel in the original target is a locally free bundle plus the direct sum of the scalar cokernels Λ²Q/U_i for i∈J, each identified with the image of the next wedge and torsion-free. This proves torsion-freeness of the quotient by the term image sum, locally free away from the finite centers, with exact K-class
```
[C_s⊗Λ²Q] − r([Q]−[O]).
```
A parallel argument gives the identical property of the dual twisted row image quotient. These are quotients by the term sums. To get the cokernel of K_S itself, note that the map onto the direct sum term factorization is **surjective as a sheaf**: at x consider the dual of the split enlarged subbundle injection on the B-side. On an index i∈J, the composed map into U_i is scalar wedge; after dualizing the inclusions it maps onto the entire actual wedge-image sheaf U_i (though not a rank-two image on the literal ambient special fiber). For i∉J the corresponding quotient is a bundle projection. Alternatively the K_S image is exactly the product of the compressed wedge through the split enlarged B and C direct sums; the scalar blocks on the centers are the actual wedge maps and the other blocks are 2×2 isomorphisms. Thus the coker of K_S has precisely the torsion-free class displayed, and likewise on the dual side. No flat term center position assumption is required.

## 2. Transfer to M

In F750 replace the scalar-block spectator with K_S. Its active wedge rank is now 24+2r generically. If the combined geometric border rank were 12+r, the total generic term images would again be direct (rank2 each), and their classes fixed. Along codimension two of the special fiber on D, the spectator is a constant-rank subbundle map because its exceptional locus is finite. Thus the spectator source kernel is locally free/split there, and both spectator cokernels are locally free. The argument in all three F750 sections applies with these free spectators, exact class cancellation holding by §1. It would produce the impossible width-four paired active quotient. Thus border rank≥13+r, and independent juxtaposition of the upper gives equality.

## 3. Concrete fully supported companions

For every r≥4, take b_1,…,b_{r−1} and c_1,…,c_{r−1} as bases, with b_r and c_r each a sum of all earlier basis vectors with all coefficients nonzero. Both relations are 1-dimensional, coordinates nowhere zero. Choose any a_i that span A. The relation span then holds on each side. Already at r=4 the companion is of format 4×3×3, rank4, with all four independent short directions and a genuinely coupled 4-term circuit in each other leg; the shared-format tensor is 4×11×11 of geometric border rank 17. This conclusion is for that specified block tensor, not a generic tensor or a full matrix multiplication of format 4×11×11.

Larger nontrivial relations: for r=4k label the terms in four blocks of k, choose a_i equal to the four independent short basis vectors blockwise, and choose each k-dimensional relation R_B,R_C with invertible coordinate restriction to all four blocks. Each of the four blocks contributes an independent R*⊗short basis summand, so the relation span is exact. The two relation spaces can be chosen independently; no matched-coordinate scalar decomposition was assumed. The dimensions of both companion legs are 3k. For arbitrary r the test passes by exact linear algebra when these spans hold; no probabilistic or numerical assertion is needed.
