# A1643 — Rank-one exterior slices are impossible regardless of support size or ratio strata

Scope: A1463's hypothetical rank-14 completion U of the active 21-slot six-square core. This closes the whole rank-one slice branch, not merely singleton supports, and not the full rank-152 problem.

Suppose the A exterior slice has matrix rank 1, with nonzero dyad D. In any 14-term formula for U let I be the support of the exterior coefficients α. The paired *lifted* dyads P_i=B_i⊗C_i for i∈I are linearly independent: a dependence in that packet would express its tensor in the same held mode using fewer than |I| independent dyads selected from the packet. This would give a formula for U with ≤13 terms, contradicting R(C)=14 after the inner projection. (Even without asserting independence, a single nonzero coefficient in the displayed equation below suffices to do the replacement.)

Choose j∈I and rewrite the actual slice equation D=Σ_(i∈I) α_i P_i as (P_j=(D−\sum_{i≠j}α_i P_i)/α_j). Make this exact change in the tensor decomposition, not just its A-exterior slice:
```
 Σ_(i∈I) A_i P_i = (A_j/α_j) D + Σ_(i∈I,i≠j) (A_i−(α_i/α_j) A_j) P_i.
```
Every paired new factor is rank one (including D by hypothesis), and only the D term now has a nonzero A exterior coefficient. Outside I coefficients were already zero. The new formula for precisely the same U still has width 14 (any zero projected atom would itself already contradict R(C)=14). It has a singleton A circuit, forbidden by A1642. This does not rely on any sign, parameter δ, finite span ansatz, restrictions on the ratios, or supposition that one is already a singleton.

Consequently all three exterior slices have rank exactly 2 in any completion, since their prescribed grouped form contains at most two dyads and the s³ coefficient makes each nonzero. In particular any size-three A circuit must have lifted paired ranks (3,2) in the cyclic (B,C) order. Adjacent size-three circuits cannot have the identical support: viewed in their common paired mode that would force the same lifted set to have ranks 3 and 2. Thus if two circuits have size three, their intersection is exactly two (no singleton intersection by A1642) and the third has size at least four by A1641.

The elementary packet rebasing extends as a useful lemma: if an exterior slice has rank r and its actual paired dyad span contains r rank-one dyads summing to the slice, those r dyads need not be assumed independent of a selected old basis; choose a basis of the span that includes them and complete it with old dyads. Then the same U admits exterior support of size at most r. For r=2 here, this would contradict the size-two and singleton exclusions. In particular, for a rank-two exterior slice, its true lifted paired span contains **no** two-dyad splitting of the prescribed slice, even though unrestricted rank of the slice is exactly two. This isolates an exact algebraic target for the larger circuits.
