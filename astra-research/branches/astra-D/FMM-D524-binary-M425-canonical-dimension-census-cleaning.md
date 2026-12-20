# The cleaned-strip theorem sharpens canonical count profiles beyond d20

Use D381: a globally minimum-d, maximum-compatible binary rank32 witness can be taken with x=D+ell. Here ell is physical compatible dimension, q is projected wrong dimension, z mixed, y orthogonal, w high. Use projected wrong spaces K_bad (all mixed/orthogonal) of dimension m, and K_orth of dimension k. Let r_o be the identity dimension already spanned by the projected orthogonal terms alone. Count these quantities in the actual basis, not all potential plane sections.

For each missing color let X_i be the span of the physical directions of the projected orthogonal terms on its plane. Their wrong components have form (0,p,p) and the two analogues. The kernel of the three-plane wrong-sum map consists exactly of common triples p∈X_0∩X_1∩X_2. The corresponding sum of projected nilpotent inner lifts is I₂⊗p, since the sum of the three nonzero scalar rank-one trace-zero matrices over F₂ is I₂. Thus
  r_o=dim(X_0∩X_1∩X_2),   Σdim X_i=k+r_o.
The dimension of the physical directions of all orthogonal coordinates is at most k−r_o: the common r_o-dimensional subspace appears three times. This proof includes nontrivial collapse after physical projection.

Extend a basis of K_orth by m−k actual mixed syndromes, and extend those to all q by q−m actual high syndromes. The total physical coordinate span E of the projected wrong space therefore has
  dim E ≤ k−r_o + 2(m−k) + 3(q−m).
Every needed coordinate lift comes from actual rank-one atom tags of the original terms. Adjoin enough literal rank-one lifts to L; after cleanup every high's three wrong tags are clean, all compatible and bad terms project to zero, and the high diagonals span M/L'. Hence D448/D451/D473 give
  ell + k−r_o + 2(m−k) + 3(q−m) ≥ 13.

There is also a tighter independent projected rank test. Write r_b for the identity dimension spanned by the projected bad terms, whose full span has dimension m+r_b. Its trace rank is at most m−k, so D286 gives r_b≤m−k+floor(m/2); the number of bad terms gives r_b≤y+z−m; and adding z mixed to the orthogonal span gives r_b≤k+r_o+z−m. The full projected span has dimension 20−ell+q, and w highs add at most w, hence r_b≥20−ell+q−w−m and r_b≥r_o. Combine these with D287 and the obvious exact bounds k≤m≤min(q,k+z), 0≤r_o≤min(y−k,floor(k/2)).

Reproducible exact integer loop binary425_D524_canonical_profile_cleaning_dimension.py; input the existing D287 archived integer tuples; output compressed binary425-D524-canonical-cleaning-profile-census.json.gz and plain log. It independently gives precisely the three d20 count families of D474, with the respective upper E capacities 4,3,3. Beyond d20 it cuts canonical d21 from 13 to **7** count families (22 to 8 raw dimension tuples), d22 from 22 to **12** (53 to 17), d23 from 25 to **13** (63 to 22), d24 from 40 to **24** (133 to 43), etc. These are necessary profile reductions if d is the minimum, not a proof of feasibility or a new numerical lower bound on d.

The d21 list is especially useful if d20 is closed: (16,3,5,8), (18,0,7,7), (18,1,5,8), (18,2,3,9), (19,0,5,8), (20,0,3,9), (20,1,1,10). In (16,3,5,8), ell=8 and the E bound is exactly5, so every upper-dimension inequality in the cleanup must be saturated. This is a separate future tractable small-profile target.
