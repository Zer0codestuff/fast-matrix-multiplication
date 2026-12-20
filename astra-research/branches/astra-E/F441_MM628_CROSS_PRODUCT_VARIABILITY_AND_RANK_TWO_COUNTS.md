# Cross-product span must move, and ≥35 rank-two physical factors on each side

Exact 6×2×8, characteristic zero. In the remaining generic l=6 chart, the cross-product rowspace of dimension14 in the 48-dimensional physical outer dyad space cannot be constant as the contracted direction varies. As consequences there are at least 35 physical rank-two factors on each input leg. This is a new necessary condition, not a rank≥69 proof.

## A 14-space of cross dyads cannot contain 34 relevant rank-one conics

Write the two first-input coefficient columns u_r,v_r in D* (dim6), and the top/bottom right coefficient rows x_r,y_r in U* (dim8). The cross-product rowspace is

  V_t = span_r[(u_r+t v_r)⊗(y_r−t x_r)] ⊂ D*⊗U*.

Suppose V_t=V is constant on a dense open, with dim V=14. For every r, the polynomial coefficients u_r⊗y_r, v_r⊗x_r, and v_r⊗y_r−u_r⊗x_r are then in V. If either input pencil is rank one, the corresponding projected diagonal [u_r⊗x_r]=[v_r⊗y_r] in (D*⊗U*)/V is zero: for rank-one A, use v proportional u and both cross dyads (including the endpoint v=0 case directly from the linear coefficient); the right case is symmetric. But the full diagonal term yields the identity between the 48-dimensional physical dyad and output spaces. Its projection modulo V has rank34. Therefore choose 34 doubly-rank-two slots whose projected diagonal classes are independent. Each gives a rank-one conic in P(V), parametrized by the polynomial above; its plane spans three dimensions inside the corresponding 2×2 rectangle, with missing class a nonzero line modulo V. The conics are distinct, since equal conic curves have equal physical 2×2 rectangles (take both projective projections), giving equal missing class lines.

For generic left direction a, the contraction V→U* has rank8 by strong normalization, so the kernel has dimension6. Each of the 34 conics meets this kernel in one point, because its left projection is a degree-one map onto its projective line, and the rank-one condition makes contraction vanish if and only if that left direction annihilates a. For generic a these 34 points are distinct: any pair of different conics has only finitely many common points, and their left hyperplanes can be avoided. Inside the kernel projective P⁵, the rank-one set is defined by the 2×2 minors, all quadrics. If zero-dimensional, five general linear combinations of its defining quadrics cut a zero-dimensional scheme containing it (successively avoid the finite number of positive-dimensional components), of degree at most 2⁵=32. Hence the rank-one locus in this kernel has positive dimension. Since a is generic, the full rank-one locus in P(V) must have dimension≥2: otherwise a generic left hyperplane cuts every nonconstant projection curve component in finitely many points and misses the finitely many constant projections.

On the other hand V is the dual image of the nonsingular product D×U→P and defines a reduced (s,t)=(6,14) Steiner bundle over P(U)=P⁷. The (1,1) jumping-pair locus is exactly the rank-one locus in P(V). By [Arrondo, Theorems 2.8 and 3.7 and the proof of 3.7](https://arxiv.org/pdf/0807.1645), its dimension is at most 14−7−6+1=2, and equality is impossible here: the rational-curve case has dimension1, the Veronese case has ambient t=6, and the higher-dimensional scroll case requires s=2 or n=1 (the splitting h=rf+(h−rf) forces r=1 when t>n+s). Here s=6,n=7,t=14. Thus dimension≤1, contradiction.

## Counting physical rank-two input pencils

At each generic contracted direction t choose physical inner bases adapted to that direction. In the projected diagonal identity into (D*⊗U*)/V_t, every term with left-rank-one physical coefficient vanishes on the diagonal using the second left column and bottom right row, because its A second column is proportional to the first. Thus only the slots with physical left rank two are needed in this projected identity, and their fixed output vectors must span at least the 34-dimensional row image of the projected identity. Under the physical output identification this row image is the annihilator of V_t. If there were exactly 34 such slots, their fixed output span would have to equal it for every generic t. This would make V_t constant, impossible by the first part. Hence at least 35 left slots have rank two. Using the other physical diagonal identity gives the same count for the right slots. In particular with R=68 the two sets overlap in at least two slots.

This argument uses the constancy of the *rowspace of physical paired dyads*, not the coordinate-image product space P_t⊂k^R. No assertion is made that either set size is exactly35 or that all such scenarios are excluded.

## At least 15 slots have both factors rank two at R=68

Let L,R′ index the two rank-two sets, d=|L∩R′|, and z count slots in neither set. Let E_L,E_R be the spans of their fixed output vectors. Both contain the annihilator of every V_t, so their intersection has dimension at least 48−dim(∩_t V_t)≥35. Because W is onto and at most z columns lie outside L∪R′, their sum has dimension at least 48−z. Thus

  48−dim(∩_t V_t) ≤ dim(E_L∩E_R) ≤ |L|+|R′|−(48−z) = R+d−48.

Therefore d≥96−R−dim(∩_t V_t); at R=68 this is at least 15. This refines the overlap-only count without any general-position assumption on W.
