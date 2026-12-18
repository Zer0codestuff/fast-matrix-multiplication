# The 15-gate ordinary template admits arbitrary fixed or one-marker affine lifts

This is a property of the **linear** implementation, not a way to assert new rank identities. It applies to any phase and any exact weight-normalized modification of a triangle's eight forms of the type
```
f_t → f_t + sum_i a_(t,i) P_i + sum_(j,v) b_(t,j,pos(v)) Q_j(v),
```
where v ranges over the three vertices, one has a fixed finite number of global pivot signals P_i and one-vertex pivot families Q_j, and the coefficients depend on the oriented orbit roles but not the concrete vertex labels. The pivot values may be arbitrary linear forms in the physical input. For every directed ordinary triangle, every target must first be normalized to the template's projective sign; output signs remain free. Fixed known scales can be moved to the pivot-cache values or counted separately in the usual model.

## Constructive extension

A template state s is a triple of signed colour digits. In every tree transition a→b there is a known sign ε∈{−1,1} so b and εa differ in exactly one arc, e. Then f_b=ε f_a+δ_e. For a fixed pivot P, assign any coefficient h_s to each helper state and the desired coefficients to terminals. In the transition, replace δ_e by δ_e+(h_b−εh_a)P, a shared signal indexed by the arc position and its endpoints.

For one marker v, keep only the tree edges changing the single arc **opposite** v. On these edges impose h_b=εh_a so a transition never depends on a vertex absent from its own arc. Any resulting connected component has the same two incident signed colour digits up to overall sign. Two distinct terminal forms do not agree in two arc positions even up to sign: their projective Hamming distance is at least two (the eight incidence rows of the cube share at most one edge entry). Consequently a component contains **at most one terminal**. The all-zero root component has no terminal, because both its incident digits remain zero whereas each terminal has all three digits nonzero. Assign the specified coefficient at the one terminal if present, or zero otherwise, and propagate along that forest with the edge signs. This satisfies every imposed equality. Each modified transition consequently uses only Q_j evaluated at its own two endpoints plus fixed P_i values. Free one-arc seeds may need a corresponding shared shifted version as well, built once per arc.

The original 15 paid tree transitions remain 15. All extra expressions are fixed in number of types, and each concrete type is evaluated at one directed pair: at most O(d²) extra linear operations including nonunit scales. No generic compatibility relationship among the target coefficients is needed. The three phases have the same terminal set with different row order, so the exact same proof applies to each. In particular any subsequent exact fixed or one-marker rank identities, even with cubically many affected terms, can preserve the leading additive coefficient 53/8 when their pivots are available in O(d²) added work.

## Multiple markers

For a pivot signal on a specified pair (u,v), only the connecting arc can supply that signal via pair precompute. Remove those connecting-arc transitions, and propagate signed equalities across the remaining components. Feasibility is exact: within each component, the prescribed terminal coefficients must agree up to the tree-path sign, or agree with zero if connected to the all-zero root. If this condition holds, the same extension gives the same O(d²) budget. It is not universal for arbitrary two-marker assignments on the particular template saved here. For a genuinely three-marker pivot there is no eligible transition using only one arc; no such general compression claim is made.

The small independent audit_template_affine_lift.py audits the signed forest structure, 825 consequences of exact rational test profiles, and the two-marker component sizes. It reproduces E12-TEMPLATE-AFFINE-LIFT.json. The proof of the arbitrary one-marker claim is the signed-component argument above, not the sampled coefficient tests.
