# F72 — six exterior dyads, quota two, with one coset containing four products

This is a conditional shape restriction, not a rank48 construction or a full quotient-two exclusion.

Let a prospective binary rank≤48 decomposition relative to a nested Strassen-squared center have exactly k=6 exterior dyads and quotient dimension q=2 in some mode. By F71 there must be at least seven omitted native dyads and their output directions span the exterior coefficient space H of dimension exactly four. If an exterior coset has four points, the only possible unordered coset occupancies are `(4,2,0)` and `(4,1,1)` (among the three nonzero classes). In either case choose exactly three native within-coset differences for the four-point class, with a fixed base P. The remaining fourth generator of the relation space among exterior quotient images can be taken as `P'+P''` for the other class in `(4,2,0)`, or as `P+P'+P''` in `(4,1,1)`. It belongs to the native pair space, and the 3+1 relations form a basis, since the rank of the quotient images is two. Thus on rewriting the exterior contributions in the independent native pair basis, the coefficient incidence of each native point is a 4-bit row. The first three bits are precisely the incidences on the four-point class's differences.

The F70 exact enumeration proves that among all native points there are at most three different **nonzero** first-three-bit rows for such a class. A zero first-three-bit row can only contribute one nonzero full row. Hence there are at most `3·2+1=7` distinct nonzero full incidence rows. But at least seven omitted native output directions require seven distinct rows. Therefore exactly seven native dyads are omitted and all seven possible nonzero rows occur among the omissions. The three nonzero 3-bit projections must be linearly independent: otherwise the seven rows would span at most a 3-space, whereas the omitted output directions span H of dimension four. As the four coordinate output vectors are linearly independent, the seven omitted directions are exactly of the form

`{c, a, a+c, b, b+c, d, d+c}`

with four independent vectors c,a,b,d. They are three rank-one lines through the same central factor c.

A sum of two distinct nonzero binary rank-one dyads in the outer×inner output factorization remains rank-one iff they share one factor. For each of the three lines through the central native direction `c=c_i⊗d_i`, both side points must therefore share the central outer factor (an **inner line**), or both must share the central inner factor (an **outer line**). Distinct outer lines through the central outer factor use disjoint pairs of other outer leaves. If g is the number of inner lines, the only possible positive affected-leaf dimension profiles are:

| g | e_i profile | extra restriction |
| ---: | --- | --- |
| 0 | `(1,1,1,1,1,1,1)` | central outer leaf is the central Strassen direction; all seven inner output directions agree |
| 1 | `(2,1,1,1,1)` | central outer leaf is the central Strassen direction |
| 2 | `(3,1,1)` | central inner direction is central in its inner Strassen scheme |
| 3 | `(4)` | excluded by F71's decomposable one-leaf selector |

The g-dependent conditions follow since among the seven native directions in a single Strassen frame only the central vector lies on two or more of their three lines. The rank profile `(2,2,1)` and the rectangular `(2,2,2)` from F71 are **also excluded in this occupancy branch**. In particular a candidate with eight or nine omitted native products cannot have a four-point exterior coset at this minimum k. The open occupancies at k=6 without a four-point class are `(3,3,0)`, `(3,2,1)`, `(2,2,2)`; the first three rows of the table remain open even with a four-point class. No claim is made for k>6.

This statement uses the three replayed F70 `four 0 -1:48960` counts, and the native output rank/line profile and selectors replayed by `strassen_nested_output_capacity.py`. It requires no additional computational assumption.

## Exact closure of both four-point occupancy patterns

**The two four-point branches `(4,2,0)` and `(4,1,1)` are now fully excluded.** In each of all three modes, refine the 48,960 F70 compatible four-point cases by the occurrence counts of each of their three nonzero incidence rows (not just how many distinct rows there are). Sorted multiplicities, with exact frequencies per mode:

| multiplicities of the three patterns | frames |
| --- | ---: |
| (1,1,1) | 9,180 |
| (1,1,2) | 18,360 |
| (1,1,3) | 9,180 |
| (1,1,4) | 3,060 |
| (1,2,2) | 9,180 |

Every frame has a singleton prefix pattern. Appending one bit then gives at most six distinct nonzero full rows (not the seven necessary); the case is impossible. These finite frames treat the exterior class outside the relaxed W* of F70. If that class instead lies in W*, all of its points have the same outer leaf (F70 §2); hence all its within-class differences, and all old native occurrences with nonzero prefix, lie in that leaf. The previous star argument would force all six noncentral omitted outputs to lie there, and therefore their central sum too; this is the forbidden single-leaf case. A class of size four cannot contain an endpoint with an outer factor Schmidt rank≥3 by F69. Thus the finite census and W* split exhaust the two occupancy patterns in **all** independently gauged centers. Only `(3,3,0)`, `(3,2,1)`, `(2,2,2)` remain at q=2, k=6.

Replay `./strassen_nested_universal_escape.run higher star <strassen_nested_universal_escape_outer0.in` (and modes 1,2), reading the `profiles` line. The proof only uses the singleton frequencies; the optional `starframes` bit checks also return zero.
