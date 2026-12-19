# F85 — quotient-three eight-exterior footprint: rectangle case excluded

For a binary ≤48 candidate at q=3,k=8 in any of the independently gauged nested Strassen-squared centers, at least nine native products are omitted. Their output directions span dimension at most five by F71. If nine omitted directions span dimension four, they are **all nine** points of a single Segre rectangle from F83. The rectangle case is impossible when the exterior output coefficient rank is five; if that rank is four, the rectangle remains open with sharply constrained quotient occupancies. Separately, eight threshold profiles cover the dimension-five omitted span. This does not exclude the remaining q=3,k=8 case.

## Rectangle case: track exterior output rank separately

Let K be the five-dimensional formal kernel of the quotient map on the eight exterior points, T the map from the dual of the 16-dimensional physical output space to K listing the exterior coefficients, U=im T, and S the corrective incidence on the nine omitted slots. If the omitted outputs span dimension four, then rank T is four or five. Only for v in U does S(v) necessarily evaluate a covector on the physical output rectangle: S(T(phi)) is exactly the evaluation of phi on the nine omitted vectors. In particular S|U has rank four.

**Rank T=5.** Here U=K. Each within-class relation between two exterior dyads gives a correction of rank≤2, hence has zero incidence by the rank0/1/2 obstruction of F83 (which needs only eight slots). These within-class relations span a space of dimension 8−m, where m is the number of occupied true quotient classes; hence m≥7. There are exactly seven available classes, so m=7, with one doubly occupied and the rest singletons. The within-class relation spans ker S. Choose one representative in each of the seven classes. Their ordinary 4-dimensional Fano relation code is a subspace of K that intersects ker S trivially: the doubled class relation is the only nonzero kernel element and uses the other point. Thus S identifies this Fano relation space with the rectangle output dual. The seven Fano lines give seven nonzero incidences of corrections with matrix rank≤3, all of rank exactly three by F83. These are an affine hyperplane minus one point, impossible by the profile certificate in F84. That certificate only requires incidence on eight given omitted slots, so it applies to any choice of eight slots of the complete nine-point rectangle.

**Rank T=4.** Now U is a hyperplane of K and S|U is injective. No within-class relation of two points can belong to U, by F83 (rank≤2). Three equal-class points would yield all three pair relations on a binary line, so at least one would belong to any hyperplane, impossible. Each true class therefore has at most two points, and the feasible occupancy patterns are (2,1,1,1,1,1,1), (2,2,1,1,1,1), (2,2,2,1,1), (2,2,2,2). Each within-class pair lies in the same nonzero coset modulo U. In the first of those patterns, three Fano lines pass through the doubled class and each has a unique three-point lift in U. Among the four lines not through that class, an even number must have their unique three-point lift outside U, since the four line vectors sum to zero. If all four are in U, all seven line directions again lead to F84, closing that subcase. If two or four are outside, the same argument no longer suffices. Do not equate physical omitted-output span with rank of T without checking this distinction.

## Dimension-five geometry

Enumerate the positive integers e_i = dimension of the selected output-direction span in leaf i (each in 0..4, omit zeros below). For each profile use its exact greedy weighted outer-matroid lower bound; the threshold bound must be ≤5 and the number of supported omissions must be at least nine. Apart from the dimension-four (2,2,2) collinear rectangle (discharged above), the complete profile list is:

| Positive e_i | Max possible points | Weighted-bound profile count on the fixed seven labeled leaves |
| --- | ---: | ---: |
| 2,1,1,1,1,1,1 | 9 | 7 |
| 2,2,1,1,1 | 9 | 30 |
| 3,1,1,1,1 | 9 | 15 |
| 3,2,1 | 9 | 18 |
| 4,1,1 | 9 | 9 |
| 2,2,2,1 | 10 | 12 |
| 2,2,2,1,1 | 11 | 6 |
| 3,2,2 | 11 | 9 |

The weighted lower bound is exactly five in every row of the table. To enumerate exact output subspaces, fix any maximizing independent set I of available outer directions with total inner dimensions five. For each of its leaves choose an inner subspace E_i of the prescribed dimension. For any other selected leaf j, expand its outer direction in I. The admissible E_j are exactly those contained in the intersection of E_i over the nonzero expansion coefficients, which is both necessary and sufficient for matching dimension five. Choose at least nine actual native output directions, taking only those realized in one common inner gauge within each leaf. One can choose *exactly nine* that still span dimension five unless all omitted outputs span dimension four, already excluded.

Finally, because F82/F84 exclude every smaller quotient or exterior count, an actual candidate at (q,k)=(3,8) cannot have a rank-one difference of dyads in one quotient class: the same replacement with its native difference would lower k without increasing q or the product count. Thus every pair within a true class has rank-two difference, and each true class has at most three points by F81. Distinct formal within-class relations inject as actual distinct nonzero corrective covectors in the dimension-five case. If the admitted rank-two incidence covectors for a gauge footprint span dimension r, the number m of occupied classes must satisfy m≥8−r.
