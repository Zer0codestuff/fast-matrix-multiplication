# F81 — any binary quotient-two counterexample has a minimal exterior size at most nine

**Reduction, not yet full q=2 exclusion.** Consider any nested Strassen-squared 49 center over F₂. If some algorithm of length ≤48 has quotient dimension ≤2 in any mode, a minimal-exterior such algorithm would have quotient exactly 2 and exterior size at most nine. With F77–F79 it is enough to consider:

| Exterior count | Actual nonzero coset occupancies still to check |
| ---: | --- |
| 7 | `(3,3,1)` |
| 8 | `(3,3,2)` |
| 9 | `(3,3,3)` |

## Minimal rewrite and maximum class size

Take a binary algorithm of length ≤48 whose quotient is ≤2 and whose exterior count is minimal among such algorithms. A pair of different exterior dyads P,Q in one quotient class has difference in W. If its difference N is rank one, F68 forces N to be one native dyad. The rewrite `P⊗a+Q⊗b=P⊗(a+b)+N⊗b` never increases length or quotient, and it strictly decreases the exterior count. Hence in every nonzero coset of a minimal-exterior representative, **all pairwise differences have rank exactly two**. F70 excludes q<2, so the representative remains in the quotient-two scope.

Every such rank-two clique has size at most three:

- Outside the relaxed outer-native pair space W*, use the F69 outer-rank atlas: if a factor in a point has outer Schmidt rank at least three, at most one neighboring point can differ by rank two, even in the relaxed coset. Thus any proposed clique of size four has only outer-rank≤2 endpoints. Use the complete F70 quartet atlas: require all four left factors distinct and all four right factors distinct. The independent enumeration of 48,960 compatible quartets contains **zero** with both four-distinct conditions. The `ranktwo profiles ... quartets 0` statistic is recorded in `strassen_nested_universal_quota2_pair_ranktwo_m0_new.summary`; cyclic transport to both other modes is as in F77.
- Inside W*, all points of a true nonzero coset are in the same outer leaf (F70). Strip the fixed outer dyad. In each of all three standard inner pair charts, enumerate all 225 possible rank-one inner dyads and group by their cosets modulo the seven-dimensional native *pair space* (not the four-dimensional tensor slice space). A pairwise-rank-two clique in a bucket is exactly a matching of distinct left and right factors. Over the nonzero cosets the exact maximum-matching histogram is `{1:90, 2:12, 3:12}` in each mode. All 36 inner gauges are isotopic, so this exact bound is independent of inner gauge.

There are at most three nonzero classes in a two-dimensional binary quotient; hence k≤9. With two active classes k≤6 already excluded by F77. At k=7 F78/F79 leave only `(3,3,1)`. With k=8 or 9 and all class sizes ≤3, the remaining possibilities are respectively `(3,3,2)` and `(3,3,3)`.

## Exact triple atlas prepared

`strassen_nested_quota2_gauge_triples.cpp` constructs every archived pairwise-rank-two triple of exterior dyads that can belong to a same true quotient class for some independently chosen inner gauges. Starting from the complete F77 rank-two pair union atlas, enumerate triangles in each nonzero relaxed quotient class; verify simultaneous membership of both within-class difference matrices in each inner leaf. The third difference is their sum, so then automatically native-pair-space member. It retains **97,362** compatible triple candidates out of 486,162 triangles, in **1,242** relaxed classes, with the exact compatible inner gauge bitsets. For the relaxed-zero class there are **7,560** one-leaf candidates, exhaustively reconstructed from the 36 inner native layouts. These numbers represent local candidates and membership, not proposed rank48 decompositions.

Next-stage C++ join (`strassen_nested_quota2_gauge_two_triples.cpp`) independently combines two actual three-point classes with a singleton/pair/triple, including the relaxed rank-one alternatives. No closure is asserted from that source before its exact status and resulting native row capacity are verified. No algebra was published or uploaded.
