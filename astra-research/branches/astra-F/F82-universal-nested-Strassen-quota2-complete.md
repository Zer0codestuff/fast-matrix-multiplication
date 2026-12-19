# F82 — complete universal binary quotient-two exclusion around nested Strassen-squared

**Theorem.** For every binary nested Strassen-squared 49-term layout, allowing independently chosen optimal inner Strassen schemes at all seven leaves and an outer isotopy, every binary decomposition of the 4×4 matrix-multiplication tensor with at most 48 products has

`dim((V+W)/W) ≥ 3`

in each of the three pair modes, where W is the native 49-dimensional pair space and V the candidate pair space. This is a uniform **neighborhood theorem**, not a global binary rank≥49 theorem and not an integral rank48 result. No publication or lift claimed. F70 proves q≤1 impossible; here q=2 is exhausted for all exterior counts.

## Finite reduction

Take, if one exists, a candidate of length ≤48 and q≤2 minimizing the number of exterior pair dyads. Merge repeated exterior dyads at no cost (if some coefficients cancel, this decreases the count). If two distinct exterior points P,Q in one quotient class have rank-one difference N, then N is native by F68. Replacing `P⊗a+Q⊗b` by `P⊗(a+b)+N⊗b` decreases the exterior count without increasing length or quotient, contradiction. Thus every coset is pairwise rank-two in this minimum. F81 establishes that it has at most three points: the exact outer-rank atlas excludes Schmidt-rank≥3 endpoints in a pairwise-rank-two four-clique outside W*, and the exhaustive F70 compatible four-point census has zero cliques with four distinct left factors and four distinct right factors; inside the relaxation W*, the single-leaf native inner pair-space census has maximum matching three in every external coset. There are only three nonzero quotient classes at q=2, so the minimum exterior count is at most nine. It is at least seven by F77. At seven, F78/F79 leave only `(3,3,1)`; at eight only `(3,3,2)`; at nine only `(3,3,3)`. Hence each remaining case has two three-point classes and one class of size s=1,2,3.

## Complete all-gauges three-point atlas

The complete F77 pair atlas contains every rank-two pair allowed for some independent inner gauge choices. For each nonzero relaxed quotient class, form the graph of its allowed pairs. A true three-point class must be a triangle, and the two differences from a reference must belong simultaneously to each leaf's actual inner space. The third difference is their sum, so simultaneous membership includes it. Intersect the actual bitsets of all 36 exact binary inner Strassen layouts for both leaf blocks. Exactly **97,362** compatible triple candidates of **486,162** examined triangles remain, in **1,242** nonzero relaxed classes. Separately enumerate the relaxed-zero classes in each leaf's exact inner native pair space, retaining only true exterior endpoints and rank-two differences. This gives **7,560** compatible candidates, including their correct gauge masks. No gauge sample assumed; all 36^7 possible independent leaf assignments are represented by per-leaf bitsets.

## Exhaustive join of the two three-point classes

The two chosen true classes must be independent in the true quotient plane. Their relaxed quotient labels q1,q2 are known; the third label is q1+q2. Both labels cannot be zero unless all three classes are in W*, forcing all exterior points into one outer leaf by the cross-representative relation; this is impossible by the single-leaf selector (F71). For the nonzero-together cases, enumerate every unordered pair of relaxed labels with a triple in the atlas, including equal nonzero labels (rank one in the relaxed quotient). Canonicalize by the six verified generators of the common inner GL₂³ action; all gauge lists and bitsets are preserved under the corresponding basis transport. There are **773,145** label pairs in **5,325** orbits, checked for closure and orbit size. Reversing the two triples has no effect on incidence rank or maximum row count.

For a label of the third class:

- if nonzero and s=2 or 3, use the complete F77 pair atlas or the complete triple atlas respectively;
- if nonzero and s=1, enumerate all rank-one dyads with that exact relaxed label. View the label as a 4×4 array of 9-bit outer quotient entries. Choose a nonzero inner-left row r; its left outer vector must be one of the 15 nonzero vectors. For each guess and each inner-right coordinate s, list **all** outer B-column vectors giving the desired quotient entry. Then all other outer A-columns are determined by testing the 16 vectors against all fixed B-columns. Full Cartesian enumeration gives exactly the desired rank-one singleton points, even when the class has no rank-two anchor;
- if relaxed zero, the third class lies in one unknown leaf e, and its exterior representatives must have a nonzero gauge-specific inner quotient there. Use the complete index of its relaxed-native singleton, pair, or triple choices by `(e,gauge,inner quotient)`; require equality to the inner quotient of the sum of the two nonzero-relaxed representatives. The outside leaves of that sum must already be in their actual W_j. A common representative sum that does not land in W is rejected, never counted as a real plane.

For each choice, intersect per-leaf gauge membership of all within-class differences and of the cross representative sum. Their formal relation basis has `(3−1)+(3−1)+(s−1)+1 = s+4` columns. In a compatible leaf/gauge its exact native coordinate rows follow from the independent native dyads. Union all nonzero patterns over allowed choices (deliberately over-approximating choices within a whole gauge arrangement). A successful ≤48 candidate must omit at least `7+s` native dyads, whose output directions are distinct, so needs at least `7+s` distinct nonzero rows. The computed unions certify the opposite:

| Third size s | Compatible full relation frames | Maximum distinct nonzero row count | Needed |
| ---: | ---: | ---: | ---: |
| 1 | 603,948 | 7 | 8 |
| 2 | 32,832 | 7 | 9 |
| 3 | 0 | not applicable | 10 |

These eliminate the three remaining occupancies. In particular there is no need to test an unbounded quotient-two bucket size: the minimum-exterior rewrite converts any purported candidate to the capped form first.

## Transport and replay

The outer native F0 set is verified invariant under both cyclic mode rotations, and an inner length-seven binary scheme transports to one of the same 36 verified layouts. Thus the mode 0 result rigorously covers all three modes without requiring symmetry of an individual gauge assignment. Independent mode-1 and mode-2 exact runs are retained in the same project.

In `class-seeds/arbitrary-single`, after the F74, F77 and F81 replays:

```sh
clang++ -O3 -std=c++20 strassen_nested_quota2_gauge_triples.cpp -o strassen_nested_quota2_gauge_triples.run
clang++ -O3 -std=c++20 strassen_nested_quota2_gauge_two_triples.cpp -o strassen_nested_quota2_gauge_two_triples.run
m=0
./strassen_nested_quota2_gauge_triples.run strassen_nested_quota2_gauge_pair_union_m$m.txt \
  <strassen_nested_quota2_gauge_line_join_m$m.in \
  >strassen_nested_quota2_gauge_triples_m$m.txt 2>strassen_nested_quota2_gauge_triples_m$m.log
for s in 1 2 3; do
  ./strassen_nested_quota2_gauge_two_triples.run strassen_nested_quota2_gauge_triples_m$m.txt \
    strassen_nested_quota2_gauge_pair_union_m$m.txt "$s" \
    <strassen_nested_quota2_gauge_line_join_m$m.in \
    >strassen_nested_quota2_gauge_two_triples_m${m}_size$s.txt \
    2>strassen_nested_quota2_gauge_two_triples_m${m}_size$s.log || exit
done
```

All proof sources and output ledgers remain local. The 260k-case C5 and DPS frontiers are separate from this result.

**Final replay:** all nine independent mode/occupancy checks completed and agree exactly (mode 0,1,2 × s=1,2,3). Verified aggregate `strassen_nested_quota2_complete_summary.json` records every case. Separately, the older structurally different fixed-center plane search completed for fully independently gauged center index 222 / source id 264, mode 0, with 3,141,148 planes and 5,877,351 selected exterior sets, zero binary candidates; this is a corroborating fixed case, not a premise of the universal proof.
