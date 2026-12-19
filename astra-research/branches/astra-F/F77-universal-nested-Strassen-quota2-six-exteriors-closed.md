# F77 — balanced quota two at six exterior dyads closed for all nested binary gauges

**Result.** In any mode of any independently isotoped nested Strassen-squared 49-term center over F₂, a binary rank≤48 decomposition has quotient dimension at least two (F70). When the quotient is exactly two, it must use **at least seven exterior dyads**. This answer does not rule out quotient two with seven or more exterior dyads, does not rule out rank48 globally, and does not construct an integral rank48.

F71 already gives at least six exterior dyads when q=2. F72–F74 exclude all possible occupancies at k=6 other than `(2,2,2)`. This note proves that last case without limiting the choice of the seven inner gauge layouts. The case q=2 with a singleton in one of only two occupied independent classes is impossible because its factor would have to vanish. When all three classes are occupied, the only k=6 partitions are `(4,1,1)`, `(3,2,1)`, `(2,2,2)`; with two occupied classes they are `(4,2,0)`, `(3,3,0)` after excluding a singleton. No occupancy is left out.

## 1. Complete atlas of possible rank-two pairs, all inner gauge choices

Write W for the true native pair space, `W*=W0⊗ Mat₄(F₂)` for its outer-native relaxation. The seven independent outer dyads p_i are fixed after an outer isotopy. The exact inner M₂ rank-seven census (F74) proves that each inner native pair space is one of 36 possible binary pair spaces; it gives its seven independent native dyads and a coefficient coordinate for every element of each space. The enumeration below combines possible gauges separately for each leaf. It is not a sample of the nominal 36^7 possible full assignments.

Each occupied class has two exterior points, with difference in W. By F75 the difference has rank **exactly two**: rank one would be a single native dyad, contradicting the capacity of a 3D output subspace together with seven omissions. Write the two exterior rank-one points as `A₁⊗B₁`, `A₂⊗B₂`; the two left factors, and separately the two right factors, are independent. Regard A_ℓ and B_ℓ as 4×4 maps from an inner dual to an outer factor. If their difference lies in W*, the combined left image `L=im(x↦(A₁x,A₂x))` in F₂⁸ and the combined right image satisfy the F69 bilinear outer constraint, because every inner contraction lands in W0. For a given L compute the exact allowed right subspace Z. The F69 subspace check excludes left dimension four whenever both pairs of maps are independent (and symmetrically limits the right dimension). Thus enumerate all RREF L in dimensions 1,2,3, all four combined left columns spanning L, and all four right columns in Z. Require each pair of maps to be independent, and order by the distinct left factors to avoid the duplicate pair orientation. This is every rank-two pair in W*, not just generic pairs or those of a fixed gauge.

The native outer coordinate membership table splits each pair difference uniquely into its seven inner block matrices. In each leaf, keep the pair iff at least one of the 36 inner spaces contains its block. This necessary condition is also sufficient for some gauge assignment for this *one* pair; joint membership is handled below. Output the two rank-one endpoint matrices and their common relaxed quotient coordinate, an exact packed 144-bit vector (16 inner-coordinate pairs × 9 quotient bits). Mode 0 counts: **6,209,775** unordered rank-two pairs considered after the outer condition, **701,487** passing the per-leaf membership tests, occupying **23,059** relaxed classes including zero; 186,165 in zero. These counts are not solutions; only individually allowable pairs.

## 2. Turning gauge membership into an exact obstruction

Call the three pair differences U₁,U₂,U₃. Any one chosen representative from each class has sum E in W because the three true quotient images form a line. Each difference and the cross sum are linear combinations of the six exterior points whose quotient images vanish; they form a basis for the formal relation domain (the three within-pair differences and one cross relation). The exterior corrective expression uses the four native coordinate columns of U₁,U₂,U₃,E. At least seven native dyads are truly omitted, which require at least seven different nonzero rows across these columns: equal rows would give equal omitted output directions. This is exactly the same necessary incidence test as F70/F75.

Given the four block matrices in one leaf, intersect their membership bitsets over the 36 gauges. If empty, whole choice is impossible. Otherwise use the exact gauge coordinate lookups for the four block matrices to obtain all row patterns allowed at that leaf over each compatible gauge. Take the union of patterns over all leaves and over all these gauge choices, without enforcing simultaneous selection. This is an upper bound on the number of row patterns of every actual choice. Nothing in this step can discard a possible candidate whose seven omitted output directions are distinct.

## 3. Exhausting the relaxed quotient ranks

The projection from the true quotient plane to the relaxed quotient has rank 0,1,2.

- **Rank 0.** All exterior points have relaxed class zero. Each true class lies in a single outer leaf (F70); the three representatives must all belong to the same outer leaf, since a leaf occurring just once in their sum in W would force its exterior representative to be native. Hence all omissions are one-leaf and impossible by the F71 decomposable selector.
- **Rank 2.** All three relaxed classes are distinct and nonzero and form a line. Join their archived pairs through a hash on the relaxed class. Enumerate each line up to the exact common inner GL₂³ action; this changes all inner pair bases together, preserves the family of 36 gauge spaces, and permutes exact row patterns. The six generators act by explicit invertible inner maps and are checked to permute the complete relaxed bucket list with correct multiplicity. Lines are traversed by complete orbit BFS, checking orbit size divides 216. For each representative, intersect the leaf gauge masks of each choice of three pairs and the cross sum as in §2. Mode 0: **191,142** lines covered by **2,184** exact orbits; **444,823,910** pair triples after the first two membership screens, 28,308,468 possible all-three difference memberships, **795,096** possible also with cross-sum membership. The largest union of distinct nonzero rows is only **six** (counts `2:1368, 3:17244, 4:525204, 5:247392, 6:3888`). Neither relabeling points within a pair nor choosing another cross representative need be run: switching the representative adds some U_i to E, merely an invertible relation coordinate change. At least seven is impossible.
- **Rank 1.** One pair is in relaxed class zero and the other two share a single nonzero relaxed class. The pair in class zero is in one outer leaf i. It has both endpoints exterior to the true W_i but difference in W_i. For each possible gauge in this leaf, index its pairs by the nonzero inner quotient of its first dyad; the other endpoint has the same quotient. This leaves 11,529 pair choices, 24,192 gauge sites. Choose the two other pairs in a representative nonzero relaxed class, applying the same verified group action (23,058 nonzero classes, **258** orbits in mode 0). Outside i the cross sum of their representatives must already be in W_j; at i it must have nonzero inner quotient equal to the indexed zero-class pair's inner quotient. This is exactly the condition that the full cross sum be in the actual W while keeping that pair exterior. Query every possible exceptional leaf and gauge. Mode 0: 76,545 two-pair cases meet the difference membership checks; **723,168** indexed compatible triples. Max union count again **six** (`3:51840, 4:458784, 5:205632, 6:6912`). Therefore this case is impossible too.

## 4. Transport and replay

The standard outer Strassen product set is preserved exactly by both cyclic rotations of the three tensor modes (including correct coordinate labels), verified directly from `strassen_nested_seed49.F0`. Cyclic transport of every allowed inner layout is another of the 36 exact optimum schemes from F74. Thus one oriented calculation applies to all modes even with independently chosen leaves; independent replays of the other orientations are being retained separately. The above transport is of the entire finite family, not a claim that one particular choice of the seven gauges is symmetric.

Local sources: `strassen_nested_quota2_gauge_pair_union.cpp`, `strassen_nested_quota2_gauge_line_join.cpp`; `.in` files contain seven native outer `(A,B)` factor masks, the 36 × 7 inner native pair matrices, then six pairs of four-column maps for the common GL₂³ action. Replay in `class-seeds/arbitrary-single`:

```sh
python3 -B strassen_rank7_full_fano.py
python3 -B strassen_nested_rank2_outer.py
clang++ -O3 -std=c++20 strassen_nested_quota2_gauge_pair_union.cpp -o strassen_nested_quota2_gauge_pair_union.run
clang++ -O3 -std=c++20 strassen_nested_quota2_gauge_line_join.cpp -o strassen_nested_quota2_gauge_line_join.run
m=0
./strassen_nested_quota2_gauge_pair_union.run <strassen_nested_quota2_gauge_line_join_m$m.in \
  >strassen_nested_quota2_gauge_pair_union_m$m.txt 2>strassen_nested_quota2_gauge_pair_union_m$m.log
./strassen_nested_quota2_gauge_line_join.run strassen_nested_quota2_gauge_pair_union_m$m.txt \
  <strassen_nested_quota2_gauge_line_join_m$m.in \
  >strassen_nested_quota2_gauge_line_join_m$m.txt 2>strassen_nested_quota2_gauge_line_join_m$m.log
./strassen_nested_quota2_gauge_line_join.run strassen_nested_quota2_gauge_pair_union_m$m.txt zero \
  <strassen_nested_quota2_gauge_line_join_m$m.in \
  >strassen_nested_quota2_gauge_join_zero_m$m.txt 2>strassen_nested_quota2_gauge_join_zero_m$m.log
```

All relevant case transcripts and certificates are stored on the Mac; no publishing or sharing outside the project.

**Final replay:** all three independent oriented runs have now completed and agree on every count above, including both row histograms; the consolidated machine verification is `strassen_nested_quota2_gauge_full_summary.json`. No asymmetric or uncertain mode is used.
