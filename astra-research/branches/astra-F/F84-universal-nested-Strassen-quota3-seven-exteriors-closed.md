# F84 — the minimal quotient-three footprint is impossible for all nested binary gauges

**Theorem.** In any pair mode of any independently gauged nested Strassen-squared 49-term layout, a binary decomposition of the 4×4 matrix product with at most 48 products and quotient dimension exactly three must have **at least eight exterior pair dyads**. Combining F82 excludes q=0,1,2 altogether; q=3 with eight or more exterior points, larger q, and integral rank48 remain open.

## 1. Why seven points give an affine-hyperplane test

F71 excludes fewer than seven exterior points, and F83 excludes any repeated true quotient class at seven. Hence the exterior quotient classes are exactly the seven nonzero directions of F₂³. The formal relation kernel K is four-dimensional. Its seven Fano lines are seven distinct vectors of weight three in K; the eighth odd vector is the all-one vector (the sum of the seven quotient directions vanishes). Via the isomorphism of F83 to the dual of the 4-dimensional output span H, these seven line vectors become seven points in an affine hyperplane defined by a nonzero binary functional, with precisely one point removed. Every one of these seven vectors must be realized as the incidence covector of a corrective matrix of rank exactly three: it is the sum of three exterior dyads, and ranks zero, one and two would give the impossible rectangle incidences already excluded in F83.

The common output span H is 2×2, with a specific pair of bases from the outer collinear line and the inner plane. A nonzero covector on H is accordingly a 2×2 matrix of rank one or two. At least one of the seven affine points has covector rank two: the nine rank-one covectors are three 3-point lines indexed by the nonzero outer first factor, and an affine hyperplane contains at most two points of each line. Thus at most six rank-one covectors can be in the set. This rank is distinct from the **matrix rank three** of the 16×16 corrective matrix.

## 2. Exhaustive low-rank contraction profile atlas

Write a matrix of rank three as three dyads with independent left and right factors. Treat both factors as maps from the four-dimensional inner dual to the four-dimensional outer space. The left combined image L and the right combined image J are subspaces of the 12-dimensional space of 4×3 binary matrices, each of dimension at most four. The outer relaxed membership condition is exactly

`U V^T in W0 for every U in L and every V in J`,

by testing all individual left/right inner-coordinate contractions. Since the three-factor matrix rank is three, neither L nor J can have a nonzero common kernel in F₂³. This is a safe propagation/prune even if the currently allowed right space is larger than J.

For every possible maximum individual rank r=1,2,3 in L, choose an element of that rank and normalize it by an invertible change of the three rank-one summand coordinates, applying the inverse transpose on the right. Its columns can then be taken as the unique binary RREF basis of its prescribed outer image followed by zero columns. This yields exactly 15, 35, 15 normal roots respectively. For each root extend by row-echelon representatives in its pivot quotient, dimensions through four. For every extension enumerate the entire allowed right space Z by exact intersection over all left basis elements; the actual J is a subspace of Z. For r=1,2 discard extensions that would raise the chosen maximum rank, checking all new combinations. This covers all L, with harmless duplicates from different roots or nonreduced representatives. We explicitly check both possible common-kernel obstructions. Each profile is stored as seven bilinear forms on L×Z, in the independent outer native coordinate basis.

With three outer collinear rectangle leaves, a rank-two incidence covector evaluates nontrivially in all three leaves. It must hit **two** native coordinates in each of the two fully retained rows of the eight-slot rectangle and at least one in the hole leaf. By the rank-one native-locus theorem, the ranks of the three inner correction blocks must therefore dominate a permutation of (1,2,2). Maximizing over the allowed Z before choosing J is safe. The contraction census leaves **42** profiles, all with dim Z=3 and with dim L=2 or 3. For each, expand all onto four-coordinate contractions on the left and all four-coordinate contractions on the right, with gauge membership in every leaf. This checks 263,208,960 profile/map choices, 1,392,660 admissible by membership, with 209,197 distinct arrays of seven blocks. As in F83, exact 2-bit inner incidence and shared outer relation (c=a+b) test each of the possible 486 rectangles and 174,960 three-gauge profiles. Requiring a,b nonzero and distinct (rank-two covector) leaves exactly **3,888** profiles permitting a rank-two covector. It is not safe to discard all rank-three corrections: some survive this test. The complete common inner GL₂³ action on all 36 gauges and on output points reduces these 3,888 profiles to **24 exact orbits** (twelve of size 108 and twelve of size 216).

## 3. Kill all Fano configurations, even with relaxed outside leaves

At each of those 24 representative three-gauge profiles, bound **all** individual incidence covectors, both ranks one and two. Every nonzero covector gives nonzero incidence in at least two of the three outer leaves, including a full rectangle leaf; the corresponding inner block ranks necessarily dominate a permutation of (0,1,2). The same outer-profile atlas with this weaker threshold gives **2,283** distinct archived profiles. For each profile and every binary subspace J of its allowed Z, restrict the three rectangle blocks to L×J. This time ignore the four other leaves entirely; doing so only enlarges the permitted set. After simultaneous left/right equivalence the projected triple atlas contains precisely **149** classes per outer line.

To compare a projected triple with three actual inner-gauge blocks, compress the common left and right marginal ranks by independent row/column selection. Use the smaller side for full GL enumeration; for each transformation, the right action is removed via the reduced row-echelon basis of the span of the concatenated columns. A key retains both marginal dimensions and whether the two sides were interchanged, so it tests precisely simultaneous left and right equivalence on each ordered triple. If both marginal ranks exceed three, that target cannot occur in this projected atlas. Each target rectangle/gauge fixes precisely 2 or 3 output slots in each leaf; enumerate its blocks exactly from the 128 members per gauge and match their simultaneous-equivalence key. This determines an upper bound on the permitted covectors for that profile, even without any coherence among different corrections or outside leaves.

The 24 orbit representatives yield only three possible permitted-covector masks. In every case the largest intersection with any of the fifteen nonzero affine hyperplanes is **at most six**. No affine hyperplane with one point removed can fit. The 3,888 possible profiles are all covered, so the seven-singleton case is impossible. The result translates to the other two pair modes by the exact cyclic transport of F82 (both the outer F0 and the allowed inner-gauge family are transported).

## Replay

From `class-seeds/arbitrary-single`, after F83:
```sh
clang++ -O3 -std=c++20 strassen_nested_quota3_rank3_outer_profile.cpp -o strassen_nested_quota3_rank3_outer_profile.run
clang++ -O3 -std=c++20 strassen_nested_quota3_rank3_outer_profile_wide.cpp -o strassen_nested_quota3_rank3_outer_profile_wide.run
clang++ -O3 -std=c++20 strassen_nested_quota3_rank3_rectangle_rank2.cpp -o strassen_nested_quota3_rank3_rectangle_rank2.run
clang++ -O3 -std=c++20 strassen_nested_quota3_rank3_projected_triplets.cpp -o strassen_nested_quota3_rank3_projected_triplets.run
for r in 1 2 3; do
  for s in '' '_wide'; do
    ./strassen_nested_quota3_rank3_outer_profile${s}.run "$r" \
      <strassen_nested_quota3_minimal_rank2_rectangle_m0.in \
      >strassen_nested_quota3_rank3_outer_profile${s}_r$r.txt || exit
  done
done
./strassen_nested_quota3_rank3_rectangle_rank2.run strassen_nested_quota3_rank3_outer_profile_r3.txt \
  strassen_nested_quota3_rank3_rectangle_rank2_m0.matches \
  <strassen_nested_quota3_minimal_rank2_rectangle_m0.in >strassen_nested_quota3_rank3_rectangle_rank2.txt
python3 -B strassen_nested_quota3_rectangle_orbits.py 0
./strassen_nested_quota3_rank3_projected_triplets.run \
  strassen_nested_quota3_rank3_outer_profile_wide_r1.txt \
  strassen_nested_quota3_rank3_outer_profile_wide_r2.txt \
  strassen_nested_quota3_rank3_outer_profile_wide_r3.txt \
  strassen_nested_quota3_rectangle_orbits_m0.in \
  <strassen_nested_quota3_minimal_rank2_rectangle_m0.in \
  >strassen_nested_quota3_rank3_projected_triplets_m0.txt
```
The orbit script emits the exact JSON; the helper will also regenerate the projected checker input. Primary summary: `strassen_nested_quota3_minimal_complete_summary.json`, with every orbit, predicate mask and affine-hyperplane maximum.
