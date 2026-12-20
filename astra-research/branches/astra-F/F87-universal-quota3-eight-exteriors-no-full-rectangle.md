# F87 — full rectangle closed at q=3,k=8

**Theorem.** In any pair mode of any independently gauged binary nested Strassen-squared 49-term layout, a binary rank≤48 candidate at (q,k)=(3,8) must have omitted native output factors spanning dimension **five**. It cannot have the complete 3×3 Segre rectangle as all nine omitted outputs (span four). This does not yet exclude the eight dimension-five geometries and is not an integral or global rank48 result.

Nine omitted outputs must span at least four and at most five. In the dimension-four case the geometry is the full rectangle by F71/F85. If the exterior coefficient rank is five, F85 excludes it. If the coefficient rank is four, its image U in the five-dimensional formal relation kernel K is the extended Hamming [8,4,4] code by F86. The four true quotient classes are all double classes and are the four distinct elements in an affine plane of the three-dimensional true quotient, so their representatives have zero quotient sum.

## An affine-incidence bound for the four within-class differences

Let D_j be the corrective ranks of the four disjoint within-class weight-two words, and write r_j for the corresponding raw binary nine-slot incidence vectors (not necessarily valid output-evaluation vectors individually). Their matrix ranks are two: a rank-one difference is a native dyad and gives a replacement with fewer exterior points (or a shorter expression), contradicted by F82/F84. The four within-class words are not in U, so their three independent differences lie in U. The map from U to the four-dimensional rectangle evaluation code is an isomorphism: the corrective incidence on the selected slots is exactly evaluation on their native output directions. Consequently the four r_j must be distinct, affinely independent, and lie in a **common coset** of the rectangle evaluation code in F₂⁹.

The complete F77 rank-two atlas has 701,487 endpoint pairs and **233,829** correction matrices after deduplication. Use the complete rectangle geometry + selected gauge orbits from F86 (**11,664** compatible profiles, **60** orbit representatives). Fix each of the three rectangle gauges and take exact raw incidence of every correction admitted by those gauge spaces. Partition the patterns by coset of the certified four-dimensional rectangle evaluation code. In 9,720 profiles every coset has affine rank at most two. The other 1,944 profiles lie in 12 orbits and have maximum affine rank three, each with a single coset permitting four affinely independent patterns.

## Exterior endpoint join

For each of those 12 hard orbits, enumerate every affinely independent unordered four-pattern choice in its hard coset. For each pattern, use **all** F77 pairs of rank-one endpoints with that exact difference incidence and fixed rectangle gauge membership. We allow relaxed-zero endpoints even if they are truly native and do not require common membership outside the three selected leaves: this only enlarges the candidate set. A representative from each class must have zero sum in the relaxed quotient, since their true classes form the four-element affine plane. The choice of representative within a pair does not affect its relaxed label. Test the exact packed quotient labels already certified from F77.

The result is **3,888** endpoint quadruples (**324 per orbit**), and **zero** with sum zero even in the outer relaxed quotient. This eliminates the rank-four coefficient case, and hence the whole dimension-four omission footprint.

## Replay

From class-seeds/arbitrary-single after F77/F86:
  - Compile strassen_nested_quota3_full_rectangle_rank2_affine.cpp.
  - Run with F77 pair atlas and strassen_nested_quota3_full_rectangle_orbits_m0.in as arguments, F83 mode-0 gauge input on stdin. The hard records include every affine-rank-three or more raw pattern coset, including the canonical chosen profiles and complete pattern lists.
  - Compile strassen_nested_quota3_full_rectangle_pair_complete.cpp. Run with the F77 pair atlas and the full affine program's stdout as arguments, F83 mode-0 gauge input on stdin. It verifies all four-pattern choices directly and emits the orbit ledger.
Mode 0 transports to modes 1 and 2 as in F82. All files are local.

Independent replay: the complete pair join also accepts a third filename to emit the selected exact endpoint ledger. Run strassen_nested_quota3_full_rectangle_verify.py on that ledger. Its final test recomputes all 3,888 sums as literal 16×16 dyads and all their 16 contracted outer matrices by a direct 128-element coefficient-space lookup, without using the packed relaxed quotient labels. All 3,888 are rejected again.
