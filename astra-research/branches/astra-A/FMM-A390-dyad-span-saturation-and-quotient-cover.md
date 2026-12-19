# A390: full-span, not just finite seed-pool, barrier

For each choice of freely variable mode, let S be the F2 column span of the rank-one dyads pooled from A255 and the 957 listed seed occurrences in A384. We exhaust *all* rank-one matrices in S, including matrices absent from every seed, then prove no 312 of these matrices cover the target slice space. This gives minimum exactly 313 in every S, with arbitrary coefficient vectors in the remaining mode. No global rank bound is claimed.

| Restricted dyad span | dim S | All rank-one lines in S | Short-cover quotient bases tested |
|---|---:|---:|---:|
| U⊗V | 389 | 914 | 38,290 |
| V⊗W | 331 | 541 | 5,899 |
| W⊗U | 320 | 428 | 1,264 |

**Completeness of rank-one saturation.** A386 first exhausts rank-one dyads from one or two original matroid components using raw matrix rows; independently transposing and reversing enumeration gives identical pools. In A388, every remaining candidate is a pair of nonzero binary factors a,b. Gaussian elimination expresses every nonpivot monomial a_i b_j in terms of pivot monomials. CNF gates enforce the products and XOR gates enforce exact membership. In each orientation every model was blocked, and the final formula was UNSAT. A390 repeats the entire remaining model census in transposed coordinates, reverses column insertion, and reproduces all 11, 1, 5 residual models, respectively. These models are checked back in S by ambient elimination.

**Exact quotient cover.** For a component let T0 be the target slice span, r=dim T0 and t the original slot count. The case r=t is immediate. Otherwise suppose a cover of at most t−1 exists. Its span in S/T0 has dimension ≤q=t−1−r. Extend it to dimension q using occupied quotient labels (there are enough because the t original chosen columns are independent). Enumerate these q-dimensional flats via all bases of occupied projected dyads. The lift of such a flat contains T0 iff all dyads with labels in the flat span r+q: their projection already spans q, so kernel dimension r is necessary and sufficient. If the criterion passes, choose a rank r+q subcollection and recover every slice; otherwise no cover. A389's rows `complete` exhaust all such bases in every nontrivial component; no witness or timeout. This quotient enumeration also resolves the four A387 SAT timeouts, though A387 used the slightly smaller A386 set only.

Files `FMM-A386-dyad-two-component-closure-*`, `FMM-A388-dyad-full-span-*`, `FMM-A389-dyad-full-span-cover-*`, `FMM-A390-dyad-full-span-transposed-*`. Independently A384 brute-forces the entire original dictionary. As a result any putative 312 bilinear algorithm over F2 must use a dyad outside the corresponding measured span in each of the three orientations. Next experiment: nonzero new cosets, where all new output words must sum to zero and one common reference dyad turns their differences into selected rank-at-most-two matrices in S; try a quotient-aware augmentation rather than more seeds inside S.
