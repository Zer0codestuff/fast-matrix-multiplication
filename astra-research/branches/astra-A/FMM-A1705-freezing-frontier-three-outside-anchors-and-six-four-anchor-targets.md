# A1705 — No shortening after freeing ≤3 additional outside anchors; six four-anchor targets

The stock is the exact six-square 153-product tape `FMM-A1457-full-r153-core-variant-0.json`. Let T be its sum of the final 21 entries, of exact ordinary characteristic-zero rank 21 by A1701. The other 132 entries, indexed zero-based by 0…131, are the outside anchors.

**Theorem.** For every subset I of at most three outside anchors, the subtotal consisting of T and those anchors has ordinary rank 21+|I|, already over C. For subsets of four the same is proved except the six listed below, for which the rank interval is **24–25**. Consequently, within this one frozen-family chart, any 152-product formula needs to free at least four additional anchors, and for exactly four it must try one of these six sets. This is not a rank lower bound for all six-square formulas.

## Clean-slice charge

At any stage let S_h be the 13-dimensional intrinsic marginal of T in mode h and K_h the subspace already quotiented in that mode, with K_h∩S_h=0. The remaining tensor is exactly the image of T plus the projected not-yet-charged anchors. If a surviving anchor i is a coloop among their factor columns modulo S_h+K_h (its factor is outside the span of all the others), a linear functional kills S_h+K_h and every other anchor in mode h, leaving a nonzero rank-one slice. Reserve that slice by the exact replacement identity of A1643. Independently choose another mode g where the factor of i is outside S_g+K_g and quotient there by the line of its factor. This removes the reserved term and all free-leg corrections, and preserves T injectively. It therefore supplies a one-rank lower-bound charge. The quotient acts on the entire tensor; it does not presume that the original or the hypothetical remaining factor columns stay unchanged. Iterate with the enlarged K_g. If all |I| charges are made, the residual rank 21 gives the lower bound. If a next factor vanishes, a branch is stopped; it is not counted as a charge.

In particular, when an anchor is a coloop in two modes, remove it by charging one and quotienting in the other. The remaining anchor matroids modulo S_h+K_h are identical to the matroids of the restricted original columns (quotienting a coloop from a span does not change any dependences among the other columns). Repeat until no two-mode coloop exists. Any nonempty terminal subset has every index belonging to a circuit in at least two of the three quotient matroids. Therefore a complete inventory of those terminal subsets up to four, plus explicit charge walks, proves the claimed coverage. For the six exceptions, three checked charges leave the exact original T plus one outside rank-one term; projection onto T's three marginals can kill that outside factor while preserving T, giving residual rank≥21 and hence total rank≥24.

## Two independent computations

A1702 reconstructs 93 projective lines per mode modulo S_h, and the complete lists of exact circuits of sizes 2,3,4 (per mode: 57/300/1127, 57/300/1132, 57/300/1138). Distinct rational projective lines stay distinct modulo 2 after primitive integral representatives here, checked exactly. A rational dependent collection necessarily has dependent reduction. For 3–4 distinct rays the binary dependency is detected by a triple XOR or a disjoint pair XOR collision. Include quadruples extending any binary-dependent triple even when that triple is rationally independent, to avoid a bad-prime assumption. Confirm each candidate by exact rank, and separately lift repeated rational rays to their physical distinct anchors. Sparse circuit joins cover all terminal candidates because such a subset contains a circuit from at least two modes. A1703 finds explicit charge paths for all 18 terminal triples and 114 of the 120 terminal quadruples, and leaves six.

A1704 independently computes all rational quotient vectors by exact nullspace matrices, then uses a mod-3 projective line construction (different from the XOR search) followed by rational rank confirmation. A distinct native combinadic pass checks every subset, not just sparse joins: 132 singles, 8,646 pairs, 374,660 triples, and 12,082,785 quadruples. It reproduces exactly 0,0,18,120 terminal cases, including all three bad-slot masks of each case. Independent rational rank readback verifies 132 successful paths, 510 charge steps, and the stated disjointness with T at each step. No positive modular result is used without confirmation.

The six genuinely unresolved four-anchor supports are
```
[42,54,92,130] [43,55,90,131] [44,56,91,129]
[45,57,95,127] [46,58,93,128] [47,59,94,126].
```

## Concrete constructive target, not a rank claim

For the first support, take the three valid charges (i,h,g)=(42,A,B),(130,A,B),(54,C,A). The last 92 becomes (a\otimes b\otimes c_{m out}), with a=−e6−e7, b=e0 in the physical coordinates and (c_{m out}) outside the C-mode marginal of T. In `FMM-A1538-inner-sequential-v2-3-r153.json` the width-21 formula for the same T has exactly the paired ray (a,b) in its last slot. Thus T plus the last projected product indeed has rank 21, by modifying this atom's third factor and projecting back for the lower bound. This is an exact contact in the projected tensor, not a lift to width 24 for the original 25-entry subtotal. In particular the pure clean-pin path cannot give a stronger lower bound on this branch by repeating the analysis of this exact projected tensor.

For clarity, write x=A42, p=A54, q=A130, y=B42, z=B130, c=C92, d=C130, l=L. The four physical extra terms, in the displayed original order, form
```
E = x y (c+l) + p (b−z) (c+l+d) + (a−p)(b−z−y)c + q z d .
```
This gives a small correction problem with full physical sharing. Merely shifting the third factor of one core atom with paired factors a,b cannot make E compress to three: after subtracting (a b u) for any u the four A-slices at (x,p,q,a) are independent. Compare the y rows: the first two slices must have weights 0 and −1 to match the a-row; then compare the z row, where the independent outside c coefficient is unmatched. Hence the projected contact alone cannot pay for the original lift. Next target: a simultaneous two-contact modification of T that cancels the y/z corrections, or a separately certified compact alternative cut. No result here uses prior unverified search logs.

Exact output hashes, respectively A1702/A1703/A1704: `1b17df9aa306d27f65afbc8dd1dd3edc21dde980c1f7bfe9e27738635552ed89`, `b876627aea2fc59370d3335c038c703ec2064b9b0ae97a45d29d6b110033c4f6`, `4ec442043eaa068d0197b1c0505b653a2b314cc0ce388bdebd06bc70f6148cdd`.
