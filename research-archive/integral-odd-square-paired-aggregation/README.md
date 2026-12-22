# Exact integer constructions for odd square products

All four bounds below are for separately left-linear and right-linear forms, integer coefficients, and **ordered** products. They therefore apply over any associative ring (with no use of commutativity between the two input entries). The control is the strongest physically verified construction in the finite matched comparison described below, not an unrestricted optimum.

| Size | Construction | Matched integral control | Fewer products | Add/sub in construction | Add/sub in control |
|---:|---:|---:|---:|---:|---:|
| 19 | 4,033 | 4,045 | 12 | 21,506 | 21,932 |
| 21 | 5,312 | 5,376 | 64 | 27,445 | 36,360 |
| 23 | 6,801 | 6,840 | 39 | 38,392 | 45,627 |
| 25 | 8,605 | 8,649 | 44 | 45,631 | 50,430 |

## Identity and explicit family

Here a juxtaposition with an output factor denotes an ordered bilinear product placed in the output with that factor. Use the integral paired-product identity in the [Pan trilinear aggregation paper](https://arxiv.org/abs/1412.1145) and this [literal implementation of the Pan pair](https://github.com/solven-eu/matmulcatalog/blob/653761667cd7ff33c6e525b500c00ef89f4f2e1a/src/main/java/eu/solven/matmul/papers/pan1978/PanPairProduct.java). The pointwise identity is
```
(A+U)(B+V)(C+W) − (A+U)VC − UB(C+W) − A(B+V)W = ABC + UVW.
```
Use A=A(i,j), B=B(j,k), C=C(i,k), U=U(j,k), V=V(k,i), W=W(j,i). The three subtractions sum a linear factor over j, i, and k, respectively. Inject each of the two rectangular index sets into the three common virtual axes (cyclically reindexing the second set without moving its left/right roles); extend with zeros. If their cyclically aligned widths are x,y and their overlaps o, a surviving aggregate needs at least one A-side slot, B-side slot, and output slot. The three correction families use at most o_I o_K + o_J o_K + o_I o_J products. Those nominal aggregate/correction counts are multiaffine in the three overlap cardinalities: partition each axis into first-only, second-only, overlap, and sum products of their sizes over the admitted triples. For fixed dimensions their minimum is attained with each overlap zero or maximal. Because cancellations from the specific outer coefficients can improve the nominal count, physical construction removes actual zero terms and also tries exact two-factor merges. This is a restriction/application of known aggregation, not a claim to have originated paired products or irregular blocking.

Let R_Z(q) denote the ordered integer bilinear complexity of a q-square product. For every integer q≥1 one obtains
```
R_Z(2q+1) <= R_Z(q) + 3q^3 + 15q^2 + 16q + 1.
```
For a certificate, take the integral Strassen file `derived/section2/2x2x2-r7-derived-e90d233.json` in the checked catalogue snapshot (file SHA in the archives), use widths (q,q+1) on every outer axis, and pair the zero-based slots (0,4), (3,1), and (2,6); slot 5 is q-square. The aligned local canvases have respectively dimensions (q+1,q,q), (q,q+1,q+1), (q+1,q+1,q+1). The costs before using outer coefficients are q³+4q²+2q, q³+5q²+5q+1, q³+6q²+9q+4. For the last pair, swap labels 0,q for i on the second summand only. In ordered-output orientation the outer slot-2 A,B factors are the offdiagonal 2×2 matrix with both offdiagonal entries +1, and its C factor is I₂. Slot 6 has A=[[0,1],[0,−1]], B=[[0,0],[1,1]], C=[[0,0],[0,−1]]. For aggregate indices (0,0,q),(q,q,0), the low-low contribution of slot 2 is absent and the two high-high output coefficients cancel. Also the correction with fixed (j,k)=(q,q) vanishes since B(q,q)=0, and the correction with fixed (i,j)=(q,q) vanishes since A(q,q)=0. These are four omissions, uniform even at q=1. The q=9/10/12 examples use q-square leaves at 486/651/1,068. The tighter 23-square witness instead keeps two pairs, using a distinct rectangular-leaf assignment given in its archive.

## Controls, scope and reproduction

* The ordinary controls start with a pinned integral catalogue and the known local integral leaves (including D1047/D1069 and signed Pan). Close under oriented padding/restriction, axis sums, and uniform Kronecker composition (cap 36 with a cap-48 integral extension), and include known uniform Pan doubling. Run the same integral leaf prices on 28 independently coefficient-checked outer schemes: all positive ordered widths for outer sides ≤3, and all positive one-/two-level widths if a side is 4. In all, 154,183,520 outer/width profiles were priced. For the three integral Strassen variants checked, complete paired support profiles for unimodular 2×2 gauges were also priced across all widths, with no better unpaired formula. Literal one-coordinate-per-axis crops of nearby even Pan tapes and finite post-merge replays did not beat the controls. The 19-square best nominal control of 4,047 drops to 4,045 when expanded. No exhaustive search over arbitrary higher-dimensional gauges, all recursive pipelines, or every possible integer formula.
* Arithmetic is separate: an identical, fixed finite addition/subtraction compiler runs for each candidate and its corresponding control. The output stages and signs are accounted for. The reported counts refer to the displayed schedules, not minimal additive complexity, complexity of other decompositions, floating-point error, or measured runtime. `arithmetic-*.json` records exact symbolic reconstruction of every factor up to matched sign redistribution and three supplemental ordered matrix-ring fixtures per schedule.
* Author Khoruzhii has smaller rational tapes (3,633/4,723/6,009/7,507 at the four sizes). Their pinned individual products include 1,422/1,659/2,044/2,325 nonintegral rank-one tensors, respectively; rescaling within each product cannot make them integral. The exact coefficient test and primary file links are in `rational-primary-next.json`. This is not a barrier to recombining those tapes or to smaller integer formulas. No priority/record claim.
## Standalone verification

Compile the included checker and replay both coefficient tapes and addition circuits:

```sh
c++ -O3 -std=c++17 check.cpp -o check.run
python3 replay_archives.py
python3 replay_schedules.py
```

All eight ordered identities and every coefficient are checked exactly with a guarded
integer accumulator. The arithmetic replay reconstructs the eight displayed circuits'
factors symbolically and accounts for all sign gates in the reported totals.
The two exact replay receipts pin the materialized files. The attached portable verifier
does not rerun the benchmark catalogue sweep or require that catalogue. The optional
earlier even-square constructions are not part of this archive.
