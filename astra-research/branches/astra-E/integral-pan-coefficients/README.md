# Selective unaggregation in an integral ragged Pan chart

**Scope.** This is a uniform improvement of the previous fixed paired Strassen–Pan construction, not a record for square matrix multiplication. Independent strong catalogue controls already beat the parent and child constructions on the headline whole-square fixtures. For example, the already checked integral 22-square control has 5,954 products, and the 24-square signed-Pan control has 7,033. The comparison here holds the outer tape, widths, core, tail permutation, and exact ordered coefficient target fixed. Whole-equation replays and separately compiled arithmetic controls are recorded below.

## 1. One correction bank for a punctured aggregate

In a virtual triple of indices (i,j,k), use A(i,j), B(j,k), C(i,k) for the first product and U(j,k), V(k,i), W(j,i) for the second. The notation places each ordered scalar product in its output covector. Pan's pointwise identity is
```
(A+U)(B+V)(C+W) − (A+U)VC − UB(C+W) − A(B+V)W = ABC + UVW.
```
Choose any set S of virtual cells. Use the aggregate only over S. In correction 1 sum over j for a fixed (i,k), in correction 2 over i for fixed (j,k), and in correction 3 over k for fixed (i,j), in each case summing only cells in S. Since the other two factors of each correction do not move on that fiber, each family still has at most one product per corresponding pair of indices. Evaluate the original terms ABC+UVW directly on the complement. Disjoint boxes in that complement can be computed by arbitrary exact rectangular algorithms; no new correction families are required. This is a coefficientwise restriction of the classical identity and does not by itself assert novelty.

## 2. A two-tail construction for all even q,g with q>=max(4,g), g>=2

In the pinned public Strassen outer tape used in the previous E dossier, use widths q,h on all three outer axes, where h=q+g. Pair zero-based slots (0,4),(3,1),(2,6), and keep slot 5 by the same q-square integral algorithm as the control. Only the high pair (2,6) changes. Write L=[0,q) and H=[q,h). Zero-based outer A/B/C matrices in (ordinary output) orientation are
```
slot 2: [[0,1],[1,0]], [[0,1],[1,0]], [[1,0],[0,1]];
slot 6: [[0,1],[0,-1]], [[0,0],[1,1]], [[0,0],[0,-1]].
```
In the second member the physical i- and j-coordinates are permuted separately. For i use the g transpositions of H against P=[0,g). Then an aggregate cell vanishes precisely when the high-high output coefficient from slot 2 is cancelled by slot 6, without a low-low coefficient. If the second j permutation is J and the i permutation is I, those cells satisfy J(j)=i, k=I(i), and either i or k in H. There are exactly 2g such cells: i runs through H union P. Neither aggregate input can vanish, since its slot-6 high-high entries cannot cancel against the slot-2 inputs.

Replace the union of two disjoint boxes
```
D = (H × H × [0,h)) ⊔ (L × H × H)
```
in order (i,j,k). In the first box A=0; in the second B=0. Thus ABC=0 throughout D. In the native slot-6 order (j,k,i), compute one (g,h,g) and one (g,g,q) product instead of the aggregates. For the j permutation, swap the first min(g,q−g) labels of H with the same number of low labels outside P. This packs as many as possible of the exactly 2g cancelling cells into j in L. Precisely z=max(0,2g−q) cancelling cells remain in D. No j permutation can remove more under this fixed i-permutation because there are only q labels in L.

The control has M=g²(h+q)−z active aggregates in these boxes. The two rectangular products have 7g²(h+q)/8 products using 2×2×2 Winograd, so the improvement is
```
delta_products = g²(h+q)/8 − max(0,2g−q).
```
The number of *actual live corrections* stays 3h²−2g² in both cases. The unsupported B2 and A2 entries remove g² each. The free factor of correction 1 has a high-high A6 term for every retained j, and that of correction 3 has a high-high B6 term for every retained k; these cannot cancel. For correction 2, if k is low, a retained low i contributes a low-low entry not present in W. Otherwise all i are retained whenever B2 is live, and the C2 column and W6 row differ off their intersection. The odd-q supplement with even g uses one singleton strip per box, giving delta=(g²/4)(q+g/2−1)−z; its measured arithmetic is reported but the uniform gate statement below is for even q,g.

At g=q this removes 3q³/8−q products from the **same chart**. Other parts fixed, the rank of the full construction is low-core rank plus
```
h q²+2hq+q² + q h²+h²+2qh + h³+3h²−2g²−2g − delta_products .
```
This is not a new exponent or a claim that the fixed chart beats public closures.

## 3. Uniform addition reduction in a matched structured schedule

Precompute the same raw left/right arrays on both sides. Use two virtual output banks (one each for C and W), with the same fixed final physical scatter. Compute the aggregate cells outside D first. In the control, each surviving cell in D whose i or k, but not both, is low uses one input sum; with both high it uses none. The input cost is 2g²q−z. It updates two output bank entries. Every such C bank entry and every W bank entry with i low is already occupied by the outside aggregates: for C there are q possible j in L and at most one can cancel; for W with j high and i low there are q possible low k and none can cancel. Thus at most g² W slots can get a free first assignment. The control cost charged to D is at least
```
(2g²q−z) + 2(g²(h+q)−z) − g².
```
The tiled version takes (15g²(h+q)/8) gates within the Winograd cubes. Combining their outputs and updating the W bank costs at most g²(h+q)/2 more: each 2×2×2 tile has four outputs, so charge one update per tile output. There is no C contribution from these boxes in the direct version. Therefore the structured win is at least
```
delta_add_sub >= g²((10q−3g)/8−1) − 3 max(0,2g−q).
```
This is positive on the stated even domain. No correction stage grows: on the first and third families, the prescribed fiber masks are either the full axis or its low prefix (or empty when the relevant correction was already zero). Both raw prefix sums are intermediate values of the same incremental row/column sum, and a final combine uses at most the same one gate. Coordinatewise prefixes have no coincidences of opposite signs within a raw row/column. For the second family use the adjoint view: sum correction products into C(i,k) over allowed j and into W(j,i) over allowed k. Each is a subset of its original summation; the banks are already initialized where needed. First/third corrections still route singly with a negative sign into their respective banks. Finite compiled counts below also include all unaffected linears and actual sign gates. This ledger compares explicit schedules, not minimal additive complexity.

## 4. Prior, controls and reproducibility

* Main source: [Pan's original aggregation](https://research.ibm.com/publications/strassens-algorithm-not-optimal-trilinear-technique-of-aggregating-uniting-and-canceling-for-constructing-fast-algorithms-for-matrix-operations), used in its signed pair-product form. [Solomonik–Bläser, Eq. 1–3](https://arxiv.org/html/2610.26563v1) gives a modern statement of this identity, and its own distinct multiple independent contractions via centering. The 15-addition block is the usual Winograd evaluation, not new. The scoped contribution is the explicit tail support/route and matched uniform arithmetic/rank difference, not inversion of Pan in general.
* `hybrid.py` builds whole exact square tapes using pinned prior E source data. `rerouted-q*-replay.json` records full ordered Brent checks using the separately implemented C++ checker (n⁶ coefficients and integer no-wrap budgets). Trial controls use the same q-square leaf, including a classical leaf where the cheap one was not loaded. `hybrid_arithmetic.py` invokes exactly the same addition compiler on each version, validates every term up to identical redistributed signs, and runs supplemental noncommutative fixtures. `pair_rank_mod.py` is a negative control: the unaltered packet has full pair spans over F65521 (and therefore Q) on eight tested small charts, so a single fixed-leg linear dependence does not explain the saving.

| q,g | n | Integral products (same Pan chart → new) | Compiled add/sub (same Pan chart → new) |
|---|---:|---:|---:|
| 4,2 | 10 | 764 → 759 | 3,534 → 3,419 |
| 4,4 | 12 | 1,320 → 1,300 | 5,603 → 5,230 |
| 5,2 | 12 | 1,237 → 1,232 | 5,768 → 5,621 |
| 8,8 | 24 | 9,136 → 8,952 | 36,949 → 34,029 |
| 9,2 | 20 | 4,746 → 4,737 | 24,430 → 24,146 |
| 10,2 | 22 | 6,163 → 6,152 | 30,816 → 30,490 |
| 10,4 | 24 | 8,159 → 8,111 | 38,689 → 37,721 |
| 12,2 | 26 | 9,768 → 9,755 | 50,390 → 49,999 |

For independent replay, run `c++ -O3 -std=c++17 check.cpp -o check.run`, `python3 replay_archives.py`, and `python3 replay_schedules.py`. The two Python replayers work on frozen data, needing no source catalogues or nonstandard libraries. The receipts are `exact-rerouted-archives-replay.json` and `exact-rerouted-schedules-replay.json`.

### Matched public-leaf control, beyond ordinary full aggregation

`masked_placement.py` prices the high pair separately using the pinned public square tape at h (651, 1,068, 1,725, or 2,401 products). In the masked member it tries all 6 axis orientations and every coordinate placement of the g tail labels separately on the three axes. For a fixed middle-axis placement, the dead first- and second-leg term masks depend independently on the two external placements; maximize the cardinality of their union, pruning only by inclusion and the sum of cardinalities. The other member is unmasked. The same lower pair packets and low core are used on both sides. Expand and apply exact two-factor merges to the selected independent control before checking the whole square tensor. This is a fixed-leaf arbitrary coordinate-placement control (not arbitrary GL(h), all alternate leaves, or all schedules).

| q,g | n | Public-leaf control → selective | Compiled add/sub on those same tapes |
|---|---:|---:|---:|
| 8,2 | 18 | 3,717 → 3,715 | 17,204 → 16,585 |
| 10,4 | 24 | 8,189 → 8,111 | 43,158 → 37,721 |
| 12,2 | 26 | 9,871 → 9,755 | 53,577 → 49,999 |

The stronger placement control wins at (q,g)=(10,2),(8,4),(12,4), which limits the claim. See `masked-placement.json` for all six outcomes and `exact-matched-placement-replay.json` for the six strict-fixture tapes; `python3 replay_placement.py` replays the latter and their executable addition schedules. The all-64 Winograd coefficient checker is `structural_ledger.py` (it also enumerates the independent gate ledger on finite even q,g checks). The full-size independent integer controls still dominate these compositions.

### Rectangular leaf generalization

If b divides both q and g, use any b-cube integral leaf of r_b ordered products and a_b add/sub gates in the two direct boxes. There are L_b=g²(h+q)/b³ such leaves. The same single-bank argument gives product saving g²(h+q)−z−L_b r_b and add/sub saving at least 2g²q+2g²(h+q)−g²−3z−L_b(a_b+b²). This specializes to the proven b=2 formulas. For b=4, recursive Winograd r_b=49 and a_b=165 gives a different trade-off; e.g., q=16,g=4 saves 135 products and at least 19 addition/subtraction gates relative to the same chart. This instance follows by the uniform composition argument; the physical replays above use b=2.
