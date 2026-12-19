# Adaptive inner shapes for exact unequal-block matrix multiplication

**Scope and attribution:** independent literature check by branch D found that Lacelle, [arXiv:2606.13408v3](https://arxiv.org/html/2606.13408v3), §§4.3–4.4 already describes per-term unequal allocation using support extrema, and §4.6 explicitly describes the input/output-side support-peeling minima. The contribution reported here is the newly verified concrete compositions using Astra leaves and the matched-palette measurements, not invention or priority of the general composition principle. The Ferrers and gauge extensions are evaluated separately.


Let a rational exact outer scheme have r terms A_t⊗B_t⊗C_t for the trace of outer block multiplication. Partition each actual axis into blocks of widths m_i, n_j, p_k (not necessarily equal), and embed each input block into a common top-left zero-padded coordinate rectangle. For each outer term form padded sums of local blocks using its coefficient matrices.

For axis a, let a_left be the largest m_i among output rows supported by A_t, and let a_right be the largest m_i among output columns supported by C_t. The partial trace term involving outer t is zero on any inner a-coordinate beyond min(a_left,a_right). The same holds on the other two axes for the adjacent B/A and C/B factors. Thus that single term can use an independent inner recipe of format
    (min(a_left,a_right),min(b_left,b_right),min(c_left,c_right)).
There is no heuristic assumption concerning cancellations or commutativity: before this simplification the sum of all outer terms is the ordinary exact outer formal identity evaluated on padded blocks; deleting positions at which an adjacent block sum is identically zero preserves each trace term. Scalars are rational/central, and the multiplication order of matrix factors is unchanged. The global rank is bounded by the sum of the inner ranks, not necessarily r times one padded inner rank.

For nearly equal widths, all block widths of an axis are q or q+1, so a seven-term example is evaluated by three small-term bit masks and 8 inner leaf sizes. The scout verifies the outer schemes by exact coefficients before transcribing their support masks. E45_adaptive_outer.cpp and E45_adaptive_outer_scan.py contain the reproducible scan and normal propagation. E45_adaptive_outer_materialize.py composes actual exact sparse leaf files, with no numerical approximation. The historical project already had one/two-tail special cases of rank48 outer slicing; the comparison here is only against named closure rules, not an assertion of external priority.

## Uniform example

Using the exact rank7 variant from the locally mirrored MatMulCatalog record 2x2x2-r7-derived-e90d233, for partitions (2d+1,2d)/(2d,2d+1)/(2d+1,2d) the term shapes by axis permutation are three (2d,2d,2d+1), three (2d,2d+1,2d+1), and one (2d+1)^3. E35 thus yields
    R_Q(M_(4d+1)) ≤ 7 R_odd(2d+1) − 18d² −48d −9, d≥4.
This is a valid uniform family; other algorithms sometimes remain better.

- d16: 65^3/106,188, SHA 4408d1d797724d807f736e44e578a17a59d919a988250b8d38e72d87a850a1e3. In the complete verifier all 75,418,890,625 Brent coefficients plus 3 block trials were exact and zero violations.
- d23: 93^3/287,236, SHA 7070c5837fd7c05019ca84cc21e95c1f14880c134475d8c1d4b319f4c3d94424. All seven leaves directly materialized (three rank 40,205, three 41,356, one 42,553) and checked; the full witness passed all 646,990,183,449 Brent coefficient checks and 3 exact block trials, zero violations.

## Fair comparison

At cap96 compare strict Q/Z catalogued project inputs via exactly the same 23 verified outer schemes, 102 oriented support patterns, and the same ordinary leaf closure. In the expanded Astra universe the first adaptive pass improves 51,163 direct points and yields 69,072 improvements after ordinary propagation relative to that universe's nonadaptive closure. This is mostly a composition effect, not the creditable count of new base algorithms.
With identical adaptive technique the prior project + full odd LITA control yields 93^3/290,239, prior project without speculative guard relaxation 294,232, public only 294,736; the expanded palette gives 287,236. Thus compared with the strong control, 3,003 products here are due to the newer leaves/combinational seeds. For 65^3 the strong control is 106,627, expanded 106,188.
Both the strong conservative and expanded palettes were taken to the same fixed point through repeated adaptive and ordinary closure stages; the examples above were unchanged and the expanded palette beats the same-technique strong control on 24,433 formats. No best scoped cyclic tensor-power exponent change (the old 32^3/14,180 seed remains best). Files E45-fair-adaptive-outer-cap96.json and E45-adaptive-outer-fixedpoint-compared-cap96.json. Further exact butt-cut and support-shape refinements are separate branches.
