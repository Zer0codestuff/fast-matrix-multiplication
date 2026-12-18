# Global principal atoms of D13: field-rank and geometric constraints

Status: verified result, no change to the overall 313-term algorithm. No claim of a record or impossibility of an integral 313-term scheme.

Input: `../astra-D/FMM-D13-313-35-dirty-Paradigma.json` (precise SHA-256 recorded inside the A75/A76 JSON). The principal mod-9 check A71 gives exactly three minimal integral sums of size 10, 11, and 14 among the 35 dirty products. In particular `{3,49,65,71,96,97,131,202,278,283}` sums to a Z tensor, written using 10 Q products. All index sets here are zero-based. The reduction of each integer tensor is made in its saturated integer factor-span coordinates, with integral left inverses from Smith factorization. Integral recomposition in the full ambient space would imply one of no greater length after applying these integer projections and reducing modulo 3.

## Rank-metric transport lemma

Let E be a matrix space over a field containing the contraction image C in some mode; let S be the span of pair-products from any proposed tensor decomposition. Write g = dim((S+E)/E). Then S ∩ E is contained in the span of matrices in E of rank at most g+1. To see it, project the rank-one generators of S into (S+E)/E. Linear relations among that list are spanned by fundamental circuits obtained using any maximal independent subset of the list. Each fundamental circuit uses at most g+1 generators; its lift is in E, with matrix rank at most g+1. The lifted relations generate S ∩ E. In particular C must fit in that rank-metric span while dim S ≥ dim C + g. If d = dim C modulo the span of rank-one points of E, at least d+g generators must lie outside E, since their combinations with zero projection have dimension at most (number outside − g).

For the 10-product atom, E is the mod-3 reduction of the saturated span of the old projected pair-products. Mode 0: dim C = 7; all 4,590 exact-rank-4 lines, together with all rank ≤3 lines (13/162/1,188), span a 9-space within E of dimension 10, missing one of C's dimensions. Thus g≥4 and tensor rank ≥11. Mode 2 independently: dim C=8; the 25/204/1,377 lines of ranks 1–3 span a 9-space missing C, giving g≥3 and rank ≥11. A76 uses batch elimination with Numpy; A78 agrees on the counts, using independent packed-trit row arithmetic and projective DFS in C++. Taking E=C alone (A80) also gives 11 in both modes. Consequently this integral global-tensor atom cannot be replaced in isolation by 10 integral products, even if all old factor and pair-product spaces are abandoned. In fact its rank over F3 is ≥11, while its exhibited rank over Q is ≤10.

For the 11-product atom, mode 0, E of dimension 11 has the same span of its rank ≤1 and rank ≤2 matrices (dimension 9). There is no one-line expansion repairing this (A75), and neither is any two-dimensional expansion (A77/A79). Each necessary generator outside the low-rank span in a two-dimensional quotient is necessarily a rank-3 matrix: its circuit is three rank-one terms and projects to rank exactly 2. A rank-3 matrix factors as P Q with both inner ranks 3. Every 3-term rank-one splitting of that matrix corresponds to an unordered projective basis of the inner 3-space (234 bases over F3). A77 tested all 3,651 rank-3 lines, only 64 outside the low-rank span. Across 6,732 quotient planes found, none carries two independent directions of E modulo its rank≤2 span. A79 independently counted splittings by hashing triples of rank-one matrices that sum to the 3×3 identity; identical counts. The contraction uses both missing directions. Therefore at least 3 quotient dimensions are necessary in mode 0. This does not imply the atom needs more than 11 integral products.

For the 14-product atom, the packed-trit census A78 and contraction-only A80 give mod-3 rank lower bound 13; no 15 bound. Koszul screens A81 did not improve the rank-metric bounds.

## Clean helper screen for the 10-product atom

Let its factor spaces after reduction be A0,B0,C0. If a nonzero helper lies outside the factor spaces in at least two modes, then its addition raises the rank over F3 by one: take a decomposition of the augmented tensor, choose an index with outside first-mode coordinate, project along that vector onto the old first-mode space (discarding one term), and project in a second mode along the helper factor (discarding the helper). The projections preserve the original atom. A82 checks all 278 original clean helpers: 273 lie outside in all three modes, one outside in two, no helper vanishes modulo 3, and only 9, 75, 207, 213 lie outside in exactly one mode. For the last four, A84 certifies helper 9 by a separate direct rank metric (mode 0: 8 contraction dimensions and one absent from the span of ranks ≤4). At the time of writing, further work on the other three uses all 3^7 exact projections along the singly-outside factor, independently controlling each projection rather than treating it as another fixed rank-one line.

## Reproduction on Mac

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
seed=../astra-D/FMM-D13-313-35-dirty-Paradigma.json
blocks=FMM-A71-D13-principal-blocks.json
c++ -O3 -std=c++17 fmm_a78_ternary_rank_audit.cpp -o tmp/a78_ternary
python3 -B fmm_a76_quotient_rank_metric.py "$seed" "$blocks" /PATH/new-a76.json --atom 10 --audit
python3 -B fmm_a78_independent_audit.py "$seed" "$blocks" /PATH/new-a78.json --atom 10 --mode-caps 0:4 1:3 2:3 --compare FMM-A76-D13-atom10-metric.json
python3 -B fmm_a77_rankthree_planes.py "$seed" "$blocks" /PATH/new-a77.json
python3 -B fmm_a79_rankthree_planes_audit.py "$seed" "$blocks" FMM-A77-D13-atom11-mode0-planes.json /PATH/new-a79.json
python3 -B fmm_a82_atom10_helpers.py "$seed" "$blocks" /PATH/new-a82.json
```

All proofs apply to the stated packets/certificates only. Altering other terms, using multiple helpers, or replacing the entire scheme across principal atoms is not ruled out.

### Completed one-helper theorem and two-helper frontier (A82–A92)

A85 applies the substitution lemma in the one outside axis for each of helpers 9, 75, 207, 213. If the augmented atom had rank at most 11, dropping one summand by projection would leave an at-most-10-term tensor. Images of the external helper factor under such projections range over exactly all 2,187 vectors of the old seven-dimensional factor space. The packed-trit rank metric rejected all except helper 75 at `0002000`. Independent vectorized rank-one-update census A89 agrees on the survivor and on every ordered per-mode rejection total.

For that last tensor, contract mode 2, obtaining an 8-space E. A length-10 decomposition would give quotient dimension g≤2. Over F3 the rank-one span of E has dimension 3; the rank≤2 span is only dimension 5, so a successful quotient plane would need rank-3 lifts. Enumerate all splits of exact rank-two (42 lines) and rank-three (148 lines) matrices of E. Every possible relevant quotient plane must occur among rank-three circuits; on that plane, join rank-two splits on its four lines with rank-three splits on the plane itself. 12,268 candidate planes, 12,214 repair only one dimension and the other 54 repair two; five are required. Independent split enumerators (projective bases vs direct triples summing to the 3×3 identity) agree. A86 closes helper 75. Hence, for this fixed atom, rank_F3(T+H)≥12 for every one of the 278 old clean products H of D13, and rank_F3(T)≥11.

For a pair of helpers, if either adds new directions in at least two factor spaces after adding the other, the same projection lemma and the one-helper theorem yield rank_F3(T+H1+H2)≥13. A88 certifies this for 38,497 of all 38,503 pairs, leaving exactly the six pairs of {9,75,207,213}. See A90/A92 for more on that frontier; do not treat any uncensored pair as solved.
