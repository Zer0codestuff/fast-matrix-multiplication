# A1967 — Six gap-three hosts are universally additive and split-rigid

Each 9×7×5 rank-12 host T of A1962 is additive with **any complementary tensor U** over characteristic zero, and every minimum decomposition of T⊕U separates entirely into the two physical groups. This is stronger than the A1962 rank bound and not an appeal to the generic BPR gap-two hypothesis on T, which is not met. A1965 applies this to close all 12 separated four-anchor totals from the four-anchor frontier, at exact rank 34.

## Matched rank-tight projection

Let T be any tensor of exact rank r, let W be its A-slice matrix space in B⊗C, and let π be a projection on C alone. Suppose π kills k independent directions of W and (I⊗I⊗π)T has ordinary rank r−k, attained by its dimension in some one mode. Then T is universally additive. In fact for a candidate s-term decomposition of T⊕U take its opposite pair span E. It contains W, and the extension of π by identity on U kills the specified k directions in E, so π(E) is a rank-one generated span of dimension at most s−k containing the full projected slice space. A basis of its rank-one generators gives the projected tensor a formula with at most s−k terms. The reduced T alone is rank-tight; the [BPR gap-two theorem](https://arxiv.org/html/1902.06582v2#S4.Thmtheorem17) therefore gives projected rank exactly R(U)+r−k. Hence s≥R(U)+r, attained by independent formulas. Quotienting k independent **slice matrices** is essential; mere loss of k coordinates in C is insufficient.

The same hypotheses imply minimum-decomposition rigidity by A1932. In more detail, the projected E of every minimum has dimension exactly R(U)+r−k, and every independent projected dyad basis gives a minimum of the projected sum. That sum with one rank-tight component has every minimum split (A1883). Thus projected E has zero in both off-diagonal channels. In any mixed minimum of an additive sum, both opposite off-diagonal channels are nonzero (A1876, absent-channel lemma); a projection on only one paired axis must preserve one of those channels. Contradiction.

## Physical data for the six projections

Rotate axes so each 12-host has shape 9×7×5. Each recorded map sends C into F². The exact A-slice dimension drops 9→4 (five independent killed slice directions), and its resulting B marginal rank is seven. The projected twelve native rank-one terms already span a pair space of dimension ≤12−5=7, by the same kernel argument, so the lower and upper ranks are both seven. Characteristic zero is inherited from A1962; all selected A/B exact rank minors in this projection have magnitude one.

| Pair | Physical C-axis | Physical coordinates in C | Two dual rows |
|---|---:|---|---|
| 6,79 | 2 | 19,21,1,3,4 | 11000; 00110 |
| 7,80 | 0 | 19,21,1,3,4 | (1,−1,0,0,0); (0,0,1,−1,0) |
| 8,78 | 1 | 19,21,1,3,4 | (1,−1,0,0,0); (0,0,1,−1,0) |
| 9,82 | 2 | 19,21,1,3,18 | (1,1,0,0,−1); (0,0,1,1,0) |
| 10,83 | 0 | 19,21,1,3,18 | (1,−1,0,0,−1); (0,0,1,−1,0) |
| 11,81 | 1 | 19,21,1,3,18 | (1,−1,0,0,−1); (0,0,1,−1,0) |

A1964 discovered the maps in compact coordinates. A1965 independently expands each native host in physical coordinates using FLINT rational coefficients, applies the displayed coordinate forms, reads both minors, and rechecks the full directness of each of the 12 four-anchor totals. Every such total has two 12-hosts and an unchanged 10-host, so rank =12+12+10. Only these physical localized cases, not the full rank of six-square multiplication, follow. Results are in FMM-A1965-two-host-projection-physical-replay-result.json.
