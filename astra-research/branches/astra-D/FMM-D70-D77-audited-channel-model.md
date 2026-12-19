# D70–D77: exact channel-price certificates and finite pencil atlases

## Scope

These proofs concern the published explicit Perminov 2×4×7/r46 outer and its fixed 23 proportional-A pairs, the displayed row/block widths, and upper prices of explicit inner MM leaves. The exact minimizations below are **price-model relaxations**, not lower bounds on unrestricted tensor rank. In particular labelled fixed-activation-capped bounds do not apply to a cross-group substitution which can increase a receiver's original activation count. The unrestricted cap ≤2 bounds do apply to a redistribution model only if each new pair high-channel rank remains ≤2 and the same physical leaf price chart is used.

## Exact lower price certificates

Restrict the coarse outer to the kept r C directions and any common-core local row/inner indices. This is exact M(2,4,r); the original shared-A pairs contribute their relaxed high-channel ranks via rank factorizations. Yang v3 (arXiv 2609.14393, Theorems 1–2 and Shitov for r=2) gives `8,14,20,25,31,37,43` for r=1..7. The scalar-sum bound feeds an exact group-price knapsack for arbitrary heterogeneous A/B effective widths. All groups have a common local core because widths are positive. See `audit_D68_nonuniform_slice_cost_floor_result.json`.

E's exact F30 constraints `F30-CHANNEL-LOWER-r5-codim5-inequalities.json` give 9,436 integer lower mask capacities. A nonnegative rational multiplier certificate is checked algebraically with the exact adjusted nonlinear per-group costs, optionally keeping the Yang integer knapsack. D70 gives e.g. D67 (46,92,82) fixed-act floor 140,023 vs plain139,168; unrestricted floor 139,552 vs plain138,661. D73 exactly minimizes the stronger integer F30 mask relaxation with each fixed chart's actual group activation caps. Convert to deficits and reduce repeated valid mask budgets; full branch-and-bound uses a safe remaining capacity value DP. D67 (46,92,82) fixed model optimum 140,131; (47,92,82) fixed optimum142,683. Explicit model-feasible optimizers are archived, not claimed achievable by a real gauge.

D71 fixed uniform A/B case: prices `(5700,6009,6310)`, scalar sum≥31. Only two cheaper count families than140575: (rank2,rank1)=(15,1),(14,3). Exact bitset mask DP excludes all 490,314 and817,190 rank-two subsets respectively, with no floating solver implication. Explicit (13,5) allocation satisfies all9,436 masks, so exact relaxed optimum 140,575. `audit_D71_F30_exact_uniform_bound_result.json`.

## Computed atlas progress

`audit_D72_joint_compressed_F37_repricing_result.json` merges independently verified F37 323 true-rank profiles with all492 support-only D63 profiles at cutoff5: same 323 compressed labels dominate. Joint all positive p2 widths, complete p2 gauges and 160 p4 seeds reprices the (46,92,82) chart to140,823 vs D67 physical141002 and F36 physical140920; E's cross-group rank substitution separately reaches140766. No new best claimed for 140823.

D74: E F37 step2 expands to 4,711,374 ambient pairs, 1,798,340 feasible, but produces exactly the same1789 ambient labels and323 maximal realized profiles, with the same gauge representatives. Independently exact characteristic-zero minor gcds show all nonzero isolated raw rank≤1 / rank≤2 pencils fall in the original coefficient menu ±{1/2,1,2,3}; generic pencils explicitly separate.

D75: impose mixed quotient pencil conditions with all existing rank-one carriers. For each generic rank≤2 raw pencil, solve exact isolated roots of projected rank≤1 conditions. There are64 left+26 right isolated off-menu occurrences and22+2 genuinely new carriers, but exact augmented pairing still gives the same1789 and323 labels over 4,741,168 carrier pairs,1,809,331 feasible. `audit_D75_mixed_pencil_incidence_result.json`, `D75-MIXED-PENCIL-CHANNEL-ATLAS-r5-step2.json`.

D77 (ongoing atlas pairing): classify genuinely varying generic rank-one families (nine left, three right), intersect their projective lines with previously known finite carriers, then close new rays under rank-two spans. One finite generation produces 118 new left lines/16,376 new left planes and10 new right lines/351 new right planes. Neither this nor D75 certifies all rational continuum pencils or all possible compatible splits.
