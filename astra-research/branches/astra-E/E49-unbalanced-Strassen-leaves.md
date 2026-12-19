# E49: wider imbalance search on exact Strassen flags

Keep the same frozen rational rank tables as E45, but for any target axis length q choose widths s≤t, s+t=q, t−s≤10, instead of always ⌊q/2⌋,⌈q/2⌉. For each of the 12 distinct eight-class profiles of the 7 outer terms obtained by the complete E48 two-level gauge search, evaluate the sum of the 7 closed rectangular leaf ranks. This is a finite exact minimization (unordered widths are sufficient once the gauge search includes every rational basis). The pruning never drops a better leaf, and there is no assumption of equal dimensions on different axes.

The composition rule, including uneven allocation, is already in Lacelle v3 as explained in the E45 note. This is an evaluated portfolio and exact concrete witnesses, not a priority claim for the method. Frozen E45 baselines include ordinary plus near-balanced adaptive closure to a fixed point, with strictly comparable runs on conservative and expanded palettes.

- Cap 96, bound 10: 17,732 direct improved bounds over the expanded E45-only table, 18,669 over its conservative counterpart. After the same wider pass on both palettes, 24,093 formats favor the expanded leaves. Square 65,89,93 and the smallest known scoped cyclic tensor-power exponent unchanged.
- (70,81,82), widths (40,30)/(41,40)/(41,41): expanded 190,404 → 185,013; conservative 190,710 → 186,616. Both exercises benefit; matched incremental lead is 1,603, not the full 5,391.
- (89,93,94), widths (46,43)/(47,46)/(47,47): expanded 285,324 → 285,161; conservative 291,213 → 290,702. Matched lead is 5,541. Leaves are two 39,766 (43×46×47), one 40,205 (46×46×47), and four 41,356 from 46×47×47 (one is an exact padding/crop to 43×47×47). This leaf count gives 285,161. The wide search produces an actual distinct recipe; proof/export is over Q.
- Artifacts: E49_strassen_unbalanced.cpp/.py, E49-matched-summary-cap96-d10.json, E49-strassen-unbalanced-{expanded_astra,prior_project_plus_full_odd}-d10-cap96.json. Gauge matrices from E48-exact-outer-rational-gauge-masks.json.

## Uniform unbalanced family

For d≥7, set target (4d−3,4d+1,4d+2) and widths (2d,2d−3)/(2d+1,2d)/(2d+1,2d+1). The explicit gauge indices (0,2,0) on outer source 0 give the displayed 89×93×94 profile identically for all d. Let R=Rodd(2d+1). The leaves cost two times R−4d²−28d−27 (E38+B+D, k=3), one R−4d²−10d−2 (E35 two), and four R−2d²−6d−1 (E35 one, one leaf restricted by zero padding). Thus
    R_Q(4d−3,4d+1,4d+2) ≤ 7Rodd(2d+1)−20d²−90d−60.
This formula beats expanded E45 cap96 for every d=16,…,23, by 121…163 products (d16 has another 6-term gain in the unrestricted E49 minimum). For d=7,…,15 the older expanded E45 value happens to be better. No extrapolation of the closure outcome beyond the cap.

The actual d23 sparse witness materializes 284,854 rather than 285,161 because the padded 43×47×47 leaf loses 307 zero factors. All source leaves were completely checked over Q; branch D independently replayed every one of the 284,854 composed weight/factor rows and all 64 outer exact coefficients. SHA 1cf7a467661bfd21efd7be561278f490813949b5496d8e35c52c7e98ee61cabc. The full materialized artifact was not checked by the single flat brute-force verifier.
