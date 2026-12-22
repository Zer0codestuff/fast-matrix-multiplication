# D826 — Simultaneous max-entry confidence from D825

Let the inputs be deterministic, set S=‖A‖F‖B‖F and let Q=17 for u≤2⁻⁸, or Q=18 for u≤1/16. Under D825's exact signed-permutation wrapper and centered rounding model, take m independent runs, with m odd, and return the coordinatewise median. Exact permutations/signs and comparisons are assumed. For any one original entry, Chebyshev and D825 give failure probability at most 1/4 at threshold 2QuS. Consequently, if the median fails on that entry, at least half the m trials failed there; Hoeffding bounds that probability by exp(−m/8). A union bound over N² entries yields

    P[ max_ij |median(Ĉ)_ij − (AB)_ij| > 2QuS ] ≤ δ
    for every odd m ≥ 8 log(N²/δ), 0<δ<1.

If S=0 or u=0, D825 supplies exact zero errors almost surely, and no division is needed. Failure events can be arbitrarily correlated across entries; independence is only over repetitions, and may be replaced by the corresponding conditional ≤1/4 bound given prior repetitions. This is the standard median-of-repetitions confidence amplification, not a new concentration technique. The number of scalar products for N=4^k is m·48^k, plus median selection/comparison and exact signs/permutations; padding handles other N. This is not a single-run max-entry guarantee, a reproducible rounding-to-nearest conclusion, or a hardware performance claim. The convenience is a threshold independent of N, while the logarithmic overhead changes neither the arithmetic exponent nor D825's two distinct norms.
