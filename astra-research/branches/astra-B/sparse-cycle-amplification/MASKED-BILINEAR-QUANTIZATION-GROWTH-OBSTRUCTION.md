# Integral-amplitude leading-one formulas cannot have near-minimal entrywise growth

Internal exact real/complex coefficient theorem. On any simple E-edge mask of width w≥2, consider an exact ordered bilinear decomposition with R=(1+ε)E paired products and total physical entrywise coefficient growth

    S=Σ_g ||a_g||₁ ||b_g||₁ ||c_g||₁.

Suppose every nonzero **tensor coefficient of a pure gate**, i.e. every magnitude `|a_{g,α} b_{g,β} c_{g,e}|>0`, is at least η>0. This property is invariant to redistributing scalar factors among the three legs of each atom. In particular every term with integral coefficient tensor (even if displayed via rational individual factors) has η≥1. For ε>0,

    S/(Ew²) ≥ min{ η w/8, 1/(16 ε) }.                        (1)

Also the ordinary harmonic lower `S≥Ew²/(1+ε)` always holds. R=E is impossible for w>1 over fields by the simple output-slice argument (an E×E output basis then forces a rank-one basis in the slice space, whose nonzero matrices contain a rank-w edge block). Thus no division by zero is needed. Under leading-one R/E→1 and w→∞, integral-amplitude solutions necessarily diverge from the harmonic coefficient-growth scale Ew², even with unlimited cross-vertex mixing and arbitrary dense decoder supports. This is a new **stability / precision tradeoff** for a coefficient proxy, not a rank obstruction to exact integral algorithms, not actual roundoff/input conditioning, and not a restriction on exact computation modulo a machine word.

## Proof of (1)

From the `RR-MASKED-EDGE-LANE-FLATTENINGS-NONLOCALITY.md` identity reshapes, lane span dimensions d_A(g),d_B(g) across left or right physical vertices participating in a selected edge satisfy `Σ_g (w−d_A(g))≤w(R−E)` separately for both modes. Call a gate good if both spans are ≥w/2; at most 4εE gates are not good. At such a good gate, the two nonzero input coefficient counts are each at least w/2, just by rank counting its physical vertex lane rows. If o_g is the number of nonzero output coefficients of g, then

    λ_g=||a_g||₁||b_g||₁||c_g||₁ ≥ η(w²/4)o_g.

Indeed λ_g is exactly the sum of magnitudes of all entries of the pure gate tensor, not a norm of the summed algorithm. That tensor's support is the Cartesian product of the three factor supports. Discount all good gates in the own-block harmonic helper law `MASKED-BILINEAR-OUTPUT-FOOTPRINT-NEAR-MINIMAL-GROWTH.md`. Total discounted own-block ranks are ≤Σ_good o_g≤4S/(ηw²). If S≥η Ew³/8, done. Otherwise the remaining deficit Q≥Ew/2 must be supplied by at most d=4εE counted helpers (only non-good gates), so the general lower `S≥Q²/d` implies the second case. If the set of counted gates is empty, the very positive deficit already contradicts exactness. There is no assumption of a lower bound on *summed* nonzero coefficients; those coefficients are mostly 0 or 1 anyway, and would not suffice.

With rational factors whose entry denominators all divide fixed D_A,D_B,D_C respectively, take η=1/(D_A D_B D_C). Thus when ε→0, achieving S=O(Ew²) requires D_A D_B D_C=Ω(w). The pointwise version below is stronger than making a single denominator large. These bounds do not assert inaccessible exact arithmetic in low characteristic; real absolute values and the specified coefficient representation are material.

## Fine amplitudes are needed in many wide gates, not just one

Assume S≤C Ew² for a fixed C≥1 and R/E=1+ε with ε→0. Set η=32C/w. Call a gate fine-rich if **more than half** its nonzero tensor coefficients have magnitude <η. Discount both (i) every gate with expanded output support at most w/4, and (ii) every good input-span gate which is not fine-rich. For (i) pay at most wR/4 own ranks. For (ii), at least half the nonzero atom coefficients have magnitude ≥η, hence `λ_g≥(η/2)(w²/4)o_g`, and total ranks cost ≤8S/(η w²)≤Ew/4. The union's rank debit may double count but is still an upper bound. Thus Q≥(1/2−ε/4)Ew. Since the helper law gives `d≥Q²/S`, at least a constant multiple of E gates must be counted; at most 4εE of them can fail the good input-span condition. All others have both input spans ≥w/2, more than w/4 nonzero output coefficients, and are fine-rich. Each contains at least w³/16 nonzero atom entries before the sum over gates, so altogether at least Ω_C(Ew³) atom entries lie below η across these large good gates. This is a count **with multiplicity across gates**, not an assertion about the summed target's entries. The small amplitudes must occur in a fixed positive fraction of broad gates, not just a rare auxiliary coefficient. No rescaling of individual paired-factor presentations changes this conclusion.

## Matched context

Only the two earlier intrinsic estimates (edge/lane span and harmonic deficit) and product-support counting enter this proof. Lower amplitude η is imposed before evaluating the formula (e.g. integral or uniformly quantized coefficients), not on approximated data or on floating-point outputs. [Ballard et al.](https://doi.org/10.1137/15M1032168) motivates the fixed absolute coefficient growth parameter; [Dai–Lim](https://arxiv.org/abs/2207.08769) treats a different Euclidean measure. Neither exact efficient signed circuits nor normwise stability theorems are contradicted: the theorem explains why a near-leading integral expression may have large absolute expansion, even when evaluated exactly in every data ring or efficiently with bounded-height modular arithmetic. No actual numerical error lower bound or global rank claim follows.
