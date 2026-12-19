# r45 grouped transfer certificate and exact arithmetic choices

All four standalone rational 12×96×82 archives below have been fully checked against 8,923,447,296 Brent coefficients and three noncommuting block tests, with zero failures. Their fixed exact high-band algebra and constituent leaves have separate replayable checks.

| Variant | Bilinear products | Nested signed adds | Nested nonunit scales | Notes |
|---|---:|---:|---:|---|
| F145 | 44,753 | 1,520,624 | 571,320 | Five exact channel moves, width-11/12 chart |
| F163 | 44,890 | 985,206 | 331,166 | Two shared-half moves with independently solved receiving rows, width-10/12 chart |
| F156 | 44,981 | 1,041,744 | 351,048 | Exact optimum in the broader same-grouping two-C-width no-transfer price model |
| F139 | 45,069 | 1,339,790 | 493,984 | Exact optimum in the original fixed-C-width no-transfer price model |

F145 saves 228 products relative to F156, but neither a practical speedup nor a global rank improvement is asserted. F163 dominates F156 in the shown *explicit compiler's* three operation counts: −91 products, −56,538 additions, −19,882 scales. F145 and F163 give separate tradeoff points. Add/scale counts are exact operation upper ledgers for the nested recipes, not optimal counts. Unit signs fold into signed gates.

## Broad two-width no-transfer optimum (F158)

Keep the public r45 outer and its common-factor grouping, uniform A/B leaf widths 6 and 24, and pay each independent leaf at the closed exact cap-96 catalogue table. Allow arbitrary paired GL₇(Q) gauges on the C coordinate and any at-most-two integer widths summing to82 (zero low allowed). The minimum is **44,981**. The previously certified lower 44,818 was intentionally conservative and is superseded.

* Number of high blocks 1,2,3: aggregate true high tensor lower and exact width price knapsack give lower prices 45,229 /45,310 /45,102.
* Four high blocks: using Jeserigk's formally proved exact tensor-rank 26 for ⟨4,2,4⟩ in place of Yang's weaker bound 25, all admissible saturations and prices cost at least45,311. Primary theorem: https://github.com/Justus42/matmul-rank-n2m/tree/53e9608398bbeaaa7b9306d5b732f23ff6997171 (Palomar PALOMAR-2026-11-26-000064).
* Five high blocks: F138 exact root-pair certificates at q=11,h=1 plus separate width bounds give45,069.
* Six high blocks: F143/F146 gave44,981 lower. F155's exact common missing-ray intersection finds the attainer with widths (12,12,12,12,12,12,10), not present in the identity/single-shear atlas; F156 materializes and verifies it.

F157 checks arbitrary many C widths at 14 *specific* exact rational gauges including F156; same best 44,981 (14,046 rank-release histograms). This is not a completeness theorem over all GL gauges with three or more widths. F159, keeping the F156 C gauge and high subspace, additionally finds no improvement even with arbitrary rational A/B gauge and all two-level widths over six output permutations. Mixed freedoms simultaneously are not jointly proved exhaustive. The simple all-G multilevel dual relaxation F168 is too weak to certify three or more widths.

## Algebra behind F163

A usual cross-group update adds the same dyad (with group-dependent scalar weights) to a circuit of groups. F163 instead fixes only the left vector ℓ while giving each receiver its own right row r_g. Conservation is the exact linear condition a_p⊗r_p=Σ_g a_g⊗r_g. In a rank factorization M_p=L_pR_p, given ℓ=L_p x and r_p=y^T R_p, the additional linear equation y^T x=1 guarantees the pivot loses exactly one rank. For each receiver, preserving rank follows if either ℓ lies in its existing column space (then r_g is free) or r_g lies in its row space. One assigned receiver may increase rank when leaf-price savings pay for it. F149/F161's exact linear solutions use nonproportional receiving directions, so an individual such move is not a single older scaled common dyad; this does not exclude other multi-step explanations.

Two such moves take the same triple-group band from rank2 to0, paying two cheap singleton resurrections; physical price decreases 44,981→44,949→44,890. The new 6×24×30 leaf decomposes as Smirnov40×Kauers–Wood63 (2×8×5), 2,520 products with 18,662,400 exact Brent checks and 3 block tests. The general simultaneous-pivot and designated multi-drop variants F150/F165 use extra linear normalization rows at fixed shared half, and are validated by exact conservation in every attempted positive. Those finite terminal scouts gave no better ranks.

## Files

* Main physical: 12x96x82_m44753_Q_F145-multiple-nongauge-transfers.txt.gz (raw SHA f420fbb012fed559fc62b100eb002c1d1f88c9c45d0a17012b1828025036e742).
* Low-add physical: 12x96x82_m44890_Q_F163-r6-shared-half-transfer.txt.gz (raw SHA 0cef94c61e0935b1ef723f736d889ae736208b8c0ace98dc970baa715eef29dd).
* Exact broad control: 12x96x82_m44981_Q_F156-exact-any-two-level-no-transfer.txt.gz (raw SHA 0ca8738681bfea7c620c771319da92b783556066cf5e5012b68525c1eb393cc1).
* Exact fixed-width control: 12x96x82_m45069_Q_F139-exact-no-transfer.txt.gz (raw SHA 60c5d0444cbf19fb7e27a72eda15ab71b31c24a7235df204ec8283932f6c0aab).
* F158-R45-EXACT-ANY-TWO-C-WIDTHS-OPTIMUM-CERTIFICATE.json, F169-R45-NESTED-ARITHMETIC-LEDGER.json, F171_R45_FINAL_FAMILY_AND_ARITHMETIC.md.
