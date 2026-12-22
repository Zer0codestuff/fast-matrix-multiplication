# F783. Full ⟨2,2,t⟩ at short width: exact geometric border-rank dossier

Private consolidation. No publication or claim of progress on the square-MM exponent. Exact ordinary bilinear rank, geometric border rank over algebraic closures, and arithmetic operation counts are different measures.

## Provable scope

For every field (after passing to its algebraic closure), the geometric border rank of full ⟨2,2,t⟩ is at least 3t+1 if t is odd or t=2,4,6. The lower is via F688 parity, F747 paired Quot equality and positivity at t=2,4, and F756 paired equality plus formal lifting at t=6. Nothing here proves a width-eight bound of 25; F766 excludes mixed divisor profiles and F760 some punctual profiles, but the pure (4,4)+punctual profiles are not closed.

Over characteristic zero and in every positive characteristic p≥7, the geometric border ranks at t=1,…,7 are consequently [4,7,10,13,16,19,22]. Over **all** characteristics the first four values are exact. At p=3,5 width five is also 16. The present proof does not give a matching 19 at width six in p=2,3,5; width six is 19–20 there, since two integral BCLR width-three tapes give 20.

## Audit pins for the new even lower bounds

- t=4: F747 `F747_PAIRED_QUOTIENT_C2_FULL_22_WIDTH4.md`, SHA 2eee4a8ad5e2a7f3c662318b4113a82fecb4a1b2d0b88963c95670fa47bb26d8. Independent C982 `../astra-C/C-FMM-982-independent-F747-paired-quot-audit.md` and F312 `../astra-F/F312-independent-F747-paired-quotient-audit.md` (§§4–5 independently audited). The two limiting quadrics' quotient determinants coincide after normalization including their possibly nonzero divisorial torsion. This is what rejects two valid one-sided countermodels.
- t=6: F756 `F756_WIDTH6_FORMAL_LIFT_PAIRED_QUOT_EXCLUSION.md`, SHA 47fde3918728d78bb793959d8bd20367a154ea0297a5334d46f0c9d75cbe8157. Independent C990 `../astra-C/C-FMM-990-independent-F756-formal-lift-audit.md` §§1–2 and F317 `../astra-F/F317-independent-F756-formal-lift-audit.md` §§3–4. A width-torus-fixed equality quotient has two full Λ²Q widths and one (3,3) modified width. The obstruction map for pulling back a lift from a full width to its native Q-source is injective, and all residual Hom maps can be corrected at every order. Thus a full Λ²Q width would give nonzero global Hom into the generic term-image sum, impossible.

## Explicit coefficient sources for uppers

- t=1,2 classical; Strassen for t=2. t=3: BCLR 5+5 with complementary shared row, e.g. [Landsberg–Ryder, arXiv:1509.08323, Eq. (2)](https://arxiv.org/abs/1509.08323). `F770_width6_allchar_BCLR_cross_jet_scout.py` exactly replays the integral Laurent tape for widths two masked and three full (sign-normalize their lone C12 coefficient in the displayed convention).
- t=4: [Alekseev–Smirnov Theorem 1, DOI 10.4213/spm47](https://doi.org/10.4213/spm47), integral Laurent, independent exact C982. Primary-note F748. Ordinary rank remains 14.
- t=5: two complementary overlapping masked (3×2)(2×2) leaves, 8+8, [Alekseev–Smirnov Theorems 2–3, DOI 10.4213/spm47](https://doi.org/10.4213/spm47), no denominator except 2 in the replayed 8 tape.
- t=6: complementary 11+8, primary coefficient replay F757 (DOIs 10.7868/S0044466915040171 and 10.4213/spm47). Scope Z[1/151200]; char7 uses the distinct exact two-term tangent replacement C994 `../astra-C/C-FMM-994-width6-border19-F7.json` in the old masked width-four leaf.
- t=7: complementary 11+11, original [Smirnov theorem, DOI 10.7868/S0044466915040171](https://doi.org/10.7868/S0044466915040171). The same masked11 leaf used in F757 works in char0 and at p≥11; the exact C994 repaired leaf can be reflected and reused at char7. No independent new width-seven lower compared with F688.

## Method transfers, distinguished from the exact list

F750 (independently F314) is exact width-four geometric border additivity with arbitrarily many scalar attachments sharing A and separate in/out legs. F751 (F322 audit) gives a sufficient relation-span test for genuinely non-scalar companions, each of known exact/rank-saturated wedge cost. F765 proves the scalar transfer also for width six, scoped to the known upper fields. It is not the unrestricted rank-one border-additivity conjecture. F759 and F768 give general formal-profile exclusions; F766 closes both width-eight mixed divisor types but not the pure punctual residual. Negative construction and field-repair scouts remain as separate reproducibility files, not unrestricted obstructions.
