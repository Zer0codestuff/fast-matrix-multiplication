# A1412 — The new two-plus width-16 core has exact rank 16

This concerns the one 16-term core in A1366, not all two-plus transitions or the whole 6³ problem. A1376 removes two scalar blocks using substitution and projection, leaving a 9³ tensor whose candidate improvement would have rank at most 13. A1407 excludes such a formula once six exact factor pairs are present.

## Force all six pairs by clean slices

This step makes the odd-saturation argument of A1394 optional for this particular closure. There are two requested pairs in each of (A,B), (B,C), and (C,A). For each pair, A1412 gives an explicit functional on the complementary mode whose tensor contraction is its prescribed nonzero rank-one dyad; the same functional annihilates all four factor lines appearing in the other two pair families on that complementary mode. The two requested dyads of a given pair type are independent.

Consider any minimal rank decomposition of the 9³ tensor of length at most 13. Its paired dyads on any two modes are independent, since otherwise a dependence lets one eliminate a product by altering the complementary factors. Inductively reserve the six dyads in any order. The clean contraction writes the next desired dyad as a linear combination of the current formula's dyads. Its coefficients are zero on all currently reserved products involving the complementary mode. It is not spanned by the already reserved dyads of the same pair type, by independence. Thus replace an unreserved current dyad having nonzero coefficient in that linear combination by the desired dyad, and solve for its original dyad. This is a linear basis replacement among paired dyads; the new dyad is rank one and each already reserved pair survives. A product count reduction during this process is impossible by minimality (and rank≤12 is independently excluded by the rank-seven commutator). All six exact pairs are now reserved. No orthogonality or generic-pair rank assumption is needed.

## Lower bound on the same core

A1407 closes the residual branch for six reserved pairs, by separating the four possible numbers of deficient residual marginals. The three mode cases are symmetric in their checked conditions, but the stated certificates explicitly cover each orientation. A1399 yields a seven-row inconsistent system for all three deficient, A1400 supplies the unique completions and rank-one hyperplanes for two deficient, A1397 and the fixed wired quotient handle exactly one deficient, and A1388–A1393 eliminate fully saturated marginals. This shows no length-13 decomposition on 9³, hence a lower bound 14, and restores the two scalar charges to 16. The original 16 products provide the upper bound. The proof is valid over Q and C.

Reproduction: fmm_a1412_missing_pin_forced_by_clean_slice.py, with explicit six functionals in its JSON. The all-six subcase theorem and replay references are in FMM-A1407-six-mandatory-pair-branch-closed.md. This gives no global 152 or global two-plus impossibility.
