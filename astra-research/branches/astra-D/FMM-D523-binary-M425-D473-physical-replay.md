# Direct physical-rank replay of the D473 exact lifted-chart certificate

A supplementary check of the repeated-A-fibre branch of D473 was run with the *full* corrected section-state enumeration. The main rank calculation still uses the quotient coordinate construction. Independently, for every 1024th section state and **every** maximal-rank-seven state, rebuild the actual 20-dimensional outer dyad basis:

1. Adjoin the two raw rank-one A0-fibre atoms of W.
2. Adjoin the ten actual lifted projected basis vectors, embedding the projected A ray into the three non-A0 coordinates and placing its raw section value into the A0 row. This produces a physical 12D strip; the chosen canonical section basis vector need not itself be a rank-one atom, because rank-one generation was already witnessed by the generating choices in the exact lift enumerator.
3. Enumerate all 15·31 physical rank-one atoms by direct echelon membership in the rebuilt strip; compare them one-for-one with the catalogue built via quotient equations.
4. Enumerate all their actual high rectangles by the 35 A lines and their B line relations; add their literal crossed diagonal dyads directly to the twelve-dimensional strip. Check that the resulting rank agrees with 12 plus the quotient-based rank.

Both full ranked histograms are unchanged, with zero rank-eight states. Type0 checked 6,199 physical rebuilds (including all 108 rank-seven states); type1 7,098 (including all 120 rank-seven states). Thus the representative computations and catalogue generation were cross-checked by direct physical linear algebra at all highest-rank near misses and deterministic samples of lower ranks. This is supplementary quotient verification, not a fully independent re-enumeration of normalization or section coverage.

Source binary425_D520_eight_high_duplicate_A_physical_rank_crosscheck.cpp, final binary425-D520-eight-high-physical-type{0,1}.log. Run with argument 0 or 1, corresponding binary425-D471-duplicate-A-type{0,1}.log on stdin.
