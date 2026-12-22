# A2132 — New 153 charts from width-eight parents; first true crossings outside the previous search

This work follows A2121's exact two-slack flag classification. It has not
produced a 152-product algorithm. The public exact count is still
[153 for 6³](https://fmm.univ-lille.fr/6x6x6.html).

1. On the existing Lille 668/203 source, the genuinely independent
   section and decoder shears are allowed simultaneously in the middle
   flag cell (internal and external slack directions distinct). A2122
   took exact conditional raw-width improvements. A2123 instead
   optimizes the sum of ranks of the complete same-A tensor banks:
   under a rank-one change of one flag map every bank gets a rank-one
   correction; membership in its row/column spaces and a scalar test
   give the exact rank change. Every rank-one move with positive gain
   must lie in one of the enumerated finite bank halfspaces. Across 600
   bounded warm starts, best traced output 162 after reencoding, not
   better than the older uniform+paired 161 on this independently
   published 203 source. This step is an exploratory control, not a
   new fixed-flag optimum.
2. A2124 makes ten alternative exact 668/209 parents by taking existing
   six-square 153 charts and adjoining the published [Kauers–Moosbauer
   width-2 56-call algorithm](https://fmm.univ-lille.fr/2x6x6.html) as an
   auxiliary column bank. Unlike the 203 source, their pinned restriction
   begins at 153. A2125 finds separate auxiliary GL₆×GL₆ gauges, increasing
   valid*binary* physical A-line contacts to 12 and 13 instead of previous
   row/column-permutation scores four. Their integer unimodular lifts are
   replayed on the full 668 tensor, all 82,944 equations, max abs 5/6.
3. A2126 performs true binary rank-changing walks in the parent, with
   the projected operator exact by design. Independent A2127 confirms
   97 archived parent/restriction pairs and tests 80 soft-map starts:
   best 153. A2129's chosen six projected supports all lift to exact
   ternary; A2130 independently verifies each ordered full 46,656-entry
   tensor. All six have distinct characteristic-zero physical
   factor-matrix rank multisets, and none matches any of the five
   named prior seeds even after axis relabeling and arbitrary de Groote
   gauges. These are new constructed **153** tapes over arbitrary
   unital associative rings, not improvements to the product count.
4. Two 153 witnesses (A2129 #33/#94) have seven crossings of A2031, each
   crossing marginal dimension five. Their A1538 ancestor already had
   those counts, so the geometry does **not** solve A2120's necessary
   dimension ≥6 for a strict reduction. The next A2131 bounded parent
   walk instead scores genuine packet crossings and physical bridges,
   not changed literal triples alone. Final exact checks/SAT only after
   its output is validated. Next constructive step is a mixed paired
   dictionary of its genuinely crossing charts, rather than a re-run
   of the now-classified 667 rigid chart geometry.

## Evidence

`FMM-A2130-regauged-width8-153-independent-result.json` (SHA 3980e422…)
lists all six exact tape hashes, crossing counts, and literal overlaps
with the old seed portfolio. Representative #33 with seven crossings:
`FMM-A2129-GL-width8-lift-result-33-TERNARY-EXACT-0.json`, SHA `8a3a5be6…`.
The output factor is stored in cyclic trace order. A2130 independently
uses sparse integer contraction and exact Fraction-valued physical
matrix ranks, not the sign SAT solver equality check.
