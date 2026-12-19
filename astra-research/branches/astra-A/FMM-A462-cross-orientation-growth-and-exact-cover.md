# Cross-orientation recombination: two new strict integer 313 decompositions; stage-1 saturation barrier

A450 builds exact alternative bases of individual components of the completely saturated pair spaces from A390. Selecting an alternate set of rank-one dyads in one orientation, with all opposite-mode coefficients solved anew, permits new dyads and new linear spans in the other two orientations. It produces 36 distinct exact rank-313 binary decompositions (12 per initial orientation). Independent verifier A453 checks all 194,481 scalar identities and ten test products in each. Reconstructions include up to 157 changed full binary atoms relative to A255 among the displayed leading candidates.

Two strict ternary integer lifts are verified exactly (all 194,481 identities, zero violations, ten checks each) in `FMM-A459-cross-orientation-new-integer-schemes-full-verify.log`:

- `FMM-A453-cross-orientation-first-sign-lift-uv-TERNARY-EXACT-0.json`, SHA-256 `92a57db0098a82fb548df9fd02ffa885a580e03574ddceebab1ab3b6fd4e42d1` (4,685 direct additions before sharing).
- `FMM-A453-cross-orientation-first-sign-lift-vw-TERNARY-EXACT-0.json`, SHA-256 `1a5815f05e1ceb5188524ae139f8051014bc375e97047a3fc44fd21ea969640f` (4,482 before sharing).

Inserting all 36 seeds increases the dimensions of UV/VW/WU spans from 389/331/320 to 430/412/345. Exact full rank-one saturation with final SAT exhaustion gives **1,587/2,221/651** dyads in those enlarged spans. A454 closes the smaller components; four 15-slot tensor components appear in both larger orientations and A456 recognizes each as exact ⟨3,2,3⟩ rank 15 via verified matrix units (not just dimensions). The shared 18-slot component is explicitly the same rank-15 core plus three scalar slices: their W factors lie in a two-dimensional complement, so V and W projections prove rank 18 (A460).

The only remaining component, in WU, has 16 original slots, target slice rank 11, and 154 available dyads. Compact quotient flags (A461) already excluded rank 15. The A462 counter independently exhausts all **3,321,960** four-label choices (3,297,911 independent), exact rank-testing 1,528,475 choices not rejected by crude cardinality. The maximum tested lift rank is 14, below the required 15. Hence each of these three enlarged saturated pair spans has cover minimum exactly 313. This is not a lower bound for arbitrary dyads nor a proof that 313 is globally optimal.

Next: iterate cross-orientation recombination on the newly saturated spans, choosing alternatives to maximize genuine rank growth in the opposite pair directions, then retest and lift promising candidates. A464 already starts that controlled second round.
