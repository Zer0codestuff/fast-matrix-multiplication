# F644. Physically invisible local cross-products change the valid lookahead palette

All counts below concern the binary F606 run-mask tensor, its fixed ordinary local block partition with at most one-bit physical lookahead, and independently paid recursive calls. This is not a bound for unrestricted sparse matrix multiplication or for any dense exponent.

## 1. Concrete exact local recipe missing from the full-stencil catalogue

Consider the live first-pair support phase s=1901, i.e. (P_A,P_B,P_C)=(7,6,13) as bit masks in trace order, and shear only the outer row index (control c=4). The visible classical monomials at this call are

    A_00 B_01 C_10,
    A_10 B_01 C_11,
    A_01 B_10 C_00,
    A_11 B_10 C_01.

Letters denote top algorithm block indices, not individual scalar entries. Replace the last two products by one term with factors

    (A_01+A_11)  B_10  (C_00+C_01).

Its cross coefficient triples (1,2,1) and (3,2,0), in row-major local trace coordinates, are invisible: no first physical suffix triple gives required input/output entries simultaneously through this phase and shear. The extra coefficients therefore produce no change whatsoever in the actual masked block multiplication, for arbitrary inputs and every suffix length. The three resulting child states are 3831, 4095 and 4031. The old scaled F605 weight sums to 6+4√11, strictly below its old bound 26−2√11 (since 6√11<20). Thus the old lower potential genuinely fails if arbitrarily designed partial local stencils are silently included. This is not a merely fractional or integer-cover counterprofile.

F639 searches all Cartesian 0–1 supports for which the intersection with the visible coordinate triples is a nonempty subset of the true monomials. It can partition up to eight true blocks by exact subset DP. Twelve such strict recipes survive across 9 different physical phases. There is a separate exact coefficient check on every visible local triple, and F642 performs actual top physical permute/mix/multiply/adjoint-scatter replays across 16,320 signed outputs, comparing directly to masked reference products. No extrapolation from numerical rate optimization is involved. Simple fully gauged classical, visible-coordinate trimming without added ghost coefficients, and single exact pair shears around sampled rank-seven/classical gauges yielded no cheaper witness in the screened 63 actions (F637/F638).

## 2. Updated finite palette still has exactly the same exponent

Add those twelve concrete stencil rows to the 1,197 full-gauge/classical base catalogue with all eight controls at every live state. F641 discovers and then **exactly verifies** a modified positive weight table differing from F605 in only nine states. The two-state root optimum from F606 is untouched. The independent replay verifies all 22,953,672 old row inequalities and all twelve new row inequalities in Q(√11); there are 111,620 equalities and no unweighted live successor. Therefore the exact finite enlarged palette still has growth base λ=3+√11. This more permissive upper recipe does not improve the root asymptotic exponent; its verified effect is local and provides a rigorous counterexample to an unjustified extension of the earlier weight proof.

Artifacts:
- F639_EXACT_GHOST_RECTANGLE_STENCILS.json
- F641_LOOKAHEAD_GHOST_EXTENDED_PRICE_INTEGER.tsv (SHA 480166e7…)
- F641_verify_ghost_extended_exact_price.cpp, exact replay log beside it
- F642_EXACT_GHOST_LOOKAHEAD_PHYSICAL_REPLAY.json (SHA b59fdfb8…)

## 3. What is and is not proved outside this finite palette

With the **old** weights, all 2,397 ordinary unshifted arbitrary-stencil actions and all 2,397 fully-sheared arbitrary-stencil actions have certified lower bounds; 19,113 of 19,176 cases across every control are proved by the combined action-specific exact arguments F617/F620/F621/F624/F631/F634. The 63 residual cases from that ledger include all twelve now explicit counteractions, and F641 revises the weights only for the concrete finite palette. One must not combine the new weights with arbitrary-stencil certifications that still reference the old weights unless the changed inequalities are replayed or shown unaffected. The ordinary unshifted arbitrary-stencil proof transfers directly: its parent weight only decreases while all original memory-state child weights remain unchanged.

This is why the safe result is the enlarged finite-palette theorem and the standalone all-state no-shear theorem, not an unrestricted arbitrary-stencil statement. The positive recipes could guide stronger search across partial-shear states, but no claim is made that every remaining partial-shear pattern is now priced or that the natural run mask improves any global MM frontier.
