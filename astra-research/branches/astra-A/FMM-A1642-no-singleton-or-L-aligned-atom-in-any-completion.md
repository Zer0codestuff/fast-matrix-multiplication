# A1642 — All exterior circuit supports have at least three slots; every inner atom avoids every L line

Scope: A1463's hypothetical rank-14 completion U of the active 21-product six-square core. This closes the whole singleton branch, including the earlier exceptional ratio strata A1619/A1623. No rank-152 algorithm or full impossibility.

Project U on its three inner spaces to obtain a *minimal* C14 formula with factors X_j,Y_j,Z_j. Write α,β,γ for the three exterior coefficient vectors; each is nonzero since Σαβγ=1. The inner slice with B exterior is (a_A L_C) in the A,C modes. Thus β belongs to the kernel of the 14-column bank (X_j⊗\bar Z_j), projecting C along L_C. The bank has dimension at least 13: otherwise a dependence could eliminate enough terms in the projected formula to contradict R(C/L_C)=13 (A1543). Since β is nonzero the kernel is exactly one-dimensional.

If any (Z_j∈L_C), its bank column is zero, so the kernel is the coordinate line at j. In particular β is supported on j alone. The same implication rotates: an L_A inner factor forces a singleton C circuit at its slot and an L_B inner factor forces a singleton A circuit.

By A1564, a singleton exterior circuit contributes the entire rank-one slice and both its paired *inner* factors lie on their L lines (and its paired exterior coordinates are nonzero). A zero bank column therefore propagates around the cycle: Z_j∈L_C forces singleton B and X_j∈L_A; this forces singleton C and Y_j∈L_B; which also forces singleton A. The original C14 then contains a nonzero pure cube along (L_A⊗L_B⊗L_C). Removing it would give a rank≤13 shifted tensor, forbidden by A1572 (and also by A1607). Thus no atom of a completion can be L-aligned in even one mode. Conversely a singleton would already imply such alignments, so all singletons are excluded. This purely physical argument is independent of every generic ratio hypothesis.

Together with the size-two exclusion A1564 and the simultaneous size-three exclusion A1641, any actual completion must have `|I_A|,|I_B|,|I_C|≥3` and at least one size ≥4. In addition every inner atom survives each single, double and triple L projection: rank savings on those projections must arise from dependencies, not vanished atoms.

**Immediate mixed-pair constraint.** No two exterior circuits can intersect in exactly one slot. Their mixed slice has its inner factor on the third L line (or is zero). If only one slot contributes, its two exterior coefficients are nonzero and its third inner factor nonzero, so the scalar of the mixed slice cannot be zero and that inner factor must lie on L, impossible. Common triple support exists by the s³ coefficient, so every pair intersection has size at least 2.

These constraints apply for arbitrary δ and any choice of C14 formula. They leave the larger circuit branches open.
