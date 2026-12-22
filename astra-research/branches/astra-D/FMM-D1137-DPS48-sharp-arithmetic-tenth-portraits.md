# D1137 — sharper tenth-edge arithmetic obstruction and split-field portraits

Fix one of the 24 critical old ten-leaf supports isolated in D1127/D1128.
With one nonzero factor per native plane, **each** mode has rank at
least eight over any characteristic-zero field lacking the primitive
sixth root, not merely mode C as used in D1132. Thus the span sum is
at least 24. This gain is useful for all larger supports containing
one of those ten sets. It is not a new unconditional refactor cutoff.

Over a split characteristic-zero field, every minimal-rank seven
portrait in each mode is independently projectively equivalent to a
*homogeneous* portrait: one common sector chosen for all ten leaves.
This is a statement about labelled factor lines, not about the signed
tensor coefficients or the existence of another decomposition.

## Calculation

D1129 records all leading-sector assignments attaining seven. Inside
a mode, group the labels by the signatures of their assigned sectors
across the entire minimizing list. The groups partition the labels;
all assignments are exactly independent choices of one sector per
group. Exact profile tables:

| mode | groups (size:rank) | which distinct sectors are projectively equivalent? |
|---|---|---|
| A, 8 supports | 4:3 and 6:4 | all six pairs on the small group; 0–1 or 2–3 on the large group |
| A, 16 supports | 7:4 and three 1:1 | all six on each singleton; 0–1 or 2–3 on the large group |
| B, 8 supports | 4:3 and 6:4 | all six on the small group; 0–2 or 1–3 on the large group |
| B, 16 supports | 7:4 and three 1:1 | all six on each singleton; 0–2 or 1–3 on the large group |
| C, 24 supports | 10:7 | none |

Directly check these partitions and all pair equivalences with
Q(zeta), zeta²−zeta+1=0, using first-basis coefficient
systems and the connected support-graph ratio criterion of D1131.
For every equivalence the computed nonzero vertex scales satisfy
all edge ratios. For every obstruction the two supports disagree,
the lexicographically first bases differ, or a cycle ratio fails.
Tables of the original labels, exact ranks and obstructions are in
`verify-D1137-DPS48-ten-all-sector-projectivities.json`,
SHA256 `ddfaa6b5dbd542440a26b46dc3be5444964f7ec174c3307f12e311b31133894e`.

## Why minimum rank constrains all occupied sectors, not just one leading order

Assume a mode has rank seven. For any one sector, put it first in
the block order. The set of labels that use it has to be a union of
whole signature groups, because its leading assignment minimizes
the D1128 lower bound. Thus there are no partly occupied groups.
For a fixed sector the subspaces spanned by the rays of the groups
are direct, since their ranks sum to seven, the full projected rank
is seven, and each occupies its stated rank in that sector. Taking
the direct sum over sectors, the complete group ambient spaces are
direct, even for vectors sharing multiple sectors. Consequently
each actual group spans exactly its indicated dimension. In every
occupied sector its projected list has that same dimension, so
the projections on the actual group span are isomorphisms.
Two occupied sectors therefore give labelled projective equivalents.

For a nonsplit base field, occupied sectors come in conjugate pairs
0–3 and 1–2. The large group has no such equivalence in A, B **or C**,
a contradiction. The total old sum is at least 8+8+8.

Over a split field, choose one occupied sector of the large group.
The small group(s) projectively agree with that sector, whichever
sectors those small groups actually occupy. Assemble the group
isomorphisms on their direct sum. This identifies the original
rank-seven list projectively with all ten labelled rays in the one
chosen sector. C actually occupies only its one sector. Independent
nonzero amplitudes are intentionally not constrained.

Replay: `OPENBLAS_NUM_THREADS=1 SYMPY_GROUND_TYPES=flint ../../../.local/env/bin/python -B verify_D1137_DPS48_ten_all_sector_projectivities.py`.
