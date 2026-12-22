# F212 — Four Fano types exhaust CP-seven carry obstructions with a full bank

The setting is a first mod-4 lift of a binary zero tape. Let a CP rank-seven dual have a seven-dimensional intrinsic marginal (equivalently one completely independent factor bank in any minimal CP expression). Up to mode interchange and independent binary basis changes it detects a binary zero carry **exactly** in one of four charts. In each of the four a detecting zero packet exists with 28 products, and there is no shorter one for that dual. This is not a classification of duals with no full bank, of all higher CP duals, or of lifts for any fixed nonzero matrix-multiplication target.

The four types consist of one free rank-seven bank A, a second bank B of columns representing the Fano matroid F₇ or its dual F₇*, and a third bank C as follows:

| B | Relation space of C (on the seven CP labels) | marginal format |
|--|--|--|
| F₇ | 0 | 7,3,7 |
| F₇* | 0 | 7,4,7 |
| F₇* | span of one Fano line's weight-3 indicator | 7,4,6 |
| F₇* | span of the all-ones vector | 7,4,6 |

F205's signed-lift argument with a full A bank rules out both other banks regular (its proof that particular signs work uses only regularity, not the bound r≤6). By Tutte's excluded minors, the only nonregular binary matroids on exactly seven nonloop labels are F₇ and F₇*: a bad minor already uses all labels. Permute B/C to put this matroid in B. Binary representations of a given matroid are unique up to basis once columns are normalized: choose an independent basis and each outside column's coordinates are its fundamental circuit's support. Consequently the remaining equivalence on labels is the Fano group of size 168, the same for the dual.

Enumerate all C relation spaces of dimension ≤4 and without unit vector (the smaller C margins are already blind by F201). Exactly 15,049 spaces, 219 orbits under the Fano group. The test is exact over F₂: the full A bank gives evaluated x arbitrary, B,C yield y,z in their evaluation codes. Tangents vanish iff y∧z=0 and x∧z, x∧y are relations of B, C respectively. For each legal atom track its tensor and the bit of half its integer evaluation. A dual obstruction is exactly an odd-bit dependence. The first 219 charts (Fano B) give 6,553 legal atoms, one obstructing chart; the second 219 (dual-Fano B) give 20,874 legal atoms, three obstructing charts. Randomized basis orders in the script only look for shorter witnesses after the complete exact test, not to decide any chart's obstruction.

In both C-rank-six charts the span of the seven BC dyads has dimension seven and contains exactly these seven projective rank-one lines; checked by enumerating every binary BC dyad. Any ambient equivalence on the two nonfree modes must permute those lines, so it preserves the C relation circuit length. This proves the last two charts are also inequivalent as tensors; the other two have different marginal dimensions.

## Minimum, not solver-dependent for full-bank classification

* Both full-C minima already proved at F203/F206 (mode permutation).
* For the all-ones C relation, any legal atom still has x∧y=0: a value 127 would give y=127 and z=0, disallowed, since y∧z=0. Thus every compatible tape embeds via C evaluation into the old full-C dual-Fano chart and has a surviving odd carry there (same Φ under restriction, unchanged under choice of lifts). The lower bound 28 transfers.
* In the line-relation chart, use the exact finite support model on all 300 legal atoms. Atoms need occur at most once in a smallest witness because duplicating any atom contributes zero in both parity and carry. Reduce the 168 tensor coefficient XORs and the one carry XOR by binary augmented elimination to 74 parity equations. The checked Boolean instance encodes each XOR by 4 clauses per two-input gate and the explicit sequential genuine at-most-27 cardinality constraint. CaDiCaL returns UNSAT; the archived 8,332-variable/17,706-clause DIMACS and DRAT proof verify by independent drat-trim (1,394 clauses in core, 323 lemmas, 7,453 resolution steps). No floating optimization bounds are used in proving the lower bound.
* Both C-rank-six upper witnesses are explicit 28 products. They were found by integer optimization, then independently evaluated directly: 168 zero-tensor coefficients, 476 tangent pairings and an odd integer half-carry per chart. These direct certificates suffice without any optimizer.

Files in `recursive-poison`: `zero_packet_cp7_full_bank.py` / its result, `zero_packet_cp7_width6_relation{7,127}.json` / `zero_packet_cp7_width6_replay.py`, and `zero_packet_cp7_line_7_cap27.{cnf,drat,log}` plus verification log. The label 7 is the binary mask of the line {1,2,3}, not the all-ones relation (127). Link to Tutte's regular-matroid criterion already recorded in F204.
