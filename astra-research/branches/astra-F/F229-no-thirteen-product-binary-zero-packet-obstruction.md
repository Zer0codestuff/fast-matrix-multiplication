# F229 — No first mod-4 lifting obstruction through thirteen zero products

Any binary zero tape of length at most thirteen admits a lift to exact zero modulo four preserving its factor residues. Together with F222, the unrestricted first-obstruction length lies in **[14,27]**. This does not claim that 27 is a global minimum, a nonzero-target lift result, or a full matrix-multiplication rank bound.

## Intrinsic shapes and elimination

F218 closes length≤12. Partition through F206 into minimal dependent circuits and restrict to the active one. Sorted intrinsic dimensions a≤b≤c satisfy a+b+c≤14, each ≥3. By F217 exclude a≤3,b≤4, and by F216 exclude a,b,c≤4. Exactly five shapes remain:
    355, 356, 445, 446, 455.
For AB, rank lies in [a+b−1,13−c] by the pair unsplittability argument F209. Thus seven tracked pairs (shape,AB rank):
    (355,7/8), (356,7), (445,7/8), (446,7), (455,8).
For each AB leaf exact kernel extraction determines C, except at 355 and 445 with AB rank 7, where it is any five-space in a six-dimensional kernel, all 63 hyperplanes tried.

Use F218's code-orbit enumeration plus three necessary reductions:
* A and B label-column matroids are each connected: a direct-sum partition of that leg would split the three-factor circuit. Connectivity is computed by fundamental circuits with respect to a basis. For every prefix where the span of unused A labels drops, project past A labels modulo the remaining span. Projected AB columns must each participate in some relation: every old C column is nonzero and the future AB columns project to zero. This safely prunes a projected coloop in the prefix.
* For a smallest detecting tape of length thirteen, all pairs of factor vectors are distinct in each mode. If an AB pair repeats, merge the last vectors by XOR. Preserving stationarity and its carry bit follows by linearity and the even integer contraction on the free leg, as proved in F216; the shorter packet would contradict F218. Use strict ascending B labels within equal-A groups, with the same greedy GL basis coverage as F209. Test AC and BC pair uniqueness symmetrically at a completed kernel chart. A full non-uniqueness-pruned superset check is used for 455,8.
* In the strict search the entire C-leg derivative span is pair-span(AB)⊗C. Quotient it using an explicit AB span reduction basis; checking span of the projected A/B derivatives at the projected carry is exactly equivalent to the full primal lift check. Independent direct 128-bit audit reconstructs integer coefficients and all derivatives in opposite coordinate order on a deterministic sequence of samples. The companion unpruned/connected searches retain the full-Jacobian decision, not this quotient shortcut.

## Completed census

| shape; AB | A profiles | prefix nodes | final circuits tested | independent direct samples | nonliftable |
|--|--:|--:|--:|--:|--:|
| 355;7 | 244 | 115,290,499 | 560,948 | 548 | 0 |
| 355;8 | 244 | 1,821,148,449 | 3,042,910 | 2,972 | 0 |
| 356;7 | 244 | 115,290,499 | 13,376 | 14 | 0 |
| 445;7 | 1,956 | 7,425,541 | 67,300 | 66 | 0 |
| 445;8 | 1,956 | 170,359,436 | 50,769 | 50 | 0 |
| 446;7 | 1,956 | 7,425,541 | 1,620 | 2 | 0 |
| 455;8 | 1,956 | 859,128,690 | 23,445,283 | 22,896 | 0 |

All table entries are full passes, not partial profile sums. The last line checks a superset without distinct-pair pruning or projection and can include repetitions in its final circuit list; this only strengthens exclusion for that shape. Independent unpruned checks also excluded 4,924,347 circuits in 446 and 59,631,062 circuits in 356. No uniqueness modulo late gauge is claimed. A check with arbitrary incomplete profiles earlier in the work was superseded by these full replays.

Reproduce strict cases with `recursive-poison/zero_packet_thirteen_circuit.cpp`, four arguments a,b,c,AB-rank and optional `audit`; full-Jacobian 455 uses the frozen source `recursive-poison/zero_packet_thirteen_circuit_connected.cpp`. Final rows reside in `..._quotient_audit_result.log`, `..._full_strict_saturated_result.log`, and `..._connected_audit_result.log`; `445;7` is read from the strict **start=1** row, not an earlier start=516 restart. Primary structural input [Lovitz–Petrov splitting](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/generalization-of-kruskals-theorem-on-tensor-decomposition/515357D904DD4AD1042F37BBCBC95B35).
