# F218 — No binary zero-packet lifting obstruction through twelve products

For any collectively zero binary tape of up to twelve rank-one products over three factors, preserving every factor modulo two, there is a lift of the same tape to a zero sum modulo four. Thus the global first-obstruction length is in [13,28]. This theorem does not apply to a fixed nonzero target or imply a matrix-multiplication rank bound.

F211 gives the result through eleven. By partition into circuits (F206), it suffices to inspect a detecting circuit of twelve products and its intrinsic margins, sorted a≤b≤c. The splitting theorem gives a+b+c≤13. F217 excludes (a≤3,b≤4) at any c, while F216 excludes all a,b,c≤4. Also a≥3 by F201. The exact remaining possibilities are (3,5,5) and (4,4,5). Their marginal sums saturate the splitting bound, so paired column ranks are determined: in both cases AB rank 7; AC/BC ranks 7/9 and 8/8 respectively. For example, AB rank is at least a+b−1 by unsplittability of the pair list and the two-factor splitting theorem, and at most 12−c by the C rows in the AB kernel. Equality follows. The C row code is exactly that kernel; no choice of smaller subspace is unresolved.

Apply the F209/F211 primal enumeration unchanged, widening the tensor accumulator to exact 128 bits (≤80 actual entries). Support automorphism order is checked by explicit GL₃/GL₄ enumeration and orbit-stabilizer. For each exact A orbit, retain all B columns in the already-spanned space or the next standard basis column; sort within equal-A groups by the F209 greedy proof. Bound prefix monotonic ranks using final AB rank 7. After exact C-kernel extraction, filter zero C columns, missing pair ranks, and proper subdependencies (circuit means twelve columns of span rank eleven). At each survivor compute first carry via two bit planes and verify solvability in the derivative span. A rerun includes independently encoded position order, direct integer counts and descending elimination on a deterministic sequence of samples.

| shape | A profile orbits | prefix nodes | full-circuit survivors | independent direct samples | nonliftable |
|---|---:|---:|---:|---:|---:|
| 3,5,5 | 174 | 852,470,845 | 6,635,688 | 6,481 | 0 |
| 4,4,5 | 1,048 | 393,670,744 | 842,028 | 823 | 0 |

As a separate cross-check not needed by the proof, another full run directly certifies the format 3,4,6 (1,166,635 surviving circuits, 1,140 independent direct samples, zero obstructions). General dual blindness in 3×4×d already covers it. The partial exploratory 3,4,5 run was stopped when that stronger theorem was available; it is not used in the proof.

Replay `recursive-poison/zero_packet_twelve_circuit.cpp` with arguments `3 5 5 7 audit` and `4 4 5 7 audit`, terminated normally in both used cases; third/fourth summary rows are labeled explicitly. Logs use separate `summary` rows for completed families. Fixed-factor-residue first lift is a binary Gaussian solve, not branch heuristics.
