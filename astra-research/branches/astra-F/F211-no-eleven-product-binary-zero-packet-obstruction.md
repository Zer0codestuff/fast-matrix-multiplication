# F211 — Exact exclusion of 11-product binary zero-packet obstructions

Every binary zero packet with at most eleven products admits a fixed-factor-residue first lift modulo 4. F209 gives ≤10. The global first-obstruction length interval is now [12,28]. This theorem has no implication of a rank-48 construction or a lower bound for nonzero matrix-multiplication target lifts.

As in F206–F209 an obstructed tape contains a detecting circuit, whose marginal ranks have d₁≥3 and d₂,d₃≥4 by F201/F208. For eleven terms the splitting theorem bounds d₁+d₂+d₃≤12. The possible sorted formats are (3,4,4), (3,4,5), (4,4,4), and no others. For each pair, circuit unsplittability forces that pair's column rank ≥ sum of its marginal dimensions minus one. For example AB rank lies in [d_A+d_B−1, 11−d_C]. Thus AB rank is 6 or 7 in (3,4,4), 6 in (3,4,5), and 7 in (4,4,4). The other pair ranks are checked by the same upper and lower inequalities. C's row space is any d_C-space in the AB kernel. This is unique except for (3,4,4) at AB rank 6, where all 31 hyperplanes of the 5-dimensional kernel are tried via their nonzero annihilating functional.

Enumeration builds independent A orbit representatives in a different way than F209. Generate nonzero-label supports under cyclic and transvection GL₃ or GL₄ generators, then positive multiplicities modulo the exact stabilizer of each representative support. The orbit-stabilizer index is checked against an independent generating enumeration of all ordered independent image bases (168 or 20,160 respectively). The F209 greedy in-group B orbit coverage proof is unchanged. For the specific AB target rank h, monotonic pair rank deficits use h−d_A and h−d_B; no assumed rank-equality holds when there is slack. The code only calls a completed zero sum a circuit if its product columns have rank ten. The 48/60/64 entries fit in exact bitsets and the termwise gamma solves are binary.

| Format; AB rank | A profiles | DFS nodes | candidates passing all circuit tests | no lift |
|--|--:|--:|--:|--:|
| 3,4,5; 6 | 120 | 15,541,835 | 3,459 | 0 |
| 4,4,4; 7 | 544 | 116,313,466 | 111,491 | 0 |
| 3,4,4; 6 | 120 | 15,541,835 | 4,844,854 | 0 |
| 3,4,4; 7 | 120 | 166,817,502 | 963,172 | 0 |

Counts of candidate tapes can contain equivalent charts, but none is removed via any claimed uniqueness. The exhaustive test uses bit-log carry and ascending Gaussian reduction. A rerun with the audit flag reproduced the entire census and checked 5,786 deterministically spaced circuit tapes using direct integer counts, independently encoded derivative positions, and descending elimination. Unrestricted obstruction length is still open; at twelve products the possible formats extend at most to (3,4,6), (3,5,5), (4,4,5).

Reproduce as F209 with `recursive-poison/zero_packet_eleven_circuit.cpp`; arguments are `d_A d_B d_C h` and optional `audit`. Summary and progress logs adjacent. See the [Lovitz–Petrov splitting theorem](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/generalization-of-kruskals-theorem-on-tensor-decomposition/515357D904DD4AD1042F37BBCBC95B35) for the necessary two-mode rank.
