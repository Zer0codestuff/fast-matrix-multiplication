# F213 — Complete classification of the minimum-rank binary zero-carry duals

**Combined theorem (F205 + F212 + F213).** Any trilinear dual detecting the first carry of a collectively zero binary tape, while annihilating the termwise Jacobian, has ordinary CP rank at least seven. At rank exactly seven it must have a marginal rank seven, and is one of the four inequivalent Fano types in F212 (up to changing basis and permuting modes). The smallest detecting zero packet for each of those four types is exactly 28 products. Thus **any** obstructed zero packet shorter than 28, if it exists, requires all detecting duals to have CP rank at least eight. This does not resolve global minimum packet length ([12,28] after F211), nor nonzero targets or ranks over other fields.

## Proof of the missing no-full-marginal case

At minimal CP rank seven all seven factors in each bank are nonzero and span that bank's intrinsic marginal. By F201 each bank rank is at least three, and F208 rules out two ranks at most three. For the case with no full marginal, sort the sizes 3≤a≤b≤c≤6, b≥4. For each bank, its kernel K is a relation subspace of the seven CP labels, dimension 7−d, and contains no unit. Its dual code E=K^⊥ is exactly the space of evaluations of primal vectors. Conversely any such triple of codes gives a rank-at-most-seven dual, and completely determines that CP presentation up to intrinsic basis choices. Any CP rank-seven candidate is covered; dependent CP presentations of accidentally lower rank are harmless. Overlay CP position permutations simultaneously, not independently. Equal dimension axes remain ordered in our census, so there is no assumption about equal-dimension mode swaps.

The candidate atom (coordinate vectors in the three intrinsic spaces) has evaluated (x,y,z) in the respective nonzero evaluation codes. Its stationary conditions are exactly
    y∧z∈K_A, x∧z∈K_B, x∧y∈K_C.
The binary tensor uses the coordinate vectors, not their seven-label evaluations. The CP presentation with integer 0/1 entries gives its scalar evaluation modulo four. If the separately lifted evaluators are x+2h_x, y+2h_y, z+2h_z in their bitplanes, then the half-scalar bit is
    [popcount(x∧y∧z)/2 + parity(h_x∧y∧z) + parity(x∧h_y∧z) + parity(x∧y∧h_z)] mod 2.
The count in the numerator is even by stationarity; the code derives h by bit-addition on the chosen evaluation basis rows. An obstructing packet exists exactly when a sum of the compatible binary tensor columns is zero and their extra carry bits sum to one. The solver tests this by exact four-word binary elimination (at most 216 tensor coordinates) for every ordered code orbit. Ambient basis changes and arbitrary lifts of a dual are legitimate because on a binary zero tape any change of the lifted dual by a multiple of two has zero correction pairing modulo four, and changes of primal representatives in each term contribute only its annihilated Jacobian.

## Full coverage and independent checks

Use low-pivot RREF canonical spaces, marking A orbits under S₇, B orbits under exact A stabilizers, and C orbits under their intersection; if an intersection is trivial all C spaces remain distinct possibilities. The tool's early-stop mode did not exit early: all 16 cases have `complete=1`. The table reproduced under independent Burnside (higher-pivot code enumerator, one representative of all 15 permutation cycle types and exact group multiplicities) is:

| marginal sizes | relation-code orbits | compatible atom columns | obstructions |
|--|--:|--:|--:|
| 344 | 64,076,126 | 857,634,430 | 0 |
| 345 | 19,209,292 | 461,329,177 | 0 |
| 346 | 1,174,846 | 55,001,741 | 0 |
| 355 | 5,920,956 | 266,207,009 | 0 |
| 356 | 388,641 | 34,980,981 | 0 |
| 366 | 30,577 | 5,642,905 | 0 |
| 444 | 103,922,667 | 2,590,470,484 | 0 |
| 445 | 30,997,513 | 1,453,440,365 | 0 |
| 446 | 1,870,985 | 173,006,093 | 0 |
| 455 | 9,478,662 | 854,872,569 | 0 |
| 456 | 609,745 | 109,050,759 | 0 |
| 466 | 46,279 | 16,438,418 | 0 |
| 555 | 3,009,414 | 526,145,523 | 0 |
| 556 | 212,054 | 72,929,227 | 0 |
| 566 | 18,614 | 12,466,907 | 0 |
| 666 | 2,271 | 2,911,550 | 0 |
| total | **240,968,642** | **7,492,528,138** | **0** |

Independent direct Python audit checks 1,024 varied charts (64 by seeded draw in each of 16 formats) with 218,073 legal atoms. It recomputes contractions and integer evaluations without the bitplane trick and solves the extended binary-column dependence with independently ordered coordinates and opposite pivot order. It matches all counts and decisions. Orbit count agreement with Burnside is exhaustive, whereas this alternate local evaluation replay is sampled. Elementary half-bit identity and exact elimination give the full negative proof. The narrow Fano bank with two codimension-one banks was also separately tested: 115 chart orbits per type, 3,850/14,841 legal atoms, none.

Replay names under `recursive-poison`: `zero_packet_exact_rank7_no_full.cpp` (compile with clang++ -O3 -std=c++20; run over each table line's three separate dimensions); `zero_packet_exact_rank7_burnside.py`; exact `..._first_result.log` and `..._second_result.log`; `zero_packet_exact_rank7_check_samples.py` and frozen sample ledger; `zero_packet_exact_rank7_no_full_consolidated.json`. This is a finite-field, fixed-first-carry structure theorem, not an external priority or asymptotic matrix-multiplication claim.
