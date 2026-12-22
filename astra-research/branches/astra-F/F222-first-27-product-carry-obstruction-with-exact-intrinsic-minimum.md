# F222 — Explicit 27-product binary zero obstruction and a sharp intrinsic dual

**New upper witness.** A binary tape of **27** nonzero rank-one products represents zero but cannot be lifted to a zero tensor modulo 4 while keeping every factor modulo two. This improves the previous 28-product upper witness (F203/F206). With F218 the unrestricted first-obstruction length lies in [13,27]. The dual of this witness has exact CP rank **8**, and can be taken to have no full marginal, intrinsic shape **7×4×7**. Its scoped minimum is **exactly 27** (not a universal minimum).

## Explicit certificate

The full-bank discovery chart has eight CP labels with evaluation rows
    A: [1,2,4,8,16,32,64,128],
    B: [30,42,76,135],
    C: [3,5,9,17,33,65,128].
B is a Fano-dual matroid with a parallel extension: its eight factor columns are [8,11,13,7,1,2,4,8], and the two equal columns 8 are the parallel pair. On C the first seven columns have a single relation with all coefficients 1; the eighth is independent. A product witness in binary factor masks is saved both in this 8×4×7 chart and the 7×4×7 intrinsic projection. All 27 terms are distinct; the binary product columns have rank 26 (one minimal dependence). Direct replay for the full-bank witness checks 224 binary coefficients, 513 stationary first derivatives, and odd half-carry 9. The derivative span alone has rank 213, and adding the carry raises rank by one.

The primal A factors span a hyperplane (the relation mask is 225 on eight labels). Intrinsic dual evaluation banks in the recorded gauge are
    [192,160,65,212,202,178,145],
    [30,42,76,135],
    [33,65,148,138,146,137,131].
The exact witness file includes all 27 projected rank-one products. A separate integer coefficient replay checks all 196 intrinsic tensor entries and all 486 derivative evaluations, with odd carry (the scalar representative can change by an even-linear choice, but on a zero tape the odd pairing does not change). CP rank ≤8 follows from the displayed eight-term expression; F205/F213 show this particular detecting dual cannot have CP rank ≤7 because the packet is shorter than 28. No margin reaches rank 8.

For the literal intrinsic chart and the full-bank chart, enumerate all legal atoms (respectively 289 and 510). Encode the exact odd-dependence XOR system, with at most 26 selected atoms. Removing even multiplicities preserves both constraints, so this is complete for the scoped minimum. The intrinsic 83 parity equations become 8,894 variables/21,064 CNF clauses including the sequential cardinality encoding; full-bank 100 parity equations become 14,852 variables/32,758 clauses. Both UNSAT results have archived verified DRAT proofs. These lower checks concern only the specified duals, not arbitrary 7×4×7 duals or arbitrary CP8.

## Full-bank discovery census (not a min-length census)

Over F₂, for an arbitrary CP8 dual with a full bank, if both other bank matroids are regular they are blind by the signed-lift argument of F205, valid conditionally irrespective of length. By Tutte, a nonregular eight-element matroid arises by adding one element to a seven-element Fano or dual-Fano matroid, by extension or coextension. With no loops in a minimal CP expression, enumerate all eight-element extension/coextension cases up to simultaneous coordinate permutation (8 distinct B-bank matroid choices). For each such B we compute exact automorphism stabilizer and quotient all possible unit-free C relation spaces (allowing all CP8-relevant rank ≥3; smaller ranks already blind). In ordered presentation gauges this is 48,246 charts and 9,482,780 legal stationary atoms, with 102 obstructing. These counts can contain equivalent unordered tensor presentations when both other banks are nonregular, and do not claim a unique CP decomposition. Independent Burnside with the exact eight-element stabilizers confirms all chart counts; the high-margin subset independently reproduces all 2,961 charts and 101 objections, plus one lower-margin positive case in the full census.

Numerical optimization was used to discover short candidates, not to justify any lower bound. The exact coordinate replays and checked Boolean certificates are independent of its reported tolerances.

Files: `recursive-poison/zero_packet_best_sub28_verified.json`, `zero_packet_cp8_intrinsic_verified.json`, `zero_packet_cp8_{short_witness_replay,intrinsic_replay}.py`, and `zero_packet_sub28_{chart23,induced_chart23}_cap26` CNF/log/gzipped DRAT. The broader classification uses `zero_packet_exact_rank8_full_bank.cpp` (run `3 dump`) and `zero_packet_exact_rank8_full_bank_burnside.py`. This is a fixed-residue zero-tape obstruction, not an ordinary matrix multiplication rank or exponent improvement.
