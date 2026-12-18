# E06–E07. Exact independent verification by coefficient orbits (including compressed input)

These verification tools exploit the hidden rational paired-permutation groups of E05. They do **not** change any scheme's product count and make no unrestricted speed or rank claim.

## E06, coefficient representatives from the original scheme

`verify_orbit.cpp` first certifies the complete weighted multiset under every adjacent transposition generator with canonical rational weights and primitive factor signs. Only after that, it verifies one canonical coefficient per orbit, using restricted-growth labels on the six matrix indices. Canonicality means that the first occurrence of an as-yet unused label in each symmetric group must introduce the smallest available label. Every coefficient tuple maps to exactly one such representative, and the multiplication tensor is invariant under the same generators. Thus zero residual on all checked representatives proves the full identity. It reuses the bounded-width exact FMMQ1 parser from the user's verifier, without altering that source.

`orbit-verification-run.json` records exact agreement with a separate full coefficient run. The two large cases each check 4,903,728 representatives instead of 506,250,000 and 764,411,904 coefficients respectively. A corrupted non-equivariant term is rejected before quotienting and a corrupted fixed-orbit term that preserves equivariance is rejected at the coefficient step. Wall time on a single Mac run included symmetry-check overhead and was **not consistently faster** than the full verifier; the result here is the exact reduction in coefficient constraints, not a performance assertion.

## E07, summed coefficients directly from compressed term representatives

One need not expand the term orbits, nor even enumerate coefficient orbits disjoint from all supports. For an orbit of terms O, pick representative t. For a coefficient orbit C, the total value across C contributed by the entire term orbit is exactly

    |O| · Σ_(c∈C) t_c.

The reason is that each permutation sending t to a term of O permutes C. Over Q an invariant tensor is determined by these orbit sums: it has constant coefficients on each orbit, and |C| is nonzero. The verifier therefore iterates only actual sparse support triples of each stored representative, canonicalizes their coefficient tuples, multiplies by |O|, and subtracts the target's orbit sums. Coefficient orbits never reached on either side need no work. All accumulation is guarded with an exact conservative L1 bound.

The compressed verifier **also computes the claimed orbit sizes**, rather than assuming them. For a representative, unused vertex labels may permute arbitrarily. Among used labels, call two twins when their transposition preserves its canonical weighted term. This is an equivalence relation because a chain of preserving transpositions generates every swap inside its component. Any term automorphism permutes twin classes of equal size, conjugating preserving transpositions. Hence its stabilizer order is the number of permitted permutations of equal-sized twin classes times the product of their internal factorials. Enumerate the quotient by testing one concrete bijection per such class permutation; within-class permutations already preserve the term. The orbit size is the product of falling factorials for allocating its used labels divided by this restricted stabilizer. This includes terms whose factors refer to *all* ordinary vertices; most are twins, so their stabilizer need not be enumerated as an m! group. Duplicate input representatives would simply count multiple times in the asserted identity/rank, but the separately generated E05 archives already certify disjointness and equality with the originals.

| Format | Stored term representatives | Expanded products | Sparse coefficient orbits actually touched | Full coefficient count certified |
|---|---:|---:|---:|---:|
| 13×14×14 | 715 | 1,537 | 355,140 | 6,492,304 |
| 25×30×30 | 1,367 | 11,271 | 819,510 | 506,250,000 |
| 27×32×32 | 1,367 | 13,538 | 819,510 | 764,411,904 |

All three compressed checks passed; the last case certifies ~933× more coefficient positions than sparse orbit records touched. This ratio is not a wall-clock speedup, since many support triples may contribute to a single record. Independent negative controls reject an incorrect claimed multiplicity and a wrong weight. No full input expansion is performed by E07 itself.

## Reproduction

```sh
c++ -std=c++20 -O3 verify_orbit.cpp -lz -o verify_orbit
c++ -std=c++20 -O3 verify_full_wrapper.cpp -lz -o verify_full_wrapper
python3 -B run_orbit_verify.py
c++ -std=c++20 -O3 verify_orbit_sums.cpp -lz -o verify_orbit_sums
python3 -B run_orbit_sums.py
```

The files `orbit-verification-run.json` and `orbit-sum-verification.json` record one timed run. Timings naturally vary. E06 reads the untouched source archives; E07 reads only the local compressed orbits and metadata derived from them. Both modes are separate from E05's proof of archival equivalence. No files outside the branch were written or published.
