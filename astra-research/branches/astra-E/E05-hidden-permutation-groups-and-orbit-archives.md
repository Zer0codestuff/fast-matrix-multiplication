# E05. Hidden sign groups in the user's schemes, and exact orbit archives

E04 ruled out effective **coordinate** signs in the stored bases. It did not rule out signs after a rational basis change. Here one can exhibit substantial hidden sign groups directly from exact weighted symmetries of several of the user's strongest rectangular schemes. The orbit structure also compresses exact factor certificates. **The number of bilinear products does not change**, and no new rank record is claimed.

## Hidden reflections via paired vertex permutations

The recipes identify original square coordinates retained in each of the three rectangular roles. For the even source of size 2d, test the simultaneous swap of paired vertices i,j in both halves, exchanging coordinates i↔j and i+d↔j+d in every role where they survive. A candidate is rejected if the cut pattern does not preserve the relevant coordinates. For the rest, permute all index labels of every factor and compare the entire **weighted** multiset exactly: primitive integer factors are normalized with the first nonzero coefficient positive, moving any normalization sign and gcd to the rational scalar weight. Passing transpositions supply symmetric groups on their connected components. Transpositions internal to a verified connected component need not be explicitly rerun because they are generated along paths.

| Format | Products | Verified paired-vertex symmetric group | Hidden independent sign involutions |
|---|---:|---|---:|
| 13×14×14 | 1,537 | S3 | 1 |
| 14×16×16 | 2,099 | S4 | 2 |
| 15×16×16 | 2,172 | S4 | 2 |
| 21×26×26 | 7,513 | S7 | 3 |
| 25×30×30 | 11,271 | S9 | 4 |
| 27×32×32 | 13,538 | S10 | 5 |

For each group take disjoint vertex transpositions. The commuting physical-coordinate swaps diagonalize together over Q by using coordinate sums and differences for every swapped pair in each index role. Hence these involutions really are nontrivial independent coordinate signs in a **different** rational basis, explaining why E04's diagonal-only audit does not detect them. This is a lower bound on each hidden sign subgroup, not its maximality among arbitrary role-base automorphisms. The raw candidate negative checks are only for paired vertex transpositions of this form.

## Exact storage and coefficient-orbit counts

A complete weighted term multiset can be stored as its distinct orbit representatives, rational weights, and the specified adjacent-transposition generator rule. It can be expanded independently from this archive (breadth-first on each orbit), and the checker compares the expanded exact weighted multiset to every original factor. The source order is not preserved, since the rank identity does not depend on term ordering.

| Format | Products | Orbit representatives | gzip source → orbit archive | Raw coefficient equations → coefficient orbits |
|---|---:|---:|---:|---:|
| 13×14×14 | 1,537 | 715 | 80,213 → 39,286 bytes | 6,492,304 → 1,553,952 |
| 25×30×30 | 11,271 | 1,367 | 787,421 → 130,102 bytes | 506,250,000 → 4,903,728 |
| 27×32×32 | 13,538 | 1,367 | 979,136 → 140,375 bytes | 764,411,904 → 4,903,728 |

Coefficient counts use exact Burnside arithmetic. If a simultaneous paired vertex permutation fixes (f) active vertices and each role has (q_i) fixed coordinates outside those vertices, its number of fixed six-index coefficients is `((q0+2f)(q1+2f)(q2+2f))²`. The number with each f is the exact derangement distribution (convolved if multiple components act independently). Thus, once weighted equivariance is verified, each coefficient orbit needs only one representative check. The table counts those checks; it does not yet assert an actual faster verifier benchmark.

Reproduce locally from this directory:

```sh
python3 -B paired_permutation_audit.py | cmp - paired-permutation-audit.json
python3 -B orbit_canonical_archive.py | cmp - orbit-canonical-archive.json
```

The original data under `fmm/schemes` remain untouched. Archives and metadata are local in this branch. No new unrestricted rank or asymptotic speed claim follows; the compression is of the exact certificate and the set of coefficient constraints.
