# F249 — Five-lane F8 probe rank 29 remains open, with two candidate support orbits

F247/F248 give (29≤R_5≤30). Hypothetical 29-term supports require exactly 8 aggregate slice defects and total nonnegative triangle slack 4. Enumerating this seven-coordinate integer system exactly and reducing by field multiplication and Frobenius leaves **28 labelled profiles, in two orbits of sizes 21 and 7**. In the exponent ordering (1,2,4,3,6,7,5), canonical reps are:

| w triangle slack | s slice defects | r_a decoder multiplicities | orbit |
| --- | --- | --- | --- |
| 0,0,0,0,0,2,2 | 1,2,2,2,3,1,0 | 3,4,5,5,4,4,4 | 21 |
| 0,0,1,1,1,0,1 | 2,2,2,1,1,2,1 | 4,4,4,4,4,5,4 | 7 |

The first case has an exactly tight projective slice, so its active bank may be used as a single normalized Krylov-coordinate reference without discarding solutions. The second has no exactly tight slice, though three defects are one. These are necessary profile conditions, not feasibility findings.

A separate bounded adaptive search `f249-three-probe-scout/scout.cpp` generated valid grouped 30-product tapes by independent per-lane scalar transforms. For each of the 15 nonempty binary decoder dependencies it can add one common rank-one matrix to all selected decoder groups, preserving every physical coefficient. Rank updates are exact over F2, and temporary sums of group ranks up to 31 or 32 are allowed; every best tape is independently evaluated against the fixed field product. The saved run tested 149,899,049 candidate moves across 19,045 restarts (300,000 transitions), with best rank 30. This is a local randomized scout and **does not exclude 29**, nor does it test every aggregate rank-29 candidate. It is not a theorem about reachability or flip components. Nothing published.

A second, stronger plateau search `scout_stabilizer.cpp` also includes zero-rank-change moves and rank≤2 changes in the exact stabilizer of the sum of two decoder groups, updating their third Fano-line companion group by the same dyad pair. It verified 331,376,522 sampled updates (171,719,525 stabilizer evaluations, 377,989 plateau steps), across 3,284 restarts; best still 30. This too is explicitly nonexhaustive. The exact support-orbit reduction, not the scout's failure, is the useful proved part.
