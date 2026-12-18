# E08. Stable orbit templates in four sizes of the user's five-cut family

This is a read-only pattern extraction from existing exact rational algorithms. It is not yet a proof of an infinite family or of a new rank upper bound. New archives and the extraction code are in this branch only.

For the four formats `(2d−5,2d,2d)` at d=13,14,15,16, the active paired-vertex group has m=d−6 ordinary vertices. Each exact weighted multiset admits 1,367 orbit representatives. The orbit inventory is identical as a symbolic polynomial:

| Orbit pattern | Representatives | Expanded cost per representative |
|---|---:|---:|
| Fixed | 828 | 1 |
| One distinguished ordinary label | 467 | m |
| Two distinct ordinary labels | 68 | m(m−1) |
| Three distinct ordinary labels, cyclic stabilizer | 2 | m(m−1)(m−2)/3 |
| Three distinct ordinary labels, no internal stabilizer | 2 | m(m−1)(m−2) |

In particular the polynomial `828+467m+68m(m−1)+(8/3)m(m−1)(m−2)` yields exactly 7513, 9268, 11271 and 13538 for these four **verified** sizes. Extrapolation beyond them requires a constructive proof, not merely the polynomial match.

The extraction canonicalizes each rank-one orbit by identifying interchangeable bulk vertices via exact preserving transpositions, and treating the at most three remaining ordinary labels as ordered placeholders, minimized over their permutations. Fixed coordinates use their fixed-order index. An entry involving two bulk vertices records whether their underlying labels are equal; all concrete entries in the same symbolic fibre must agree and the code checks the full expected fibre size. The first nonzero symbolic factor entry is normalized to one, moving its coefficient into the rational term weight. This gives a dimension-independent support encoding as well as comparable rational factor coefficients.

All four have **exactly the same 1,364 symbolic support masks**. 1,363 occur uniquely in each size; one occurs four times. In the matched unique masks, 712 complete normalized factor triples are constant across the four sizes, and 931 normalized weights are constant. The remaining factors are generally rational functions rather than affine in d; orbit support stability does not license scalar interpolation without verification.

`python3 -B parametric_orbit_probe.py` rebuilds the two smaller selected archives if necessary and prints the inventory. It verifies the weighted orbit expansion and changes no input files. The next step is to transfer the five exact cuts by orbit labels and the last dependencies by the corresponding invariant relation spaces. Any new dimension must pass a full exact check; none is asserted here.
