# Laurent source crop scout

This scout is separate from the exact 9x9 source search. It uses the native integral Smirnov rank-20 Laurent chart already verified locally, tensor-squared to 9x9 with 400 slots, and the independently built native Laurent 6x6 source with 140 slots. A count here is a Laurent leading-coefficient count, not the number of products for a finite exact ordinary formula.

The literal physical restrictions have these minima over all three choices of retained coordinate sets:

| Parent | Target | Minimum Laurent slots | Brent positions per checked grade |
|---|---:|---:|---:|
| 9 / 400 | 8 | 363 | 262,144 |
| 9 / 400 | 7 | 282 | 117,649 |
| 6 / 140 | 5 | 105 | 15,625 |
| 6 / 140 | 4 | 49 | 4,096 |

For each chosen minimizing tape the verifier expands every coefficient at every nonpositive grade, including zeros. All negative grades vanish and grade zero is the ordinary target. The original signed degree entries, including their mode orientations, are read from the pinned Mac files. No new bound beats the stated exact square targets or the existing Laurent source rates.

## Nonliteral relaxation

For the 9-to-8 crop one can also bound all physical closures without searching a palette of shears. Let u and v denote the one-dimensional kernel normals in the two physical index spaces incident to a factor. Restricting its coefficient matrix F to the complementary hyperplanes is zero only if F lies in `u tensor V + U tensor v`. For a rank-one F this means at least one of its two rays is the corresponding normal. For rank two, both normals must lie in the two respective 2-dimensional support planes. The latter is only a necessary condition, since a projective cross relation also has to hold. A rank larger than two cannot vanish. These tests are valid on each Laurent grade and every scalar evaluation of the factor; a Laurent factor dies only if all of them pass.

The relaxation uses all grade matrices and evaluations at 1, 2 and -1 after shifting by the smallest Laurent exponent. Incidence of a projective normal with finitely many 1- and 2-dimensional subspaces is described by a finite signature: a listed point, the unique common point of any two distinct planes when their intersection is nonzero, a generic point of one plane, or a point outside the list. This covers all physical normals, even after extending characteristic zero. The checker enumerates every signature triple and drops a split slot if any of its three factors passes that permissive test. Thus its strongest deletion count is an upper bound on actual deletions, not an actual oblique formula or a bound on arbitrary nonphysical linear encoders. The genuine projective cross relations can only remove putative deletions.

The relaxation is tight for this source. Across 659 × 507 × 246 incidence-signature triples, at most 37 of the 400 slots can vanish. Exactly four relaxed signature triples attain 37; the literal search already has four attaining masks. Thus 363 is the exact minimum **surviving slots** for all physical codimension-one Laurent restrictions of this pinned tensor-square, over every characteristic-zero extension. It is not a rank lower bound for the cropped Laurent tensor after recombination. Replay result: `oblique-relax-fast.log`.
