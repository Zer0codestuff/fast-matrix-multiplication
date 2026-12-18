# D19 — Full D13 tangent space and a 313-product, 35-dirty, deficit-43 algorithm

**New exact representative:** `FMM-D19-local-561-at--32.json`,
7×7×9 over Z[1/3], 313 active terms, coefficients checked exactly on
all 194,481 Brent positions, no violations. Of the 313 terms, 278
are integral, 27 have denominator 3, 8 have denominator 9 after
primitive factor normalization. The total deficit is 43 instead of D13's 44.
The straightforward addition count drops from 9,165 to 9,155.
SHA-256 `6b44aabebd28e11df4c7c8e3f146275b8ce66f3414a6f1ce9d3aa9a8bd459953`.
Neither product count nor nonintegral-term count is lowered.

## The exact characteristic-zero tangent dimension

Disregarding two scalar gauges on each term, the full Jacobian has
54,149 columns. In F_65521, 163 singleton pivots, 1,259 weighted
two-variable pivots and 52,095 sparse Markowitz pivots eliminate all nonzero
rows, proving rank 53,517. Identical free coordinates were verified
at primes 65,519 and 65,497. Reverse substitution gives the same
free-coordinate basis over each field. Each of the 632 tangent vectors
is lifted by CRT and rational reconstruction, then replayed *as a rational
identity*, using integer denominators and exact GMP/128-bit contraction.
They are independent by their free-coordinate identity submatrix. Thus
the characteristic-zero rank is exactly 53,517 and its nullity is
exactly 632, not just a finite-field approximation.

Projection of this exact tangent space to the coordinates of the
35 nonintegral terms has dimension 210: its clean-only kernel has
dimension 422. The clean-only Jacobian ranks 47,672 of 48,094 modulo
each of the three primes, and all 422 reconstructed rational kernel
vectors independently replay exactly and have no coordinate in a
dirty slot (`packet_313_clean_exact_replay_result.txt`).
The 94 ordinary flip directions, 176 nontrivial shared-index gauge
directions, and four previously integrated local curves give a
187-dimensional projection. Of the 274 exact independent structural
directions, 86 pure-clean flips and one T18 curve vanish identically
on all dirty slots, and the 187 remaining projected directions
are independent modulo 65,521. The dirty projection quotient
therefore contains 23 new independent directions, not necessarily
independently integrable or capable of changing the number of dirty
terms. `packet_313_full_tangent_analyze_result.json` includes the
index and support of each selected vector.

## Atom 561

The five-slot packet [3,96,207,278,283] has compact dimensions 4,4,3.
Originally four terms have weight 1/9 and slot 207 is integral. Global
tangent direction 561 is supported exactly in these five slots. Its
local two-gauge Jacobian rank is 44/45. Exact Taylor iterations give a
rational family of rank-one factors; recovering its coefficients via
Padé is only a way to guess the formula. All 48 compact tensor
coefficients are verified identically over Q(t), then extended through
the exact rational compact embeddings to replace the five ambient
products. No other term changes.

Set s=1−t/4. The coefficients include s/9 and 1/s, so the exact
admissible rational ring parameters are s=±3^k. For all terms, 9s times
a factor-product coefficient lies in Z[s] of degree at most two.
The literal coefficient monomials certify the five exact exponent
formulas
[
  max(2,2-k),quadmax(2,k),quadmax(0,k-1),quad
  max(2,k,2-k),quadmax(0,2-k)
]
in the order of the five slot indices. Hence the minimum local number of
dirty terms is four, and the minimum local deficit is seven for k=1,2.
All four specializing witnesses t=−8,16,−32,40 replay exactly over the
full tensor. At the two k=2 points the formerly dirty term 283 becomes
integral, but 207 acquires a simple pole. The lowest straightforward
addition count among the four is 9,155 at t=−32. Independent disjoint
cycle contractions give an exact 35/43 lower bound in the fixed global
basis-change orbits of t=−32 and t=−8; they do not prove global optimality.
The four endpoints have exactly the same 15 admissible external
shared-leg Smith contacts as D13 (same indexed contacts).

## Additional curves and small scoped obstructions

Global vectors 351, 283, 591 and 575 also integrate rationally and
verify every compact coefficient identically. Vectors 351 and 283
change only existing dirty slot 10, with respectively 13/17 additional
integral slots; their isolated packet cannot become all integral because
its sum is itself nonintegral. Their tested ring points do not improve
the current defect. Vectors 591 and 575 have disjoint support from 561,
but their tested isolated curves do not improve their own defect.

For atom 561 itself, 9 times its tensor is rank one modulo 3. A proposed
five-term factorization with one quadratic pole, two simple poles and
two integral products fails the full modulus-27 carry: 21 high first
lifts, 36 simple residue decompositions, zero clean two-product
quotient realizations. Two quadratic poles, one simple pole and two
integral products also fail: all 91 exact residue splittings of the
leading rank-one tensor, 36 viable simple residues, 2,430 second
layers, zero clean realizations. These exclude only the stated pole
profiles in this atom, not all options with three dirty products.

Key files: `packet_313_full_tangent_exact_replay3_result.txt`,
`packet_313_full_tangent_65521.free`, `packet_313_full_tangent_local_561_rational_result.json`,
`packet_313_full_tangent_local_561_exact_profiles_result.json`,
`gauge_D19_t_minus_32_weighted_matching_result.json`, and the two
`packet_561_profile*mod27_result.json` files.
