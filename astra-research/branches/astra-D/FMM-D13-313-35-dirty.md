# D13 — A 313-product 7×7×9 decomposition with only 35 nonintegral products

A36 was 36 nonintegral products/44+1 total 3-adic deficit. An exact six-term
replacement gives **35 nonintegral products and 44 total deficit**, without
changing the rank 313. The 313 terms are over Z[1/3]. This is not an
integral rank-313 algorithm, not a rank decrease, and not an optimality
claim across all rational decompositions.

## Exact local identity

Use A36's primitive vectors and rational weights. At six positions
`[65,117,147,306,287,270]`, the old sum is
```
(A0 B0 C0)/9
+ [A0 B1 C1 + A1 B2 C1 + A2 B2 C2 + p Bp Cp + A5 B5 C5]/3,
```
where concatenation means a trilinear tensor product, and
```
p = −A0 − A1 + A2,
C5 = Cp − 2 C1 − C2,
a = (A1 + A0 − 2 A5)/3 ∈ Z^49 .
```
The three identities hold over the full ambient dimensions; in
particular the divisibility in a is literal componentwise divisibility
by 3, not just a local linear dependence mod 3. Put
(H=C1+C2+C5), (J=2C1+2C2+C5).
An exactly equal expression is
```
(A0 B0 C0)/9
+ [ A0 (B1−B2) C1 + A5 (B5−B2) C5 + p (Bp−B2) Cp
    + (A2−A5) B2 J ]/3
− a B2 H .
```
The only coefficient needing collection is that of B2. Multiplying it
by 3, the proposed value is
(-A0 C1-A5 C5-p Cp+(A2-A5)J-3aH).
Use (Cp=2C1+C2+C5), (p=A2-2A5-3a).
The resulting coefficients of (C1,C2,C5) are respectively
(A1,A2,0); this reproduces the old B2 slice.

Thus the six original pole orders (2,1,1,1,1,1) become
(2,1,1,1,1,0). The complete scheme has 278 factors products of weight
denominator 1, 26 of denominator 3, and 9 of denominator 9 after
primitive normalization. This passes 194,481 exact Brent coefficients
with zero defects and all 313 terms active. Naive add count 9,165, not
a timing comparison. The first six local changes were checked directly
as an exact difference touching 12,000 entries before the global check.

## Why this reaches beyond the earlier barriers

The fixed-packet D11 obstruction did not cover importing 287 and 270
simultaneously. The complete small packet crosses both full-span
contacts, using exact dependencies of new factor lines absent from the
earlier partition. The original four-term packet, and the five-term
packet formed by importing only 287, really are obstructed by Koszul
flattening. The formula above matches the first six-term Koszul
lower bound: 5 dirty, deficit 6.

For this D13 scheme separately, 35 disjoint invariant pair contractions
give the exact lower bound 35/44 under any **global three-index basis
change on this fixed decomposition**. No further global basis change
in this same orbit alone can help. Further rank-preserving changes of
the decomposition, such as the ones just used, remain possible.

## Reproduction

* `packet_6_reduce_exact.py`: checks the six-term identity and emits
  the new 313-product factors, with a small construction result JSON.
* `FMM-D13-313-35-dirty-scheme.json` is the canonical sparse factor file
  (SHA-256 `d3aa17d4d64fe673094a25c7e9a36c9ad23eda995ba401f9f8dbccd7c10c0261`);
  `FMM-D13-313-35-dirty-Paradigma.json` is the same dense factors.
* `audit_D13_313_exact.json`: independent full tensor verification.
* `gauge_D13_weighted_matching_result.json`: orbit lower bound.

## Next local boundary

The enlarged seven-term packet appends term 71. It drops overall to
pole order at most one (the two leading second-order residues cancel),
but its saturated 5×6×4 residue has B flattening rank six. Thus every
representation of that packet needs at least six nonintegral terms,
even with higher poles that cancel. Among representations with exactly
six nonintegral terms, deficit six is impossible: the residue B image
contains seven projective rank-one lines spanning only five of its six
dimensions, whereas six simple-pole summands would span all six.
Deficit seven would mean exactly one additional order-two pole, which
cannot cancel. D13's current seven-packet attains six dirty with deficit
eight. The proof does not compare the separate objective with seven
dirty and deficit seven.

The next exact span contact is on the B line of original term 10,
a matrix unit: in D13's primitive directions
\(B_{71}-B_{117}-B_{65}=e_{50}=-B_{10}\).
The pencil projected along this line has Koszul rank lower bound six,
but no rank-six return was found in a bounded two-flip search from its
given rank-seven decomposition. This is not a proof of unattainability.
The full transitive closure that naively allows all span contacts ends
in a single packet of 313, so the preceding invariant arguments
remain local; there is no contradiction with deeper inter-packet moves.

### Stronger B50 obstruction (not just bounded search)

The B50 quotient has rank exactly seven: it is at most seven from the
projected existing factors, and less than seven would contradict the
following exact commutator witness. Its 5×5 slices split simultaneously
into blocks of sizes 2 and 3. If the tensor had rank six, normalize
by a generic invertible slice over the rational function field in the
normalizing coefficients. For a hypothetical six-term decomposition,
all six third-factor normalizing coefficients are generically nonzero.
Absorb them to obtain a compression
\(M_i=A D_iB\), where \(D_i\) are diagonal 6×6 and \(AB=I_5\).
Completing the columns of B by a basis of ker A now realizes
\(M_i\) as the top-left 5×5 blocks of commuting 6×6 matrices.

Write the extra columns and rows as \((a_i,b_i)\), \((c_i^T,d_i^T)\)
in the 2+3 block partition. Vanishing cross-block commutators force
\(a_i d_j^T=a_j d_i^T\) and \(b_i c_j^T=b_j c_i^T\).
If both diagonal-block commutator families are nonzero, the paired vector
sequences are not identically zero. These equations identify two
common scalar sequences \(\alpha_i,\beta_i\) with
\(a_i=\alpha_i a,d_i=\alpha_i d,b_i=\beta_i b,c_i=\beta_i c\).
Consequently both block commutator families are proportional, as
functions of \((i,j)\), to the single scalar two-form
\(\alpha\wedge\beta\). The witness at the normalizing slice equal to
the sum of the four supplied slices (determinant 8/2187) is
`packet_7_B50_commuting_obstruction_result.json`: the entries (0,4)
in the first block and (2,3) in the other block, across commutators
(0,1) and (1,2), form a 2×2 minor equal to 9/32, so proportionality
already fails at this admissible specialization and hence generically.

A rank-seven representation of the original packet that explicitly
exposed B=e50 would project to a rank-six representation of this
quotient (one term is annihilated), which is impossible. The bare span
contact therefore cannot be activated by an arbitrary seven-term
refactorization confined to this packet. More extensive joint changes
or an additional temporary product are not excluded.
