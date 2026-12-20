# Active core rank 14 in odd characteristic; rational helper radius three

This is a local statement about the stated fourteen native terms of A675.
It is not a rank lower bound for the full multiplication tensor.
GF(2) has a separate exact certificate A787/A789. GF(3) also has an
independent atlas-free rank certificate A842. Arbitrary characteristic-two
extensions are not covered by the odd-characteristic proof.

## Seven-plus-seven exact lower bound (A849)

Take the integer coordinate projection identified by the three pivot
coordinate lists of the fourteen factors. On the compact (11,9,8)
tensor, the scalar coefficient matrix formed by the four displayed
inner contractions and seven displayed rank-one contractions has
determinant −4. Thus in every field of characteristic different from
2, it is a basis. Its dual basis realizes the tensor as a four-output
inner tensor plus seven explicitly rank-one outer terms. All outer
terms have nonzero W factors in those fields; their primitive-coordinate
content is either 1 or 2. Their V factors are independent with a
7-minor equal to 1. In particular the outer tensor has flattening
rank 7 upon quotienting U by the four inner output directions.

In any decomposition, choose seven paid terms whose U projections
are independent in that quotient, then quotient by their full U
directions. This loses at least seven paid terms and embeds the four
original inner output directions. The original seven outer terms may
still have nonzero U factors afterwards, but six of their V factors
are in a modal subspace complementary to the three-dimensional
inner V space (combined 9-determinant 1). Project V to kill them,
preserving all inner V. Project W by the line of the remaining outer
W factor (content 1). This kills the seventh outer term. The inner
tensor had full W flattening rank 8, witnessed by an 8-minor equal
to 4; quotienting W by a line leaves rank 7. Hence an arbitrary
original decomposition needs at least 7+7=14 terms. The given
fourteen terms prove equality. This argument is purely in the
specified field and does not rely on any limiting decomposition.

Discovery: the rational low-rank contraction locus computed in
A845/A846 has a particular four-dimensional rank-at-most-three
compression component complementary to the seven rank-one lines.
Its matrices have three-dimensional aggregate column span and
full eight-dimensional aggregate row span. However A849's compact
determinants and explicit list of vectors suffice to verify the
lower bound; exhaustive locus classification is not a hypothesis
of the rank proof.

## Helpers in characteristic zero (A850/A851, A854/A855)

The active packet modal dimensions are (11,9,8) in both Q and F2.
The native paired dyads on each axis are independent over Q because
they are independent mod 2. Batch and single-term substitution
therefore apply in Q with exact rational projected factors.

All 299 single helpers and 44,551 pairs are peelable over Q.
For triples, if at least two of the three quotient factor lists
are independent mod 2, those lists are independent over Q since
the old packet has identical modal dimensions. Every helper is
then peelable over Q in both modes. A850 scans all 4,410,549
triples, finding 3587 with at least two binary-dependent modes.
A851's exact rational arithmetic peels 3584 of those, leaving
[113,172,180], [113,178,187], [170,181,188].

For each of those triples, sacrifice two terms on a modal quotient
of rank two. If the combined tensor had at most sixteen terms,
the resulting tensor would have at most fourteen, and a split
ground projection maps it to the original rank-fourteen packet.
It follows that any such projected representation is a minimal
fourteen-term one. A854 gives explicit rational retraction and
functional certificates forcing a constant rank-one paired
dyad in a minimal fourteen-term paired span. Such a dyad a⊗b
could be in that span iff adjoining it on an extra free-axis
line leaves rank at most fourteen, equivalently iff at least
one old-axis rank-one shift a⊗b⊗z has rank at most thirteen.
Necessity eliminates a term by quotient on the extra line;
sufficiency puts that term back.

A854 excludes every shift on fixed contacts of [113,178,187]
and [170,181,188]. It uses the seven-plus-seven certificate:
the projected outer flattening survives the rank-one update
if the contact dyad is outside its original paired span or
has zero rank-one determinant update along the only possible
outer row. The original outer paired span has exactly its seven
rank-one lines, since both V and W outer factor lists are
independent. After projecting away seven outer outputs, an
inner shift is either killed by the original V/W retraction
or cannot lower the surviving full flattening: its rank-one
paired direction lies outside the flattening's image. If the
outer flattening can drop at all, it drops at only the one
explicit candidate scalar shift obtained from the rank-one
determinant formula.

For [113,172,180], precisely one indicated shift required a
separate test by this argument. A855 checks it in exact Q:
five outer native line directions are unchanged, so sacrifice
five terms along their U quotient, then kill the associated V
factors. The residual tensor has dimensions 5×4×8 and W
flattening rank 8. Its last V column is nonzero only at one U
row. Any rank-one matrix contraction with nonzero last column
must vanish on the other four U rows, but those four row blocks
already give a full rank-8 W constraint. Thus no rank-one
contraction can have that nonzero last column. A length-eight
decomposition would require its eight paired rank-one matrices
to span the whole contraction space, impossible. The residual
rank is at least 9, so the exceptional shift also has rank
at least 5+9=14. The contact is excluded over all rational
shifts; this is not a finite residue check.

Consequently each rational packet with up to three extra native
helpers has exact rank 14+|H|. The 312 target remains open.
