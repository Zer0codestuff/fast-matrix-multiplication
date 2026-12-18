# D20 — Independent lower bound 16 for the DPS201 fixed-32 binary residual

The object is the 512-coefficient 8×8×8 tensor over F2 obtained after
fixing the specified 32 DPS201 products. This bound does not apply to
general 4×4 multiplication or show that the residual's rank exceeds 16.

## Coverage and reduction

The seven nonzero forms 4,49,53,83,87,98,102 constitute an invertible
3-plane. Any factor contributes zero or four incidences across that
plane. For rank at most 15 some slice therefore has exactly eight
active terms (otherwise at least 63 incidences instead of at most 60).
All 192 supplied automorphisms were verified directly against the
512 entries. Their dual action puts the seven forms into the orbits
of 4 and 7 (sizes 4 and 48). An explicit verified map also transports
the separate canonical residual to/from DPS201.

Normalize the light slice to I. The eight active A/B factors are dual
bases, so their pair matrices span an eight-dimensional conjugated
diagonal algebra D. Write W for the eight-dimensional matrix pencil
and H=D+W. The light identity gives dim H≤15. If dim H=15, the seven
inactive dyads are independent modulo D and seven nonlight quotient
forms separate them. Their D parts are pairwise commuting idempotents,
each obtained from its pencil matrix by adding one nonzero rank-one
matrix. The seven forms plus the light form are independent. Changing
a representative q by q+light toggles its diagonal idempotent by I
and cannot affect commutation. The independent graph checker rebuilds
nodes without consulting the claimed distances, recomputes commuting
edges and excludes seven independent directions. Counts: for light 4,
24 directions, 16,560 nodes, 106,320 edges; for light 7, 36 directions,
9,794 nodes, 14,248 edges.

## H≤14, independent rank-15-specific replays

One has dim(D∩W)≤3: exactly four three-dimensional idempotent spaces
occur for light 4, none for light 7, and neither has dimension four.
For H=13, compute the joint eigenspaces of each of the four spaces
(two dimensions each in four blocks) and enumerate their 3^4 unordered
bases per space. All 324 recomputed diagonal octads equal the supplied
octads. For every octad the zero-syndrome rank-one matrices span D
(rank eight), and each individual nonzero syndrome contributes at
most two further dimensions. Seven inactive matrices have syndrome
span dimension at most two relative to H. Thus for q=2 the available
rank is at most 8+3·2=14 instead of the required 15. For q=1 it is
at most 10 instead of 14, and q=0 is also excluded.

For H=14 choose a nonscalar projector in D∩W modulo I. The stabilizers
reduce to representatives 4:{1,10,25} and 7:{8,9,10,26,160}. Independently
rebuild each normalized pair of four-dimensional eigenspaces, the pencil
and all projected rank-one pairs. The diagonal block entries of each
candidate are reconstructed by enumerating exactly its rank-one lifts.
For light 4 reps 1,25, the off-block pencil has dimension five with no
nonzero rank-one ray in its zero-syndrome bucket; projected rank below
seven is impossible. At projected rank seven exactly four spans survive
per representative, with 32 bases and 32 diagonal lifts per representative
(an inactive set of seven gives unique coefficients). None yields commuting
idempotents. For light 7 reps 8 and 26, the off-block pencil has
dimension six with six canonical rays, all both-block-nonzero and with
unique lifts. At projected rank six, all six rays are necessary; the one
remaining dyad is either a harmless duplicate or pure in a single block,
while both blocks require a correction. At projected rank seven, since
there is no kernel in seven terms, at least four of the canonical rays
are missing, verified by requiring idempotence on forms supported by
retained rays. This requires at least five distinct rays in the one added
syndrome. Exactly 16 spans/bases and 256 diagonal lifts per representative
survive that restriction; none passes. All remaining projector orbits
are excluded by the rank of the zero bucket plus any one nonzero bucket.

Artifacts: `audit_F_rank15_input_coverage_result.json`,
`audit_F_rank15_idempotent_independent.log`,
`audit_F_rank15_octad13.log`, `audit_F_rank15_offblock_independent_result.json`;
the corresponding local Python/C++ sources reproduce the independent tests.
