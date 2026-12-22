# A2021 — All 8,385 prescribed KW/A1538 two-helper packets have binary rank 25

Fix the aligned common-complement subtotal of A2000. It has 23 terms in
either of the two exact 153-product representations, leaving the same 130
literal exterior products. Over F2, the subtotal has rank 23, every augment
by one exterior product has rank 24, and every augment by two distinct
exterior products has rank 25. This only rules out shortening these
prescribed subtotals by an F2 decomposition (or entrywise 2-integral
rational decomposition). It is neither a global 6³ lower bound nor a
blanket exclusion of local refactors of other support.

## Coverage

A2002 gives unit-functional, unit-minor rank 23 in either chart. A2020
proves all 130 one-helper packets: 122 immediate two-coloops, six exact
binary degree-2 Koszul witnesses (rank 38, single-atom rank 6) after
physical pins, and two 8×8×7 residuals with exact paired-span rank 11. The
latter core profiles already have multiple independent direct replays in
A2019 for related two-helper packets.

A2017 reduces all 8,385 two-helper supports without any rational
specialization claim: 8,325 immediately charge one helper independently
of the other and of the 23 old products, leaving one of the rank-24
packets just proved. The remaining 60 are physical (not actual choice
of arithmetic chart). Eight are closed by A2016 using a validated
binary two-coloop walk plus an excess-two paired-span obstruction.
A2018 proves all other 52 by binary pinning to smaller tensors, exact
Koszul flattenings and the same sparse paired-span sieve. In just one
support [54,57], the last bound requires also cutting a direction from
an actual rank-one slice: in the old chart after ten physical pins,
read A-functional 6 (binary bits), and quotient C by the line with bits
96. The resulting exact compact tensor has rank at least 14, proving
15 before this final cut and 25 for the original support. (The
eleven-dimensional B slice space after the extra cut has one
shortlisted quotient plane, with no spanning rank-one dictionary.)

A2019 replicates all 8,325 immediate closures and the full physical
pin walks on the 60 nontrivial supports by independent FLINT F2
marginal ranks, recreates the Koszul matrices via a different
orientation/implementation, and checks all sparse profiles of those
60 with independent direct enumeration of the complete rank-one
paired ambient spaces (23 unique concrete runs, each with a reversed
elimination chart, no assumed equivalence of distinct inputs).

## Sparse computation

For an n-dimensional binary slice space W, with native dyad span N,
compute D_f in W/N for each productive quotient ray f as the span of
differences of dyads with that image. Same-coset differences modulo
N are captured by exactly the projective rank-two W slices and their
three unordered binary column-basis splittings. Enumerating all
2^n coordinates of W suffices before a tiny quotient-ray sieve; no
need to enumerate ambient dyads unless replaying independently.
A two-dimensional binary quotient has at most three occupied rays,
so a rank-one-generated lift of dimension n+2 needs total difference
dimension at least n-dim N-1. In every compiled negative excess-two
check no individual productive flag can reach that threshold, hence
every eligible plane appears in the list of spans of pairs of
productive flags. For shortlisted planes the certificate evaluates
all actual rank-one dyads in the handful of affine cosets. Every
excess-one case is covered by the same rank bound for each ray.

Use final A2016 JSON; the earlier file labeled
`incomplete-two-splits-pilot` is superseded and is not proof.
