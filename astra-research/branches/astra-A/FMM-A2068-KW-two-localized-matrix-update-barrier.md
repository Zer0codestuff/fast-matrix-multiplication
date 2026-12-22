# A2068 — Two localized rank-one coefficient updates still cannot shorten the new chart over F2

Use the A2067 slice-mode grouping and packet separation. Over F2, apply
two simultaneous coefficient relations c,d on those fixed slice rays,
adding c_g Z_p + d_g Z_q to matrix bank g. Assume Z_p and Z_q are
nonzero rank-one matrices contained in the intrinsic paired marginals
of two given packets p and q, respectively. Then this family cannot
lower the product count of the A2031 strict153 chart. This extends
A2067 in a different way: two independent coefficient relations are
allowed, but both update matrices must be rank-one and individually
localized in physical packets.

If p=q, all correction matrices lie in the same packet marginals.
Outside p, disjointness of both marginals means the locally computed
matrix ranks increase by exactly the rank of the local correction.
The p correction tensor equals the negative of all exterior
corrections, so those exterior rank charges pay its full tensor rank
and therefore pay any savings inside p by subadditivity.

Assume p≠q. In packet p, each q-update adds one to the matrix's rank
by disjointness, separately from any own p-update. The sum of rank
changes from the own update alone can save at most one, since its
total correction tensor is a slice-mode vector times the rank-one
matrix Z_p. It saves nothing if that coefficient vector is zero.
The symmetric facts hold in packet q. In any other packet, an update
using exactly one coefficient costs one. An update using both can
never decrease matrix rank: Z_p+Z_q has rank two, its column-space
overlap with the third packet has dimension at most one (otherwise
that packet would contain the full two-dimensional space including
the p and q lines), and the row-space overlap is likewise at most
one. Apply the Sylvester estimate from A2067.

## Any possible gain would stay inside a certified rank-tight fusion

If the exterior cost is zero, every exterior changed slice has both
coefficients 1. Its contribution to the two coefficient relations
is therefore the same. In the p and q packets, adding the two
relations gives zero because all exterior contributions cancel.
Intrinsic slice marginals of p and q are disjoint, so this equality
holds separately in each. Any nonzero own contribution in p must
then be matched by at least one q-coefficient inside p, whose
rank cost pays the possible single-product saving there. Likewise in q.

Therefore a global saving requires positive exterior cost. There are
at most two units of own-update savings in p and q in total. To gain
anything, both must save one, there can be no cross-coefficients in
either packet, and the exterior cost must be exactly one.
In this situation the unique positively charged exterior slice must
have exactly one coefficient, not both. Otherwise summing the relations
again gives zero independently in each original packet, precluding
the own savings. Its slice line thus lies in the sum of the p and q
slice marginals (sum of the two nonzero own contributions).

All zero-cost changed exterior slices use both coefficients. By the
same rank estimate, zero cost forces nonzero intersections with both
opposite marginal sums of p and q. Consequently the maximal
pair-packet span-fusion closure of p,q contains every changed exterior
packet: the single positively charged one by the slice mode, all the
zero-cost ones by either opposite mode. Every change is inside that
closure. A2061 proves over F2 that its physical subtensor already has
rank equal to the original product count, for every starting pair of
packets. No updated representation inside it can have smaller total
matrix-rank cost. The putative saving is impossible.

Thus the fixed-slice two-relation approach must use update matrices
not individually localized rank-one matrices (or a genuinely new
slice-ray dictionary) to threaten this chart. This proposition is
binary and specialized to the certified A2031 fusion shell; it is
not a bound on arbitrary two-plus operations or on rank of 6³.
