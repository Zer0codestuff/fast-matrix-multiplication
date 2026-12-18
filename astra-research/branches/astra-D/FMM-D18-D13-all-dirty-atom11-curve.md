# D18 — A non-flip rational curve on 11 nonintegral slots of the D13 algorithm

All indices are zero-based in the exact 313-product 7×7×9 D13 scheme,
uncompressed SHA-256 `d3aa17d4d64fe673094a25c7e9a36c9ad23eda995ba401f9f8dbccd7c10c0261`.
The analysis does not claim a new product or nonintegrality count.

## Global derivative with all 278 integral products held fixed

Use complete factor dimensions 49,63,63 and fix a nonzero first and second
factor coordinate on every moving term (two scalar gauges). Restrict only
the variables, not the 194,481 tensor equations, to the 35 dirty slots.
There are 6,055 columns. Sparse incidence of each derivative column is the
product of the two unchanged factor supports. 316 singleton rows peel
off 316 rank-one pivots. The remaining matrix has 5,739 columns split into
64 bipartite components. Verified modular rank is 6,052 at prime 65,521
including the peeled pivots; every component's sampled nullspace is
intersected with all remaining rows. All three kernel vectors reconstruct
over Q and satisfy the original exact full ambient derivative.
They are independent modulo 65,521; the rational nullity is exactly three.
Two span the two usual flips of slots 65/117 (common first factor).
The remaining direction involves slots
47,54,110,146,158,183,201,253,260,286,291. It changes both A and C in
six slots, with all B factors fixed, and is not an ordinary flip.
See `packet_313_sparse_jacobian_dirty_rank_result.json` and
`packet_313_sparse_jacobian_dirty_exact_result.json`.
This is a derivative statement with the 278 integral products fixed,
not a calculation of the entire 313-slot tangent space.

## Integration, exact contact search, and allowed denominators

The 11 slots form an atom of dimensions 6,7,6, each originally with
weight 1/3. In the compact fixed-B chart (parameter the increment of
term 47's first compact C coordinate), rank is 120/121. The same
120×120 invertible Jacobian pivot chart solves the 252 equations
coefficient by coefficient through order 20. The coefficient tails
are geometric, recovering rational factor coordinates with a single
possible pole, t=−2. Substitution then checks the identity for all
252 coefficients over Q(t), making the finite series order harmless.
The original atom is one third of the normalized 252-coefficient
tensor used to derive the system. The explicit recovered ambient factors
include that 1/3. See `packet_313_dirty_nonflip_family_result.json`.

Writing s=1+t/2, actual term coefficients are one third of integral
Laurent polynomials with degrees −1,0,1. A coefficient of term 47 is
s/3 and one of term 291 is 1/s. Consequently all terms are in
Z[1/3] exactly when s=±3^k. For each of the 11 terms, exhibit a
Laurent coefficient polynomial with a 3-unit at its lowest degree e−
and another with a 3-unit at its highest degree e+. All coefficients
have valuation at least zero after scaling by 3. Thus for k>0 the
denominator exponents are 1−k e−, and for k<0 they are 1−k e+.
Four e− are 0 and seven −1; three e+ are 0 and eight 1.
The only minimum-deficit points in this entire rational curve over
Z[1/3] are s=1 and s=−1 (t=0,−4), and all 11 terms remain dirty.
Every finite variable-to-variable and variable-to-exterior projective
contact occurs at the invalid pole t=−2; comparing constant factors
does not create new contacts. Factor products also have poles at
infinity; the Laurent grouping is a different operation.
See `packet_313_dirty_nonflip_contacts_result.json`.
The second integral-ring representative was materialized at t=−4,
SHA `2864c3b5ba5329253d644eb94b9de3a38b5adc12c1b786cc48c3440770b5f822`;
the full 194,481-equation exact check gives zero violations. Its
straightforward addition count is 9,197 versus 9,165, not an
improvement. See `FMM-D18-313-35-dirty-atom11-other-endpoint-verification.json`.

## Confluent limits

Grouping the divergent terms by their limiting A⊗C direction cancels
the leading Laurent coefficient *within each group*. At s=0 the groups
are [54,110,146,291] and [201,260,286]. At infinity they are
[47,54,183,201] and [158,253,286,291]. The finite parts of these
packets have an A/C star form: all coefficients vanish outside the
two leading row/column subspaces. For each group factor independently
the two B matrices adjoining the corner. Their off-corner ordinary
rank sums are 6,4 at zero and 6,6 at infinity; each is attained by
assigning the corner wholly to one side. This particular separate
rewriting raises the 11-term local count (to 14 or 15 respectively)
while preserving a simple-pole count of 11. It does not exclude
compressing across the two stars or with outside terms. See
`packet_313_dirty_nonflip_pole_packets_result.json`.
