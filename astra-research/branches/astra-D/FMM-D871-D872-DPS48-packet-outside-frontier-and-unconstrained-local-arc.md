# D871–D872 — What a rank-23 packet repair must do outside the 36-space, and the unrestricted local chart

These statements refer only to the 24-moving-product DPS48 packet of D862, at the original 48-product tape. This is not a rank-47 lower bound for full matrix multiplication.

## Exterior numerical constraints that do not assume projective W matches

Let (f) and (e) be the number of UV dyads inside and outside the 36-dimensional paired space L in a hypothetical exact packet decomposition of length at most 23, and let (q) be the dimension of the span of the exterior dyads after projection to the quotient by L. D868 already excludes (e=0). Project the identity to this UV quotient; since the target tensors all have their paired side in L, the projected exterior paired factors times their exterior W coefficient rows sum to zero. Consequently the span of the exterior W factors has dimension at most (e-q). On the other hand each inside rank-one dyad can cover at most a single D868 label; at least (24-fge e+1) labels are uncovered by inside dyads. Extend each exact D868 linear gate arbitrarily to the full paired matrix space and apply it to the packet identity: for each uncovered label its original W factor is in the span of the exterior W factors. Therefore the W-space of dimension at most (e-q) must hold at least (e+1) of the native 24 W rays.

The exact maximum numbers of these rays in dimensions (1,2,3,4,5,6) are respectively (1,3,4,6,7,10). The replay checks every independent d-subset of the native W vectors mod 1009 (extension to a basis of a rank-d span shows this covers all possibilities), computes membership of every ray in each resulting rowspace, and verifies a maximizing example in characteristic zero for each. A char-zero dependent subset cannot become higher-rank modulo the prime, so the mod occupancies are valid upper bounds over the complex numbers, not just empirical lower bounds. For example:
- Every hypothetical rank-23 repair uses at least five exterior terms.
- If it uses exactly five, then (q=1), exactly 18 distinct labels must be covered by inside terms, the missing set has six labels of W-rank exactly 4, and the exterior W directions span exactly that 4-plane.
- If (qge2) it needs at least eight exterior terms; if (qge3), at least nine. These follow from the same dimension rule and the verified occupancy values, not from assumptions about number of distinct exterior W rays.

The quotient here is against **L**, not against the original 24-dimensional native span used in D865. Do not mix the two scopes.

## All nearby arbitrary 24-decompositions of the packet, without the 36-space assumption

Let all 1,152 entries of all three factor legs for the 24 products vary freely. The exact Brent equations have 4,096 tensor-coefficient rows. At the original packet their Jacobian rank is 1,103: remove one nonzero entry coordinate in each of the U- and V-factors of each term to fix its two reciprocal scale gauges. The exact derivative has a 1,103-rank modular minor on the remaining 1,104 coordinates. The 48 term scale derivatives and the known exact non-gauge rational 24-slot arc give the matching 49-dimensional tangent, verified by the exact linearized equations and a modular independence test. The removed coordinate pivots are legitimate local gauge coordinates, both per-term factors being nonzero.

Use a scalar coordinate with nonzero arc derivative as a local parameter, and solve an exact 1,103-row subsystem with a nonsingular derivative in the other 1,103 gauge-fixed variables. By the analytic implicit function theorem, the unique local solution to that subsystem coincides with the known rational arc for each such parameter, which solves every Brent equation. Thus all nearby complex or real 24-term decompositions of this **packet**, even allowing the W factors to vary and the UV pairs to leave L, are still the known arc up to per-term scale and slot ordering. This is only near the original displayed decomposition; remote components outside L and rank-23 repairs are not excluded.

Exact replays: verify-D871-DPS48-wide-space-exterior-occupancy.json (483686e2...) and verify-D872-DPS48-packet-unrestricted-local.json (688f7c75...). The separate D873 study concerns the whole tape with all 48 factors varying and does not inherit this 24-packet local dimension.
