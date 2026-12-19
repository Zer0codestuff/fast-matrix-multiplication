# D61: price-independent exact grouped p7 frontier, rational optima attained unimodularly

Fix the public Perminov 2×4×7/r46 outer and its 23 common-A pairs. Keep the two A-axis block sizes uniform separately. For a fixed number r of large missing-axis blocks and only two widths `w_small <= w_large`, a group cost has one of three values. Describe its histogram by `(x,z)`, number of pairs where both effective terms are large and both effective terms are small. Score `23*C_mixed + x*(C_large-C_mixed) - z*(C_mixed-C_small)`. For all monotone prices the dominating partial order is smaller x, larger z.

For cutoff r, a killed incoming or outgoing term footprint must lie in a space of dimension ≤7−r. Enumerate all row-span joins of literal footprints within that dimension independently on each side. Its annihilator gives the allowed r-prefix dual/primal carrier. Every gauge's killed mask arises from a pair of these carriers; conversely a carrier pair is feasible iff its exact restricted pairing rank is ≥r (construct dual paired bases and complement). A gauge may kill additional terms, which can only dominate the original mask pair. For integral attainability use saturated lattice annihilators and unit Smith diagonal criterion; rational feasibility alone never treated as integral. A compiled integer bit-count stage enumerates all `left × right` mask pairs and returns only price-independently outside the already feasible unimodular one-shear antichain, with no numerical approximation. Validate each candidate exact, update the Pareto frontier, and replay every new transformed outer identity exactly.

| #wide r | Left/right mask domains | Candidate pairs outside one-shear | Actual exact pair tests | Full Pareto profiles `(both wide, both narrow)` |
|---:|---|---:|---:|---|
| 3 | 3895 × 697 | 28,693 | 10,147 | (0,3),(2,4),(5,5),(6,6),(7,7),(8,8),(10,9),(12,11) |
| 4 | 1294 × 348 | 6,440 | 3,555 | (4,0),(6,1),(8,2),(9,3),(11,4),(13,6) |
| 5 | 242 × 103 | 1,600 | 513 | (11,0),(14,1),(15,2),(17,3),(19,4) |
| 6 | 24 × 16 | 51 | 30 | (18,0) |

Every complete rational grouped Pareto profile above has a GL7(Z) det ±1 witness; thus any monotone finite inner price vector has identical Q-vs-unimodular optimum for these fixed other axes and one threshold. This does not claim optimality over arbitrary p7 multilevel widths or joint outer A/p7 gauge directions, and does not convert the *inner* optimal Q leaves to Z.

D62 application: local full Z (10,48,18) in 4,908, vs D58/D59 comparable 4,962; rank `19*204 + 4*258`, direct exact full Brent 74,649,600 coefficients zero, denominator 1. Large Q (46,92,82) in 141,518 using r=5 profile `(11,0)`: `12*6009 + 11*6310`. Both named local leaves independently exact (148,035,889 +161,188,416 Brent entries, zero residual). Same source one-shear price 141,819; matched homogeneous + broad F05 prior 144,092 before extra targeted controls. Physical assembly/replay logs are separate from mathematical recipe.
