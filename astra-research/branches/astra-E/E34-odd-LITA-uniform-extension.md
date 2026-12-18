# E34: uniform proof of the pinned odd-LITA formula beyond its input guard

Verified over Q for every odd N≥9, writing N=2d+1, d≥4:

    R_Q(M_N) ≤ (2N³ + 21N² + 28N − 33)/6.

This is the pinned upstream odd construction, not a new identity for its original range: the pinned executable restricts N<32. The source bytes are unchanged and verified by the project's loader. `extend_pinned_odd_LITA_replay.py` overrides only the upper input guard in memory and streams the original formulas in the trace convention. New complete exact specializations include:

| N | Products | Exact Brent coefficients | SHA-256, uncompressed FMMQ1 |
|---|---:|---:|---|
| 33 | 15,939 | 1,291,467,969 | `30d7343ce92058aad58da974972402fef7305163c4b3a623c68bff52c595b50e` |
| 47 | 42,553 | 10,779,215,329 | `f89f9d6406732c90687233501c0fd27c19fb578fbbe91206b178e1229925e6ac` |
| 49 | 47,843 | 13,841,287,201 | See `E34-extended-odd-LITA-n49-certificate.json` |

All have zero coefficient violations and three exact noncommutative block trials. In the dated strict Q/Z cap128 closure including E20/E32, these three concrete seeds alone improve 1,275 formats (3 direct); direct margins on 33/47/49 are 708/1,331/1,436. The largest derived margin in that scoped comparison is 10,620 on 66×99×99, using the old rank-15 seed tensored with 33×33×33/15,939 (new 239,085 vs comparison 249,705). Not a claim of a worldwide record.

## Why finitely many exact orbital samples prove the unbounded continuation

Use logical vertices `{0,1,L}` (L=d), and m=d−2 exchangeable ordinary vertices. Each physical coordinate is one of two colours at each vertex except the missing second-colour L. The source uses distinguished 0,1,L and otherwise only equality, uniform sums, and uniform weights on the ordinary names. Every term family is equivariant under their permutations. For cubes the ordered representative of each oriented cycle can rotate without changing the rank-one tensor; three ordinary labels therefore have stabilizer factor σ=3 (σ=1 otherwise). The physical trace identity is examined at all canonical equality types of six physical input positions, not at dense numeric test input samples.

Take a representative source term with a ordinary labels (a≤3) and coefficient row with b ordinary labels (b≤6). With q distinct ordinary row names outside the source term, this pair fits in a template of nine ordinary labels. Project that representative term's factors to the nine-name template. For a fixed template row, any contribution from this representative receives exact orbit normalization

    (m−b)_(a+q−b) / [σ·(9−a)_q]

where `(x)_h` is falling factorial. Indeed the orbit-sum coefficient has ratio `(m)_(a+q)/(m)_b`, while there are `(9−a)_q` embeddings of the source-relative extra labels in the template. The denominator in this formula is a nonzero constant and `a+q−b≤a≤3`. For a realizable row if the joint row/term pattern cannot occur (m<a+q), the numerator falling factorial is exactly zero; there is no 0/0 even below the template size. Multiplication by `3·9!` clears all constant denominators.

The upstream grid is `G=144t(t−1)^2(4t−3)`, t=d−2. When coefficient forms are stored as integer numerators on that grid, each form coefficient at a given equality pattern is a polynomial in d of degree at most 9:

- `_Coordinates.entry` starts at degree ≤4; the only nonconstant denominator is the last weight t, already in G. Row forms and `gamma`, `q` stay at degree ≤4. One uniform sum over distinct free ordinary labels adds at most one degree and the L weight adds at most one. `defects` is bounded by degree 6.
- `_View` initial ordinary `a,b` stay at degree ≤4, and each carries a factor t because no entry addressed there is in the special L column: dividing their summed combination by t to form `total` is polynomial, degree ≤4. `h` stays ≤4 and `last` / the completed `Y` are degree ≤5. Neither division removes `(t−1)^2(4t−3)`. Weighted row and column sums are bounded by degree 7.
- Triangles, edge/vertex/boundary/column-correction forms are degree ≤8. In the boundary term the additional division by t−1 comes from the grid factors left in the previously completed forms. For the center `aq`, `bh`, `ch` are respectively degree ≤8, ≤7, ≤6; `p0,p1,p2` ≤8 and their other two factors ≤6. The final center quotient by `4t−3`, or `(t−1)(4t−3)`, is exact as a polynomial division because those factors remain after constructing its scalar numerator (the earlier ch division used at most one copy of `(t−1)`). The center’s first factor is degree ≤9 after scaling by `t²` and dividing by the indicated factors.

Thus any output coefficient multiplied by `G³·3·9!` is a polynomial of degree ≤`3·9+3=30`; the target has degree ≤12. The two programs `verify_odd_LITA_uniform_orbit_samples.py` and `E34_odd_orbit_coefficients.cpp` independently sum all product coefficients (exact GMP integers, not modular fingerprints), then compare them to the trace identity at d=11,…,43 inclusive. At each of these 33 distinct parameter values: 365 raw term orbits, 94,071 coefficient orbit equations, 23,552,939 raw coefficient-product contributions, zero violations. This proves each polynomial identically zero. `E34-extended-odd-LITA-orbit-samples-d11-43.json` is the run log.

The six deliberately zero terms are edges (0,1), slots 3,4,5,9,10,11. In the odd recipe the repeated factor `pi` on that edge is exactly `X_1(0,1)+X_2(1,0)+X_3(1,1)+X_0(0,0)−3gamma=0`. The two relevant cyclic prototypes each contain it. Hence the stated `16 C(m,3)+68 C(m,2)+98m+49` (m=d−1 in the upstream rank-count parametrization) follows for all odd N≥9.
