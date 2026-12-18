# E02. Orientation penalty improves the cubic bound for sign-equivariant exact rank

The E01 support count ignored the cost of canceling wrong orientations. For the same exact square matrix multiplication setting and projective multiset invariance under all diagonal signs, over any field of characteristic different from 2, the lower bound sharpens to

    rank ≥ (32/75) n(n−1)(n−2).

Its leading coefficient is greater than 1/3. This remains a symmetry-restricted result, not a rank lower bound for arbitrary algorithms, not a border-rank bound, and not a novelty claim.

## Unique character blocks cost orientations

For each target term A_ij B_jk C_ki with i,j,k distinct, project to the three respective **full** G-character spaces. Each of the three off-diagonal spaces is two-dimensional, with the two orientations of an unordered edge. In this block the target is exactly the one indicated nonzero simple tensor: each shared vertex forces the appropriate orientation and no repeated-index term has these weights. The orbit of any projective term line contributes a scalar multiple of one simple tensor in such a block (possibly zero). Indeed sign action multiplies the three restricted factors by their characters, whose product is trivial in the target block; all lines in the orbit thus project to the same simple line or to zero. This argument allows arbitrary coefficients on copies or orbit representatives.

Call a target block *unique* when exactly one orbit contributes nonzero. Its responsible orbit must have pure coordinate orientations for all three projected factors in that block. If an orbit has s active target blocks and u unique blocks, each nonunique target block is counted at least twice among the active blocks, hence

    2 n(n−1)(n−2) ≤ Σ_orbits (s+u).                          (1)

For stabilizer codimension d, we bound `(s+u)/(2·2^d)` rather than only `s/2^d`.

- **Exactly one restricted H-character zero.** For any relevant unordered vertex triple with two labels equal and the third different, there are two supported target orientations: swap the equally labeled vertices to exchange them. Both use the same zero-character edge in the same factor with opposite directions. They cannot both be unique for one orbit. Thus u≤(one-zero support cap)/2, giving `(s+u)/(2·2^d)≤27/16` by E01.
- **Three nonzero characters.** Use u≤s with E01, giving ratio ≤2.
- **All characters zero.** All covered triangles remain within each class of identical H-label. For unique terms only, choose a definite orientation for each projected factor on each unordered edge (complete the unspecified choices arbitrarily). Each class is then equipped with three tournaments A,B,C; the number of unique target blocks is bounded by the number of ordered distinct triples with A edge i→j, B edge j→k, C edge k→i.

On an unordered vertex triple at most three such ordered triples occur. Any two permutations of opposite parity differ by a transposition, which would require opposite orientations of one same edge in its same factor. Moreover if all three permutations of one parity occur, tournament A on that triple must be cyclic. Hence the number of ordered triples in v vertices is at most `2 binom(v,3) + cyclic_triangles(A)`. The number of cyclic triangles is exactly `binom(v,3)−Σ_i binom(outdeg(i),2)` and thus bounded by balancing the outdegrees.

## Exact finite tournament maximum for the sensitive class sizes

For v=3,4,5,6 the maxima are **3, 6, 15, 28**. For fixed A,B and an unordered edge {i,k} of C, one orientation accepts exactly the number of intermediates j with A i→j and B j→k; the other accepts the count with i,k reversed. C's choices are independent by edge. Thus we can exhaust *only* A,B, taking the larger count per edge of C. Relabeling all three tournaments together allows one representative of A per permutation orbit. The exact C++ check takes all B for, respectively, 2, 4, 12, 56 representatives of A; at v=6 there are 1,835,008 (A,B) pairs. It also supplies extremal witnesses. The independent Python checker directly exhausts all triples of tournaments at v≤4 and checks all witnesses.

Labels of class sizes v_i consume `Σ(v_i−1)≤d`. For d≤5 the preceding tournament table gives an all-zero upper bound on u among partitions of d, namely 0,0,3,6,15,28 for d=0,...,5. For d=6 the elementary cyclic-triangle bound gives u≤84 (concentrating on seven vertices maximizes the computed partition bound). Taking s≤d³−d from E01, the relevant ratios `(s+u)/(2·2^d)` are **75/32 at d=4**, 37/16 at d=5, and 147/64 at d=6. For d≥7, the coarse `u≤s_cap/2` gives a maximum at d=7 of 63/32, falling thereafter. Thus 75/32 is a uniform cap. Each orbit has 2^d distinct lines, and (1) gives the result.

Reproduce in this directory:

```sh
c++ -O3 -std=c++17 tournament_u.cpp -o tournament_u
./tournament_u | cmp - tournament-u.json
python3 -B unique_orbit_bound.py | cmp - unique-orbit-bound.json
```

This exhausts small **tournament support patterns**, not tensor-rank schemes. It implies that a cubic leading constant at or below 1/3 in actual exact constructions must break this full simultaneous diagonal-sign symmetry; it does not supersede the user's rational rectangular or grouped lifting results.
