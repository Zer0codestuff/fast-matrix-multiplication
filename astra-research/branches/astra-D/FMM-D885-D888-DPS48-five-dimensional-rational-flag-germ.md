# A five-dimensional rational flag-preserving germ for the accurate DPS48 tape

At the accurate 48-product rational decomposition of 4-by-4 matrix multiplication (Dumas–Pernet–Sedoglavic, [arXiv:2603.18699](https://arxiv.org/abs/2603.18699)), there is an exact five-parameter rational family with five essential parameters modulo physical basis changes and reciprocal term rescaling. This is the entire *analytic local germ* under the base factor-rank profile and the original rank-two plane / rank-one line incidences defined below. It is not a classification of unrestricted or remote solutions and does not change the multiplication count.

## Parameter construction

At each of the 48 labeled slots, view each of its three factors as a 4×4 matrix in cyclic trace ordering. The base matrices have physical ranks r_i=1 in the first 32 slots and r_i=2 in the remaining 16 slots, in every factor leg. For mode a, take a fixed exact rank factorization `M_a^0=L_a^0 R_a^0` of each slot's matrix, shapes 4×r_i and r_i×4. Pick r_i independent physical rows of M, then use an independent physical-column submatrix to solve L, so no new choices depend on any parameter.

There are three source charts, each changing the two legs adjacent to one physical vertex a:

| vertex | changing modes | source | free parameters |
|---|---|---|---|
| 0 | W right, U left | D883 reflected fixed V | 2 |
| 1 | U right, V left | D858 representation of Li–Wang–Hu Appendix A | 1 |
| 2 | V right, W left | D881 fixed U | 2 |

In a chart changing left U (or V, W), its other, row space is fixed. Similarly the right-changing factor has fixed column space. These assertions are exact coefficient-level identities in D887, not a numerically inferred property. Thus at vertex a extract `L_a(p_a)` from the left-changing factor as the uniquely labeled relative coefficient with right basis `R_a^0`, and `R_(a−1)(p_a)` from the right-changing factor with left basis `L_(a−1)^0`. Then take, at each mode and slot,

    M_a(p_0,p_1,p_2) = L_a(p_a) R_a(p_(a+1)), indices cyclic.

The shared parameters at a vertex are not forced to agree with those at the other two vertices. Denominators are the two five-line divisors of D881/D883 and 1+t in D858. Any regular point gives a rational exact formula over Q when the parameters are rational; all 48 factors remain active on a neighborhood of the base. The construction is geometric, not an interpolation of solutions at sample grid values.

## Exact verification of the full five-variable Brent identity

Expand the three factors into their r_i channels. There are 32+16·2³=160 joint channels. For each channel, the contribution is a tensor product over the three physical vertices; the local vector has 16 coordinates consisting of a column of L_a times a row of R_(a−1). In physical order the matrix-multiplication target is the product over these vertices of the 16-vector representing the identity. Subtract it in one additional channel.

Per vertex put the 16-local-coordinate coefficient rows, after clearing that vertex's denominator squared, in a matrix with 161 columns. The three matrices, one per variable set, have 88, 5, 88 monomial rows groups and exact row-space ranks 31, 24, 31. To prove row-spanning completeness, choose independent rows by a mod-1009 minor, compute an exact integer nullspace of the selected rows of complementary dimension, then multiply the entire coefficient matrix by the nullspace and verify zero over Z. It remains to check 31×24×31=23,064 tensor contractions on the spanning rows; the replay checks all exactly. This covers 88×5×88×4096=158,597,120 full cleared scalar coefficients with accumulation safely below 119,691,264 in the compressed check.

Reproduce with `verify_D887_DPS48_five_parameter_splice.py`; sparse replay certificate `verify-D887-DPS48-five-parameter-splice.json`, SHA-256 `658de66471f71b6b447a1388f005c9c3d684a8103679e9d7eb2b533843f7a1a3`. D886 independently checks the 4-parameter subfamily at t=0 via 31,719,424 direct integer comparisons, SHA `fe41a550412bf896eb35022edb5c3babf00f12af06a60639e8e489de3559ff3c`.

## Essential dimension and exact local scope

For every physical vertex on either side take the 32 rank-one factor lines from the base. These group into eight distinct projective lines per side (four labels each). Each of the 16 rank-two base planes in the corresponding side contains two of the eight lines. One incidence means that the rank-two subspace of a labeled factor still contains the line of a chosen labeled rank-one factor, in that physical space and on that side. This constraint is invariant under the full matrix multiplication isotopy and is a polynomial vanishing condition on three-column minors (or transpose for the other side). Rank bounds on all 144 physical factor matrices are likewise polynomial.

D888 verifies every stipulated incidence throughout the explicit five-parameter chart: 1,728 repeated-line minors and 768 rank-two plane incidence minors vanish identically, using the local rank-factorization on each vertex. The source rank profile persists locally, since ranks cannot exceed r_i and each has a nonzero base witness minor. Modulo 1009 the physical and scaling gauge tangent rank is 141; appending the five exact parameter derivatives brings the rank to 146. Hence each parameter is essential jointly, independently of the 141 gauge directions. Factor and mode permutations can only add finitely many local choices, not reduce the dimension.

D885 witnesses that, of the 10 nongauge tangent dimensions of the full Brent variety, the individual matrix-rank constraints impose three independent normals (4224 differential constraints), leaving dimension seven. D888 verifies that the stated plane-incidence conditions impose two further independent normals, leaving at most five. These bounds suffice by the implicit function theorem: impose an analytic gauge slice transverse to the gauge orbit; select independent rows from the Brent, rank, and plane constraints on that slice; near the base their common zero subset is a smooth analytic manifold of dimension at most five. The explicit five-parameter family has full transverse derivative, so the dimensions match. Its image in the slice is open within that manifold, hence exhausts the nearby exact solutions with the specified constraints. This argument does not assert that the unrestricted ten-dimensional tangent space integrates to a smooth ten-dimensional manifold, nor that the seven-dimensional rank-profile germ is smooth.

Replay D888 `verify_D888_DPS48_five_parameter_flag_germ.py`, output SHA `c98121f122b9677be99e9576e2d8bf9e3799472218190adbd35a7a572f2d9440`. D885 `scout-D885-DPS48-profile-second-order.json` SHA `70a377b19f51911fe828abcd2d398eacb59580c9a0edc7926bf59a018de9dc86` also finds zero extra quadratic obstruction (all 28 monomials) for the seven-dimensional rank-profile tangent, only a finite-jet statement for the broader germ.

## Prior and arithmetic distinction

[Li, Wang and Hu, arXiv:2607.15069v2, §5.2.1 and Appendix A](https://arxiv.org/html/2607.15069v2) give the full tangent/orbit dimensions, demonstrate a two-dimensional tangent gap, and give the explicit one-dimensional chart. The middle-vertex factor above is exactly that published chart under the matched D876 gauge; it is not credited as new. [Agarwal, arXiv:2609.13596, §§8,10](https://arxiv.org/html/2609.13596) gives a separate twelve-slot rational replacement curve, transportable along Li's parameter. Its rank-3 factors demonstrate that the general full Brent family can leave the rank/flag locus considered here. The checked result is the independent physical-vertex splice and complete flag-preserving local germ, not a novelty claim for arbitrary deformation or a rank improvement.

D880 excludes integral factorizations on the published Appendix A family. D881–D883 exclude them on each two-dimensional fixed-input family with the stronger eight-atom certificate. Those specific constant 1/4 pair invariants do not stay constant when the other input vertex also varies. There is currently no claim that every point of the five-dimensional family is nonintegral.
