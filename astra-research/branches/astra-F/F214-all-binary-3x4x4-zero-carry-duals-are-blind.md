# F214 — A whole format exclusion: every binary 3×4×4 zero-carry dual is blind

This places no CP rank bound on the dual: even the rank-eight forms in `3×4×4` are blind. It sharpens F213 by closing a format beyond the minimum CP rank, and is stronger than the ten-product format exclusion of F209. It is not a result about targets other than zero.

For a trilinear dual with three independent 4×4 slices A, B, C, view each nonzero x∈F₂³ as selecting one of the seven nonzero matrices M_x. A nonzero stationary atom (x,y,z) requires y in the left kernel and z in the right kernel of M_x, as well as yᵀA z=yᵀB z=yᵀC z=0. If every M_x has rank at least three, there are at most seven distinct compatible atoms. By F211 this is too few for an obstructed zero packet, since repeated atoms cancel in both detection and binary dependency. If the first margin has rank at most two it is already blind by F201. Otherwise a potential obstruction has a rank-one or rank-two nonzero slice, which can be made the first slice A=diag(I_k,0) by invertible binary bases (k=1 or 2).

## Exact finite orbit cover by a normalized slice flag

Fix k and A; the full action (L,R) with LAR=A consists exactly of
    L = [[U, V],[0, D]], R=[[U^(-1), 0],[W,F]]
for U∈GL_k, D,F∈GL_{4−k}, and arbitrary V,W. This follows by requiring both image and kernel of A fixed and then comparing the top-left block. The computed groups have size 1,806,336 and 55,296 respectively; every generated action is checked to fix A. The order/formula and the unique block parameters give exhaustive coverage.

Choose B independently of A modulo span(A), and use that action to take a representative of every orbit. For each B, use the **exact** sub-stabilizer preserving its coset B+span(A), and choose C among all independent elements modulo span(A,B), quotienting by this sub-stabilizer. One checks all 65,536 possible B and C matrix indices marked. Adding earlier slices is just a first-mode basis change. The search does not identify choices that change the distinguished first slice, so the table is a cover by flagged charts (not a count of inequivalent unflagged tensors).

For each chart compute the upper count Σ_x (2^{4−rank(M_x)}−1)^2; if below 12 no obstruction possible; otherwise explicitly list the legal atoms by exact kernel and contraction tests. Each atom's carry bit is half its even scalar evaluation on the canonical binary coefficient lift. Compare the rank of the binary tensor columns against the augmented parity dependence, as in F208/F213.

| rank of fixed slice | B-coset orbits | C flag charts | legal atoms in checked charts | charts with ≥12 atoms | obstructions |
|---:|---:|---:|---:|---:|---:|
| 1 | 12 | 1,201 | 42,517 | 1,110 | 0 |
| 2 | 30 | 14,581 | 147,463 | 3,721 | 0 |

This proves the claim without relying on a published classification, a CP-rank oracle, or a numerical threshold. For comparison, [Maximal rank of 4×4×4 and k×4×3 tensors over F₂](https://arxiv.org/abs/2609.05648) reports maximum ordinary rank 8 and 5,626 unflagged orbits in format 3×4×4. Our 15,782 **flagged** charts can repeat unflagged types, and our too-few-atoms reduction skips some forms, so the numbers are not meant to match.

Replay `recursive-poison/zero_packet_344_low_slice.cpp` twice, arguments 1 and 2, using clang++ -O3 -std=c++20. This excludes every detecting dual in any format with one margin ≤3 and the other two ≤4, including back-projection to smaller marginal spaces using the usual product-lift invariances. It does not by itself increase the global [12,28] packet-length interval: other potential dimensions at length 12 remain.

Independent direct replay reads the 15,081 charts passing the upper-count sieve and checks all 189,980 directly expanded stationary atom coefficients with the opposite pivot order; 4,831 charts have ≥12 atoms, zero obstructions. Output in `zero_packet_344_low_slice_check_result.json`; generate chart input by adding a second argument `dump` to both binary invocations.
