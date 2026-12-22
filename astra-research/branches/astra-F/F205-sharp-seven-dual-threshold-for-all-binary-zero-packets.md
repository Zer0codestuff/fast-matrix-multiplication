# F205 — Sharp universal dual threshold seven for binary zero packets

**Theorem (exact finite proof).** Over F₂, in any dimensions, every dual detecting the first carry of a collectively zero list of rank-one terms, while annihilating the termwise tangent, has CP rank at least **seven**. F203 attains seven with a 28-product zero packet. This no longer assumes the detecting dual has two independent CP banks. It does not assert rank≥7 for arbitrary nonzero targets (including arbitrary matrix multiplication tapes), nor the minimum length of an obstructed zero packet.

## Analytic reductions

Work inside the intrinsic three marginal spaces of the dual phi. Any minimal CP decomposition can be projected into those spaces, keeping its length: projection fixes phi, and a vanished term would contradict minimality. Its three factor banks then have full respective marginal spans. Likewise project primal atoms to the coordinates used by the dual. If an atom projects to zero in a mode, evaluating it mod 4 is divisible by 4, since that factor's active evaluation is even and the tangent equation on the other two contributes another even factor. Ignore these zero projections; the residual projected packet still sums to zero over F₂.

A marginal rank at most two is blind on a zero target: apply just the scalar tape part of F201. The numerical coefficient pencil can be lifted in Kronecker form with split rank at a suitable lift of every residue projective point. Lift the individual evaluated third factor into its kernel. The scalar tangent conditions make the mod-4 evaluation independent of this choice; the literal zero target requires no separate matrix-product argument. In marginal rank one take a split lift of the one numerical matrix.

If one bank of an r-term CP presentation is fully independent, e.g. A, then y_i z_i=0 for each index of every compatible primal atom, by free variation on A. For r≤6 the binary matroids in the other two banks B,C are regular by Tutte, and can be lifted simultaneously using two independently chosen totally unimodular signings. The bitwise products x∧z and x∧y are relations of B and C respectively and admit exact signed lifts W_B,W_C supported there. With X,Y,Z the actual lifted CP evaluations of an atom, check each coordinate.
- If y_i=0,z_i≠0, its contribution X_iY_iZ_i equals Y_i(W_B)_i mod4; the latter replacement agrees mod2 and Y_i is even, while (W_C)_i is exactly zero.
- If z_i=0,y_i≠0, use Z_i(W_C)_i.
- If both are zero, both the original and the replacements contribute zero.
Thus the lifted evaluation equals Y·W_B+Z·W_C=0 mod4 by the two exact column relations. For the zero target no other condition is needed. This excludes every CP representation through length six with at least one full bank, not only the two-full case of F204.

The only finite cases left have r in {4,5,6}, all three marginal ranks between three and r−1. For each factor bank its kernel W is a binary subspace of F₂^r of dimension 1 through r−3 and contains no unit vector (every CP factor is nonzero). Up to the choice of a basis in the bank span, this completely determines that bank, since the evaluation code is W^perp. Interchange the three tensor axes to sort the dimensions; quotient the triples of relation subspaces by simultaneous permutations of the r CP positions. This reduction neither identifies distinct kernels nor requires physical MM automorphisms.

## Exact finite decision and independent census

For a fixed triple of code spaces choose a basis for each evaluation code, identifying a candidate atom with (x,y,z) in those spaces, all nonzero. Its three tangent conditions are exactly
    y∧z in W_A, x∧z in W_B, x∧y in W_C.
For every such atom keep its actual rank-one numerical tensor in its intrinsic marginal bases, and one bit: half of the integer evaluation by the canonical binary lifts of the r dual products, modulo two. The evaluation is even by the tangent condition. A detecting zero packet exists for the chosen dual iff the point set of augmented (tensor,bit) columns contains a linear dependence on tensor columns with odd bit. Repeated atoms can be merged mod2 for this test (twice an even scalar contributes zero mod4). Bitset elimination compares the rank with and without the carry column; no search depth, time bound, or numerical tolerance is involved.

Complete exact results:
    r=4:        93 orbit charts,        651 legal atoms, none
    r=5:    11,295 orbit charts,    123,475 legal atoms, none
    r=6: 1,398,198 orbit charts, 23,601,787 legal atoms, none

An independent Python program builds relation spaces by distinct RREF forms (rather than the C++ span generator), enumerates permutation cycle types and applies Burnside's formula at each sorted dimension triple. It reproduces all three chart counts independently and matches the exact completed C++ solve. F203's explicit rank-seven dual with a nonzero pairing proves sharpness globally at base F₂. The enumeration is over F₂ and does not imply the same lower bound for duals only defined over larger residue fields.

Replay recursive-poison/zero_packet_exact_rank56.cpp (arguments 4,5,6) and recursive-poison/zero_packet_independent_burnside.py, with ordinary assertion-enabled C++20. Prior-art distinctions: binary regular matroids and the Kronecker canonical form are classical; Sheshadri's nil-ideal invariance covers unrestricted asymptotic rank, not this fixed zero-packet carry-dual threshold. Scope limited searches, no priority certification. All artifacts local.
