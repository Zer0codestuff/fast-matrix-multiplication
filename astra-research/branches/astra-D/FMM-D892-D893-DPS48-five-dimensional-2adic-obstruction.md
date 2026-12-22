# A polynomial 2-adic obstruction on the entire five-dimensional DPS48 flag component

For the five-dimensional rational flag-preserving family D885–D888 of the accurate 48-product DPS tape (with its base labeling), no regular point, nor any affine finite summand limit after arbitrary physical isotopies, has all atoms integral over the 2-adic integers. At least four distinct summand tensors are nonintegral when the atoms have well-defined 2-adic valuations. This is not a lower bound against all length-48 decompositions or against other components. It is an obstruction on the stated chart, its gauge-saturation and their affine Zariski closures, including pole loci when the atoms have a finite limit.

For labeled atoms X_i=U_i⊗V_i⊗W_i, put f(i,j;m) equal to the product of two cyclic traces whose three indices are all i except for mode m switched to j, and all j except for mode m switched to i. Example

    f(i,j;W) = tr(U_i V_i W_j) tr(U_j V_j W_i)
              = Σ X_i[(a,b),(b,c),(c',a')] X_j[(a',b'),(b',c'),(c,a)].

Thus f is a degree-two polynomial with integer coefficients **in the atoms**; no nonsingular factorization or field-specific normalization is needed to evaluate it. Physical gauges cancel around each cyclic trace. Axis permuting/transposing symmetry just relabels m.

Set

    A = f(32,37;W) + f(32,41;W)
    C = f(32,42;U).

D892 verifies over the full five-variable chart exactly

    f(32,37;W) = α²/(α+β),
    f(32,41;W) = αβ/(α+β),
    C = (2α−1)²/[α(α−1)],
    α = (x_0−2 y_0+1)/2, β = (x_0+2 y_0+1)/2.

Only vertex 0 remains in these expressions. In particular the following polynomial relation in the atom coordinates holds identically, and so survives absolute closure:

    A(A−1) C = (2A−1)².

If the four atoms at slots 32,37,41,42 were all in Z_2, reduction modulo 2 gives the contradiction 0=1: A(A−1) reduces to zero for every element of F₂. The argument applies to integral atoms even if chosen individual matrices are nonintegral or involve cancellation of denominators, and to any discrete valuation ring of residue field F₂. There is no claim of this particular mod-2 contradiction over extension residue fields.

## Exact check in separated variables

Each pair of trace words has at most 2³·2³=64 joint channels. At each vertex one column of the local L times a row of R is contracted into a dot product for each trace. In product those are ordinary polynomial coefficients in that vertex's variables; separate all three again and include the desired rational RHS after clearing denominators as one extra signed channel. Basis row spans for the three identities have exact ranks [3,1,1], [3,1,1], [3,1,1]; multiplying all coefficient rows by the exact nullspaces of selected independent rows certifies spanning. Hence for each identity the three independent coefficient contractions suffice to check all five variables, not just specialization at the origin or on the fixed-input surface. Replay verify_D892_DPS48_five_parameter_2adic_obstruction.py; output SHA f8244751e81d99e5460ca7db5f41308762545e9deae4626797664300e16c6156.

## Four disjoint forced nonintegral slots

D893 independently replays 73,728 base coefficient checks for the 32 exact physical self-reflections of the accurate tape. They generate 64 distinct pairs (label permutation, axis action). Each preserves the exact labeled local flag conditions after permuting labels: the rank-one palette repetitions, names of base incidences, and matrix ranks are transported, not assumed invariant by arbitrary tape permutations. D888 gives the *entire* nearby solution inside these incidence conditions. The image of each of these finite base automorphisms therefore satisfies the polynomial relation in the local analytic family after undoing its physical and reciprocal gauges. An exact polynomial identity in the parameters on a real/complex neighborhood of the base holds identically for the rational family and then in its affine Zariski closure. Pulling the physical maps back does not insert nonintegral coefficients in the invariant: only the slot/mode labels of f are permuted.

The 32 orbit supports include four disjoint instances of the impossible all-integral quartet,

    (32,34,36,37), (33,35,39,46), (38,40,41,43), (42,44,45,47).

Thus at least four of the 16 rank-two base-labeled atoms are nonintegral on every 2-adically defined member/finite atom-limit of this closure. This generalizes the mere one-slot obstruction on the joint five-dimensional family; the earlier bound of eight on individually fixed-input charts remains separate and stronger for those charts. Certificate verify-D893-DPS48-nonintegral-atom-orbit.json, SHA 8505d526d4f66cc4c900ba9eec799197850b720a2b7bc828b9873c7c4bfd0c65.
