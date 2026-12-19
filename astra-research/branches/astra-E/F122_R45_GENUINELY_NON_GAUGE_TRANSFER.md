# An exact transfer profile outside every paired C-gauge orbit

Source: the public rational Perminov 2×4×7/r45 linear-form file pinned by the project ledger (bd4f4b3). The checker in `F122_minimal_r45_singleton_obstructions.py` independently checks all 3,136 outer Brent coefficients and the exact grouped high-tensor equalities for three transferred charts. The certificate gives coefficient matrices explicitly for each minimal two-term obstruction; no catalogue prices enter the algebraic proof.

Fix the grouping by proportional A forms, the orientation, and the number r of equally high coordinate blocks. An arbitrary no-transfer C-gauge yields an embedding X ∈ Q^(d×r) and an extraction Y ∈ Q^(r×d) satisfying YX=I. Conversely every such pair extends to a C-gauge by taking the added basis vectors in ker Y. In a singleton group the high matrix is a nonzero scalar times vec(BX)vec(YC)^T. So the group disappears precisely when BX=0 or YC=0.

For a proposed set of disappearing singleton slots, choose one of those two explanations independently for each slot. Stack all matrices B assigned left into U, and all transposes C^T assigned right into V. Then the columns of X lie in ker U while the rows of Y lie in the transpose of ker V. The rank of the full ambient pairing is

    d − rank U − rank V + rank(U Vᵀ).

Indeed its radical in ker U is ker U ∩ image V^T, of dimension rank V − rank(U V^T). The pairing must have rank at least r, since YX=I. This gives a complete feasibility test for attaining any componentwise specified zeros among singleton groups. It does not impose additional conditions on non-singleton ranks.

The transfer achieves simultaneous disappearance of the following original product pairs; all four choices yield pairing rank below the required r:

| Orientation | r | Original slots (0-based) | Pairing ranks BB, BC, CB, CC |
|---|---:|---|---|
| 2×4×7 | 4 | 22,40 | 3,3,3,3 |
| 2×4×7 | 5 | 31,40 | 2,3,4,4 |
| 7×2×4 | 3 | 5,13 | 2,2,0,0 |

Each core has size two and no singleton alone is an obstruction. The exact post-transfer tensor sum still agrees because the added rank-one matrix is redistributed along an exact linear relation among A forms. Thus these are not merely rediscoveries of an arbitrary C gauge on this fixed labeled profile, unlike the 16 raw examples recognized by F118 and corresponding to 61/66 former direct F113 price advances. It is not a matrix-multiplication rank lower bound or a proof of a best numerical price: a different labeled profile, a different height width, or a different decomposition may tie or win. In particular F123 finds a different rank vector at the same price 8998 for 35×10×46, without invalidating the algebraic impossibility of reproducing the transferred label itself.
