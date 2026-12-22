# The fixed-32 rank-two DPS48 core has a rational analytic germ

Fix the first 32 whole summand tensors of the accurate 48-product DPS decomposition (all rank-one matrices in all three modes), and require the remaining 16 whole tensors to be given by factors whose physical 4×4 ranks are at most two, as at the base. There is a nonconstant rational curve of solutions over Q through the base; it exhausts the nearby labeled real or complex analytic solution set for this fixed-core rank profile, modulo reciprocal per-summand scalings. At least eight of the remaining 16 complete atoms cannot be integral over Z₂ anywhere on this curve or on finite affine limits of its gauge-saturation. No rank reduction and no global classification of arbitrary 16-core replacements is asserted.

## Construction and verification

D896 certifies exact first-order rank 735 in the 768 core factor entries (32 exact independent reciprocal gauges and one nongauge normalized tangent witness, plus a nonzero mod-1009 735-minor). Its first fourteen exact constrained jets picked out a compact representative family but were not used as a proof of rationality. Their source tape hash is e8ad85a86263999d7cfe25cdc958b99fe97608189ae2086f6126e3535ce2c0d0.

D899 exactly matches the physical self-symmetries of the accurate base tape to the tangent: a subgroup of 32 of 64 acts trivially on the unique essential tangent, with three 16-element matrix-factor orbits in the core. The orbit representative in each factor mode is its matrix from slot 32. The representative variable shapes observed in the jets are 4,4,5-dimensional linear spaces. Use the first two matrices' base first nonzero coordinates to fix their overall scales.

Write u=U32[0,2], v=U32[0,3], z=U32[2,0] after normalizing U32[0,0]=1. For the representative U, an involution splits the allowed matrix into two 2×2 blocks; requiring each block to have rank one gives two quadratics in u,v,z. Eliminating z gives the nodal cubic

    u³ − u²v − u² − 3uv² + 6uv − 3u − v³ + v² + v − 1 = 0.

The cubic has a node at (u,v)=(0,1), and the base (0,−1) is smooth. Lines u=t(v−1) through the node give

    v = (t−1)(t²+2t−1) / [(t+1)(t²−2t−1)],
    u = 2t(t²+1) / [(t+1)(t²−2t−1)],
    z = −(t+1)(t²+1) / [(t−1)(t²−2t−1)].

Reversion to this new parameter and rational fitting gives the three actual representative matrices in D901. Their common monic-at-zero denominator degrees are 4, 2, 10. Exact orbit transport gives the 16×3 complete factor matrices, taking care that transposes may exchange U/V source scale (source common scales 1,4,4).

D901 exact symbolic replay covers all 4096 residual-Brent polynomials (common denominator product degree16) and all 768 physical 3×3 minors. Independent serialized readback D902 checks the exact tensor and physical minors again, all base factor entries, correct full tangent rank735 and Jacobian kernel membership, and that the curve's derivative increases gauge rank32 to33. The literal 32 exterior complete atoms never change.

The IFT now makes the local conclusion: impose any transverse 32-position reciprocal gauge near the base, and choose 735 independent Taylor rows among the Brent and rank minors. These equations define a smooth one-dimensional analytic containing curve in 736 remaining dimensions. The explicit exact curve has nonzero transverse derivative, hence covers an open neighborhood of that containing curve, so gives every nearby exact point subject to the stated fixed anchors and rank constraint. It does not settle four nongauge tangent directions when the core matrices are unrestricted or a remote isolated solution.

D901 sparse factor tape verify-D901-DPS48-core-rational-uniformization.json SHA d9d848c24ede50e95fb61dea47d745a4850103fb4bd5cceb43784f4953266088. Independent D902 verify-D902-DPS48-core-germ-and-arithmetic.json SHA cf9cf69211e69781f4587fbd06d474183aa2d090fb888036c21dca5d72d1d535.

## Arithmetic and priority

On the entire rational curve D902 checks f(32,37;W)+f(32,41;W)=1/2, using the integer-polynomial mixed trace pairings f defined in D892. Thus the three implicated complete rank-one tensors cannot all be integral. Since the 64 physical self-symmetries preserve the base anchored set, with normalized representatives send a nearby fixed-32 rank-two tuple to another nearby fixed-32 rank-two tuple. By the local classification each corresponding permuted polynomial identity holds on the whole rational arc and affine gauge-saturated closure. The resulting 64 three-atom sets have hitting number at least eight: D902 checks all binomial(16,7)=11440 seven-element subsets fail to hit them. Hence at least eight rank-two-core atoms are not 2-integral; no nonintegrality conclusion for different generic 48-product families.

[Li–Wang–Hu, arXiv:2607.15069v2](https://arxiv.org/html/2607.15069v2) Appendix A is an exact fixed-one-leg family and does not freeze these same 32 whole atoms. [Agarwal, arXiv:2609.13596](https://arxiv.org/html/2609.13596), §§8/10, gives a rational twelve-slot replacement within the core, producing rank-three matrices and a separate 12-packet parameter. The present result is the **whole-core fixed-32 rank-two** analytic germ, not the first deformation within the larger unrestricted 16-core. The linear first-order plane flags of D888 do not survive along this core direction, so the 1D curve is genuinely outside the locally classified 5D flag locus; this does not assert that their union or splice is a smooth 6D family.
