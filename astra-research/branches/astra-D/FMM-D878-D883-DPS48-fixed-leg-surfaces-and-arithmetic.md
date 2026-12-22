# Exact two-parameter fixed-input coordinate surfaces of the accurate 48-product tape

## Statement and source boundary

Use the accurate rational `4 × 4 × 4, r=48` tape of Dumas, Pernet and Sedoglavic, [arXiv:2603.18699](https://arxiv.org/abs/2603.18699) in the cyclic trace orientation `tr(ABC)`, as decoded by the pinned D823 replay. Slot labels here are zero-based. Over any characteristic-zero field, there is an explicit regular two-parameter family fixing its original first leg U, defined off a five-line pole divisor. It fixes the base at the origin and exactly exhausts its fixed-U analytic germ modulo the middle physical gauge and the reciprocal factors in each slot. A rational physical reflection of this precise tape gives the same conclusion for fixed V. In either family, at least eight of the 48 rank-one tensor summands cannot be integral over the 2-adic integers after *any* matrix-multiplication isotopy, even after finite limits in the summand coordinates. This is a chart result, not a rank lower bound for M4 at any field, not a statement that all possible 48-formulas are nonintegral, and not a new scalar-product count.

Prior: [Li, Wang and Hu, arXiv:2607.15069v2](https://arxiv.org/html/2607.15069v2), §5.2.1, already reports the full tangent/orbit dimensions, an example of a two-dimensional tangent gap, and a particular rational one-parameter family (Appendix A). Appendix A fixes a leg corresponding via D876 to W, not U: it is not being reidentified here as a new arc. D880 separately proves the family in that appendix cannot have an integral physical-isotopy representative, addressing the restricted possibility posed in §6.4. [Agarwal, arXiv:2609.13596](https://arxiv.org/html/2609.13596), §8 and §10, already gives a different exact twelve-summand replacement and a rational z-curve, transportable along the published t-family. No assertion here of the first multiparameter DPS deformation or priority over other coordinate choices. The precise new certificate is the fixed-input fibre itself, its local exhaustion, and the arithmetic obstruction.

## Exact fixed U: certificate format and replay

`verify-D881-DPS48-fixed-U-rational-surface.json` SHA-256 `8cc4f409c1b42cab02dff4b53e194b6741b5bccf2838c71e15fe0a682150a1d4` is a sparse monomial tape. Put

    D(x,y) = -(x+1)(x-2y-1)(x-2y+1)(x-y+1)(x+2y+1).

It has D(0,0)=1 and matrices (U,V,W) in the displayed order; only V and W vary. The two 4x4 matrices per zero-based slot have serialized numerators interleaved as 16 V coordinates then 16 W coordinates in row order. Divide each numerator by 4D; fixed U comes from the source with scale 1. Numerators have degree at most six and jointly 27 possible monomials. The independent multiplication `replay_D881_surface_and_arithmetic.py`, output `replay-D881-surface-and-arithmetic.json` SHA `7c0532b0cc668c743e861c6c8f5d06459024f550e7d196d11b182f5d84214e88`, checks each coefficient of the entire cleared identity against the sparse trace multiplication tensor, **not** just against an interpolated value. It verifies all 360,448 scalar coefficients, including zeros. Its conservative absolute accumulator bound is 4,586,483,712. Each ordinary single-summand trace is identically 1 or 2, so every term is active at every regular parameter.

### Why these are all nearby solutions of the fixed-U equations

D878 `verify-D878-DPS48-other-fixed-leg-tangents.json` (SHA `3c56e029b3dd6909c217a2838ea95d172e5a89cef0e5c014ac6e705b23b1e6f8`) certifies exact Jacobian rank 1471 in the 1536 remaining variables: independent modulo a prime witnesses the rank lower bound, and 63 exact gauge directions plus the two independent tangent directions witness the upper bound. The gauge coordinates are 63 selected physical factor entries. The gauge vectors (15 effective middle GL4 dimensions, plus 48 reciprocal scalings) give an invertible 63-by-63 differential on these selected coordinates. The analytic implicit function theorem therefore puts each nearby tape into the same gauge slice.

The two parameters have the two recorded normalized independent tangent vectors in the slice (measured by the replay; the affine coordinates stay fixed identically on the numerator tape). On that slice choose any invertible 1471-by-1471 minor of the derivative of the restricted equations; those equations alone define a smooth analytic two-dimensional manifold near the origin. The exact parameterization maps into it, with bijective differential, so its image contains a neighborhood therein by the inverse function theorem. Thus no extra nearby exact solutions can hide among discarded equations. This works over R and C; it is not a global complete classification of remote disconnected fixed-U solutions.

A separate replay on the fixed 48 U matrices witnesses rank fifteen of the homogeneous linear constraints for each of the left and right pointwise projective stabilizers. This suffices for the one-sided stabilizers, but a general isotopy preserving the U rays would allow them to compensate. For the latter, use the rank-one U matrices: a left/right map preserving their projective matrix lines must separately preserve each of their column and row lines. The rank-fifteen replay for DOING THE CHECK ON THE RANK-ONE U MATRICES ONLY establishes that each of these maps is scalar. Middle-gauge/scaling quotienting then removes the continuous label-preserving physical ambiguity. Without a marked labeling, there can still be finitely many permutations; the continuous local dimension stays two.

## Fixed V by exact reflection

One certificate is `scout-D882-DPS48-axis-reflection-14.json` (choose this representative, not the failed Padé tests). It gives permutation `i↦p_i`, a triple of invertible rational 4x4 matrices `G_j`, and `r_ij` with `prod_j r_ij=1`. Its action on the full tape is

    T'_(p_i,j) = G_j (T_(i,s(j)))^T G_(j+1)^(-1) / r_ij,
    s = (1,0,2).

The trace is preserved by reversing the factor order and transposing; conjugation telescopes, and the factors' scales cancel. At the base the certificate gives exactly the original factors, not just projected rays. It sends fixed original U to fixed original V. The fixed-V local exhaustion follows also by conjugating the fixed-U statement, with the appropriate conjugated gauge slice. The reflection pin SHA is `44de1ef08cc5e051e99e7a33a9cc525eb2cc99b56aa0e9d23198ee6e47651299`. D883 `replay_D883_DPS48_V_reflection.py` checks all 2,304 base factor entries, materializes `verify-D883-DPS48-fixed-V-explicit-rational-surface.json` SHA `929b6bb404a48b5ed74e6ef54a1fa7325bde613dc55155a3b59d9ccb8f179dfe`, and independently checks its entire 360,448 coefficient identity in original working order (W,U,V). The fixed V source scale and numerator scales are both 4.

## Eight individually nonintegral summands; persists on affine closure

Write `X_i` for the whole rank-one summand tensor, regardless of how factored. The mixed trace product

    f_ij(X_i,X_j) = tr(U_i V_i W_j) tr(U_j V_j W_i)
                 = Σ_(a,b,c,a',b',c') X_i[(a,b),(b,c),(c',a')] X_j[(a',b'),(b',c'),(c,a)]

is a polynomial with integer coefficients **in the atoms**, not merely in factors. It is invariant under physical left/right gauges and summand scalings. A permutation of axes or labels pulls it back to the corresponding polynomial with indices permuted, preserving integrality and minimum 2-adic valuations.

Across the entire fixed-U surface, exact coefficient comparison gives `f_ij=1/4` on each edge of two disjoint complete bipartite graphs K4,4 with bipartitions

    (32,36,42,45) : (34,37,38,41)
    (33,39,40,43) : (35,44,46,47).

All 32 equalities are in the independent replay. They hold off D=0 and therefore on the affine Zariski closure of every ordered gauge-saturated chart (permutations can be handled by a finite union). In particular limits of labeled atoms, even if an individual factor parametrization has a pole, do not avoid this obstruction.

If both atoms on any edge were 2-integral, their f would be 2-integral. Thus nonintegral atoms cover both K4,4 graphs: at least eight. More quantitatively, let `d_i=max(0,-min_coordinate v_2(X_i))` on each nonzero rational atom (and d_i=0 for the zero tensor). Then `d_i+d_j >= 2` on every edge; a perfect matching of the union proves `Σ_i d_i >= 16`. These statements do not require a fixed rational gauge or a fixed choice of reciprocal scales. In particular at least one original pole persists even if a different normalization eliminates its visible factor denominator. There is no claim of achieving exactly the obstruction lower bound eight.
