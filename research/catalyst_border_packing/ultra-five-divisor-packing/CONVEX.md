# Which part of saturated transport do all amplified slice-rank tests see?

For the arbitrary-aspect, two-mode-saturated [transport theorem](FULL-TRANSPORT.md), replace the demanded **nonnegative integers** `e_ij` by **nonnegative reals**. This relaxation has an elementary, exact characterization: all ratios `z>0` must satisfy

    sum_i a_i min(b_i, z c_i)  ≥  sum_j u_j min(v_j, z w_j).

These are precisely the maximum slice rank comparisons obtained in this orientation after tensoring source and target by rectangular ordinary matrix products and allowing all positive rational axis ratios. Only the finite set of breakpoints `b_i/c_i` and `v_j/w_j` needs testing. This is *not* enough for an actual border restriction; the transport matrix must actually be integral at the given scales.

**Proof.** Give the source slope `s_i=b_i/c_i` mass `m_i=a_i c_i`, and the target slope `t_j=v_j/w_j` mass `n_j=u_j w_j`. Both collections have equal total mass and equal first moment by saturation. Put `π_ij=a_i w_j e_ij`. The real equations are exactly

    sum_j π_ij=m_i,        sum_i π_ij=n_j,      sum_j π_ij t_j=m_i s_i.

Concavity of `min(s,z)` gives the displayed inequalities. Conversely they imply `sum m_i φ(s_i) ≤ sum n_j φ(t_j)` for every convex piecewise-linear function `φ`: such a function is affine plus a nonnegative sum of hinges `(s−z)_+`, and the affine contributions cancel. To see directly why a coupling exists, use the elementary separation alternative for finite linear equations with nonnegative unknowns. A dual obstruction would consist of scalars `α_i, β_i, γ_j` with `α_i+β_i t_j+γ_j≥0` for every pair but `sum m_i(α_i+β_i s_i)+sum n_j γ_j<0`. Set `φ(t)=max_i(−α_i−β_i t)`. Since `γ_j≥φ(t_j)` and `α_i+β_i s_i≥−φ(s_i)`, the convex inequality rules out this obstruction. The min functions are affine between successive slopes, so checking breakpoints suffices.

With integral dimensions, any feasible rational linear system here has a rational solution. Clearing denominators by `d` gives a useful interpretation: keeping the same ordered packets, increase both source widths `b_i,c_i` by factor `d`, and the target multiplicities `u_j` by factor `d`. Some such refinement has an exact construction if and only if all amplified slice-rank inequalities pass. These are **different** scalings of source and target, not a common tensor catalyst.

For example, `MM(4,7,7)` and `MM(2,2,12) ⊕ MM(2,12,2)` pass every ratio test. They force `e_11=e_12=1/2`, which is not an allowed packing. After the different factor-2 refinement, `MM(4,14,14)` packs `MM(4,2,12) ⊕ MM(4,12,2)` by two rectangular diagonal blocks.

## Exactly what a common ordinary catalyst can do at saturation

Tensoring **both** sides with the same single `MM(d,e,f)` multiplies all corresponding width and multiplicity equations in [the complete theorem](FULL-TRANSPORT.md) by `e,f,d`, respectively. These factors cancel. A single ordinary matrix tensor therefore never changes any yes/no answer in the two-mode-saturated direct-sum class, even when it has three unequal axes.

For a **single source and single target**, even an arbitrary finite direct sum of ordinary rectangular matrix products cannot catalyze a failed saturated conversion. Write their common ratio `λ=b/v=c/w=u/a`. For a catalyst with packets `(d_h,e_h,f_h)`, the width equations of an exact or border activated conversion are `sum_l M_hl e_l=λ e_h`, for a square matrix `M` of nonnegative integers. Thus the rational number `λ` is an eigenvalue of an integer matrix and must be an integer, by its monic characteristic polynomial. If it is integral, the standalone single-to-single conversion already works by repetition. The [positive catalytic examples](CATALYST.md) have several source or target packets, as they must. This statement concerns matrix-product-sum catalysts, not arbitrary tensors.

Run `python3 -B convex.py | cmp - convex.json`. The test independently solves the rational two-by-two coupling equations and compares them with all slope breakpoints on a complete small saturated slice of the parameter space.
