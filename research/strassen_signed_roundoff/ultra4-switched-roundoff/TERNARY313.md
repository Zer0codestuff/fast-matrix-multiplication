# The same state-aware bound on 63-state ternary 313

The checked 63-state ternary 7×7×9 controller in
[ultra4-growth-313](../ultra4-growth-313) benefits modestly from the same
analysis. Nothing changes in the 313-product factors, phase offsets,
signed addition trees or precision. The previous all-depth *unsigned*
coefficient bound is below 632.432503. The signed, fully rounded coefficient
bound has exponential base **less than 630.940857**, with an independent
proof of its rounding prefactor. The improvement is much smaller than
the Strassen result, but it transfers the proof technique to a
different shape, rank, factor structure, and 63-state controller.

The shift controller has group Z₉×Z₇. Signed Gram blocks are partitioned by
terminal state t, as in the main Strassen proof, now with just one original
level per group. There are 1,426 nonempty (output, terminal state) groups
at phase zero. Translate the output and three coordinate arrays to transport
the same diagonal certificate to any other root phase. As a basic control,
the unsigned Gram trace transfer reproduces the old maximum column sum 639.

Let M^X_g be the nonnegative trace transfer for side X, obtained from
the signed Gram blocks. Compare the first factor of every three-letter
matrix word to its two-letter suffix. All output triples up to a common
translation satisfy, componentwise,

    1ᵀ M^X_a M^X_b M^X_c ≤ λ_X 1ᵀ M^X_b M^X_c.

For the left side λ_U=7588982943/12016948; for the right side
λ_V=14218864468/22556775. The unsigned control reproduces exactly
253432147/400726. This is finite enumeration of rational inequalities,
not a floating-point eigenvalue estimate. Peeling the first factor
repeatedly bounds the trace norm product at depth L≥2 by

    63 sqrt(C_U C_V) · [sqrt(λ_U λ_V)]^(L−2),

where C_U=2828239/7 and C_V=24118289/60 are upper bounds for the
largest two-letter column sums on each side. The factor 63 sums over
possible final state indices. The exact base is sqrt(λ_U λ_V).

Use the same rounded-operator argument as in the main proof, but with
the local direct ternary addition paths bounded by depths (5,5,6).
For the left and right encoder take K_U²=10/7 and K_V²=80/41, respectively.
In the error-bound prefactor G F_U F_V−1, use

    F_X = [1+K_X((1+ε)^5−1)]^L,
    G   = (1+ε)^(1+6L).

The argument is for arbitrary local roundoff errors under the relative
error model, not an observed-error ratio or a precision benchmark. The
auxiliary λ and K values are not computed by the multiplication itself.

    python3 -B grouped313.py --verify
