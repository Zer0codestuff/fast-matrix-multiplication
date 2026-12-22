# D831 — D829's single-run max confidence without independent arithmetic streams

Keep D829–D830's exact public DPS48 SLP, independent uniform-in-history node orientations and conditional relative rounding model: centered innovation, variance ≤s²|z|², magnitude ≤2s|z|, exact shifts/signs, no overflow/underflow. **Drop independence of the L/R transform arithmetic and of the recursive child arithmetic.** Assume only those primitive conditional moment bounds relative to the preceding computation. As with all predecessors, this does not cover biased deterministic rounding-to-nearest. On arbitrary fixed inputs for the exact matrix operation, in one run and all sizes,

    (E Σ_ij |Ĉ_ij−(AB)_ij|⁴)^(1/4) ≤ C w ‖A‖F‖B‖F.

This also bounds the L⁴ norm of the max over the whole output and gives the single-run error threshold C w ‖A‖F‖B‖F δ^(−1/4). Use C=14991 when v=w≤2⁻¹⁰, C=9130 when v=w≤2⁻¹¹, C=74 for w≤1/16 and v≤w/256, C=63 for w≤1/16 and v≤w/512, C=53 for w≤2⁻¹¹ and v≤w/8192. The same caveats on mixed precision / supplied operands apply. These are weaker numerical constants than D829/D830 in exchange for a stronger dependence model, not an observed slowdown/error claim. Neither stochastic child error independence nor conditional symmetry of third moments is silently assumed.

## All cross terms in a row of exact child reconstruction

Normalize S=‖A‖F‖B‖F to 1. Condition on actual rounded input maps and the node orientation, then put (Y_t=W_t[x]e_t) for the weighted child error contributing to an output block x. (S_{t-1}=\sum_{j<t}Y_j) is measurable under the history before child t. Coordinatewise let v_t be the conditional variance and m_t the conditional fourth moment of Y_t given that history. The scalar conditional quartic increment has no (S_{t-1}^3Y_t) term by centering. Its conditional cubic is bounded by (sqrt{v_t m_t}), and for any ε>0,

    4 |S_{t−1}| sqrt(v_t m_t) ≤ ε m_t + (4/ε) |S_{t−1}|² v_t.

The global fourth of the final reconstructed row is therefore bounded by the sum of pure (1+ε)-weighted fourth moments plus (6+4/ε) times the sum over intra-block positions of (E[S_{t−1}^2v_t]). The latter is not replaced by a product of unconditional variances. Instead, conditioned on the earlier history, D828 supplies the uniform profile cap

    ‖v_t‖₂ ≤ Q_prof² w² (|W_t[x]| M_t)²,

uniformly on the already chosen actual perturbed child norms (M_t=‖Â_t‖F‖B̂_t‖F). Use (Q_prof=56) at equal precision and (Q_prof=1) if v≤w/64 (as in D830). Cauchy–Schwarz in the output coordinate index bounds the mixed sum by this profile cap times (E(\sum |S_{t−1}|^4)^{1/2}). Conditional smoothness (D827) and the child L⁴ induction give (‖S_{t−1}‖_{L^4(ℓ^4)}² ≤ 3 x_{child}² \sum_{j<t}(|W_j[x]|M_j)^2). The smoothness applies in the scalar L4 space with the intra-block index included independently in the probability space.

After summing in t the mixed term is at most ((3/2)(6+4/ε) Q_prof² w² x_{child}²) times the square of the weighted sum of squared child norms in that output block. Cauchy over at most r=20 nonzero coefficients bounds this square by r times the sum of individual fourth norms. Now sum over all output blocks and average orientations and maps. D829's exact SOS plus the finite-u correction gives cap c⁴ for this last sum. Thus with x_child=Cw the signed propagation's fourth-power cap divided by w⁴ is

    (1+ε)c⁴ C⁴ + (3/2)(6+4/ε) r Q_prof² c⁴ C².

This preserves the crucial strict leading quartic contraction even when the child conditional skewness adapts to all earlier errors.

For parent input maps, condition on the complete left history when bounding right-side fourth norm factors. The exact right input is fixed under that conditioning; the right perturbation remains centered and its norm cap valid. Applying first that uniform conditional bound and then the left bound gives the same product caps and input-map forcing as D829 without requiring arithmetic independence. For reconstruction pre-gates replace the independent-child quartic constant 3^(1/4) by the martingale smoothness bound sqrt(3). Reconstruction output innovations and the input-map forcing have the same valid two conditioning steps as before. Replay `verify_D831_dependent_global_fourth.py` and adjacent JSON choose a rational ε and verify the sufficient quartic invariant, outward rounding all needed roots. The proof still uses independent-in-history *orientation draws* for the physical full twirl; it does not derandomize the wrapper.
