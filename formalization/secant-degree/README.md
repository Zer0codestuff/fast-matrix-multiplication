# Degree barriers for secant varieties of tensors

This Lean 4 project contains six libraries sharing one Mathlib build with 176 library modules and 1,246 named axiom checks. All six audits allow only `[propext, Classical.choice, Quot.sound]`. The code uses no `sorry` or custom axioms.

1. [`SecantDegree.lean`](SecantDegree.lean) (`18` modules, `98` audited theorems, 100% unconditional): proves the [universal barrier at fa7992888](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/fa7992888f3463095e5e03c3f8ccc93264b90a57/results/universal-secant-equation-degree-barrier/README.md) and the bounds in Sections 1 to 3 of the [sub-dense result at 09fd672ae](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/09fd672ae/results/subdense-secant-equation-degree-and-linear-rank-barrier/README.md).
2. [`SecantThreshold.lean`](SecantThreshold.lean) (`20` modules, `102` audited theorems): formalizes the [exact fixed linear rank threshold at 94b5b798f](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/94b5b798f/results/fixed-linear-rank-secant-equation-threshold). All finitary, algebraic, analytic, and combinatorial cores (Sections 1, 5, 6, 8, and the algebraic identities of Sections 2 and 4) are proved unconditionally; the full phase transition (`fixed_linear_rank_threshold`) and exact dimension-3 characterization (`dim_three_exact`) take explicit narrow Lean hypotheses (`SpectralDeFinettiLimit` and `StrassenDivisibility`).
3. [`SecantEndpoint.lean`](SecantEndpoint.lean) (`15` modules, `208` audited theorems): formalizes [three-factor secant endpoint and compression rank at 6c4bb0a15](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/6c4bb0a15/results/three-factor-secant-endpoint-and-compression-rank). All compression-rank, smoothed-potential, envelope, Konig/block-SVD congruence scaling, Derksen-Makam transfer, and border-apolarity theorems are proved unconditionally; `theorem_one`, `Pa_limsup_le`, and `theorem_two` take narrow explicit limit/realization interfaces (`BoundedBlockPrinciple` and `SchurWeylHeightRealization`).
4. [`SecantCubic.lean`](SecantCubic.lean) (`85` modules, `579` named axiom checks): formalizes [cubic secant equation threshold and directional budgets at 6c4bb0a15](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/6c4bb0a15/results/cubic-secant-equation-threshold-and-directional-budgets) across all three cubic formats `(3)`, `(2,1)`, and `(1,1,1)` and higher orders `k >= 4`. All polarization, residual, polygonal-envelope, skew compression-rank, full-substitution (`SL_h x SL_h` and cyclic division-algebra blowup), symmetric doubling, Koszul, budget-Pfaffian lower bound (`Pa_cubic_liminf_ge`, `cubic_alpha_exact_below_three_halves`), higher-order Segre/Veronese, finite selection, symmetric-group Young orthogonal representation / Peter-Weyl idempotent, skew Pieri, signed interaction, single-color spectral support, and finite/nested quantum de Finetti theorems are proved in Lean. The abstract all-order estimate assumes a growth inequality. Theorems A and B still require a positive-profile argument (`SelectedStripLimit`).
5. [`SecantQuant.lean`](SecantQuant.lean) (`27` modules, `97` audited theorems): formalizes [quantitative cubic secant endpoint at 6c4bb0a15](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/6c4bb0a15/results/quantitative-cubic-secant-endpoint) across all three cubic formats `(1,1,1)`, `(2,1)`, and `(3)`. All halving thresholds, Bargmann-Fock Gaussian and Wick fourth-moment bounds, smoothed-maximum potential and tail drop, nested scale separation and Markov concentration, Abel prefix summation and AM-GM threshold, Cauchy-Binet/Gram/Pfaffian volume bound, ordered-norm and split-pair inequalities, Section 8 exact counterexample, Duhamel/Fourier spectral transfer, parameter chain (`log_log_p0_linear`), accounting, telescoping, and cubic secant polarization are proved unconditionally; `quant_W_bound` and `quant_endpoint_rate` (Eq. 1 `d * log (log d)` rate) take the explicit finite-size local-drop interface `QuantLocalInterface`.
6. [`SecantAboveThree.lean`](SecantAboveThree.lean) (`11` modules, `162` audited theorems): formalizes [three-factor secant degrees above three times dimension at 6c4bb0a15](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/6c4bb0a15/results/three-factor-secant-degrees-above-three-times-dimension). All Frobenius/Briancon-Skoda ideal-power, homogeneous Noether normalization, homogenization/span reduction, Pfaffian degree/compression algebra, horizontal-strip content subtraction, signed-model omitted-bank growth, one-odd charging, region support/commutation, and `10/9` parameter-budget theorems are proved unconditionally; `two_odd_pfaffian_cost_bound`, `one_odd_cost_bound`, `above_three_W_bound`, `above_three_no_equation`, and `above_three_omega_ten_ninths` take narrow explicit interfaces (`StrictFixedRatioBound`, `TwoOddSpectralBridge`, `OneOddBranching`, `AboveThreeInterface`).

## Three-factor endpoint and compression rank (`SecantEndpoint`)

All names below live in namespace `SecantEndpoint`.

* **Section 2 compression-rank loss (`CompressionRank`):** proves unconditionally `gram_trace_le_compressionRank`, `prefix_compressionRank_le`, `compressionRank_le_two_mul_maxRank_sub_one`, `rank_two_compression_three_rowSpan`, `rank_four_compression_le_six`, `compressionRank_le_two_mul_maxRank_sub_two` (`u(L) <= 2*c(L) - 2` for `c(L) >= 3`), square/principal reduction, `three_mul_le_Na`, `Na_le_four_mul_sub_two`, and exact values `Na_one = 3`, `Na_two = 6`.
* **Section 4 smoothed potential and envelopes (`SmoothedPotential`, `Envelopes`):** proves unconditionally `exists_unique_threshold`, `optWeight_lipschitz`, `Phi_sandwich`, `Phi_drop_lower`, `abel_prefix_ratio`, `skew_prefix_rank_ratio`, `smooth_envelope_bound`, `strong_envelope_ge_five`, `endpoint_divergence`, `strong_degree_lower_mid`, `strong_degree_lower_high`, and `theta_linear_degrees`.
* **Section 5-6 limit assembly and converse (`LimitPrinciple`, `Converse`, `Matching`, `BlockSVD`, `ScaleBasic`, `ScaleLower`, `ScaleMinimum`, `ScaleVariation`, `SkewDouble`, `ProductVanishing`):** proves unconditionally `growth_bound_eq10`, `split_pair_averaging_bound`, `konig_matching_cover`, `exists_block_svd`, `congruence_scaling`, and `skew_pencil_pfaffian_vanish`; assembles `theorem_one` and `Pa_limsup_le` from `BoundedBlockPrinciple`, and `theorem_two` (`lim P_a(d)/d = N_a/2`) from `BoundedBlockPrinciple` and `SchurWeylHeightRealization`.
* **Section 7-8 transfer and border apolarity (`Transfer`, `BorderApolarity`):** proves unconditionally `M_le_two_mul_sub_two`, `two_mul_M_le_Na`, `derksen_makam_exterior_lower`, `eq18_transfer_price_bound`, `eq18_endpoint_scaling`, `fillingRank_three_ge_five`, `no_linear_threshold_full_border_apolarity`, `separation_full_vs_low_degree`, and `nonsaturated_homogeneous_ideal_witness`.

## Cubic threshold, directional budgets, and higher orders (`SecantCubic`)

All names below live in namespace `SecantCubic`.

### What remains conditional

`threshold_and_budgets_of_strips` in [Strip.lean](SecantCubic/Strip.lean) explicitly requires
`SelectedStripLimit κ`.
[HeadScore.lean](SecantCubic/HeadScore.lean) proves `Cut.Slot.FiniteEstimates.localLimit`,
and [MomentPencil.lean](SecantCubic/MomentPencil.lean) proves `Cut.LocalLimit.strips`.
The open step is `Cut.Slot.FiniteEstimates κ`. For the selected signed packets, one must:

1. Build the exchangeable source with the pair and single sectors. Show that retained
   counts are bounded by actual counts and lose a vanishing fraction in expectation.
   Bound the two-slot replacement test for distinct letters of the same color.
2. For each nonzero mixed determinant, exhibit a coefficient test on the specified head
   and prove `Controls` for the same test. This includes the residual split-pair estimate.
3. Under a fixed budget, prove `Tight`: the one-slot probability outside the retained
   alphabet tends to zero as the cutoff increases after the large-system limit.

These steps correspond to Sections 5, 6 and 8 of the [manuscript](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/6c4bb0a15/results/cubic-secant-equation-threshold-and-directional-budgets).
The audit checks the implications, not the missing premise.

### Finite reductions and analytic estimates

* [Selection.lean](SecantCubic/Selection.lean) chooses a nonzero word maximizing the sum of squared row populations over position-equivariant linear maps to no larger alphabets. Compression to the used coordinates and restriction to the chosen weight preserve the block conditions. `cubic_select` realizes the resulting state in [CubicLimit.lean](SecantCubic/CubicLimit.lean). This is a concrete extremal weight condition. `CubicState.selected_type` identifies the resulting Specht types.
* [RowExchange.lean](SecantCubic/RowExchange.lean) proves that a single raising operation between two distinct rows of weakly decreasing populations increases the score. This gives a coefficient identity for ordinary rows. [RowSpectrum.lean](SecantCubic/RowSpectrum.lean) sums these identities. The ordered central transposition sum acts on the selected form by the sum of squared row lengths minus the sum of squared column lengths. The mixed signed argument uses `SignedEmbedding` instead.
* [SmallHeight.lean](SecantCubic/SmallHeight.lean) first separates all three positions. Subset sums recover a repeated-color test with at most eight choices per slot. Iteration on the unused slots proves `cubic_packing`. For any fixed nonnegative integer `b`, a surviving partition has at most `floor(p/(b+1)) + 8b + 8(8b+1)^3(d+1)` blocks. Thus small heights permit termination in one step. The former `smallHeight` and `branch` inputs are unnecessary. The same argument gives the unconditional upper bound `Pa_cubic_linear` at fixed budget.
* [Superlinear.lean](SecantCubic/Superlinear.lean) gives an unconditional consequence in all three formats. For every integer `k ≥ 0`, when `d ≥ 1` and `r ≥ sufficientRatio(k) × d`, the minimum degree exceeds `k × r`. Consequently, if `r/d` tends to infinity, the minimum degree divided by `r` tends to infinity as well. This argument leaves the case of fixed ratio 2 open.
* [Strip.lean](SecantCubic/Strip.lean) proves Equation (6) uniformly over bounded horizontal strips by padding to three banks and normalizing both diagrams by the parent mass. This estimates the cost of a given strip. The transfer from minors still needs the projected count estimate in `Cut.Visible`.
* [CoxeterPerm.lean](SecantCubic/CoxeterPerm.lean), [YoungDiagram.lean](SecantCubic/YoungDiagram.lean), [YoungOrthogonal.lean](SecantCubic/YoungOrthogonal.lean), [YoungRep.lean](SecantCubic/YoungRep.lean), and [YoungIdempotents.lean](SecantCubic/YoungIdempotents.lean) build the self-contained representation theory of `S_N` needed for the signed model: Coxeter extension from adjacent transpositions, Young's lattice and strip content bounds, Young's orthogonal unitary representations and Jucys-Murphy diagonalization, Schur's lemma, matrix-coefficient orthogonality, `∑ |SYT μ|^2 = N!`, Peter-Weyl completeness and central idempotents, tensor-space height bounds and reverse isometric embeddings, exact star-square identities, and subset star-sum norm bounds.
* [QuantumDeFinetti.lean](SecantCubic/QuantumDeFinetti.lean) proves finite and nested quantum de Finetti theorems (`finite_quantum_de_finetti`, `nested_quantum_de_finetti`) via explicit informationally complete POVMs, multivariate Bernstein approximation on the simplex, collision estimates, and weak-* compactness.

### Section 4 in permutation coordinates

* [YoungPieri.lean](SecantCubic/YoungPieri.lean) gives an explicit branching equivalence, the prefix action, the suffix content sum, and both directions of the horizontal and vertical Pieri criteria. The nonzero vectors are `vTriv` and `vAlt`.
* [SignedEmbedding.lean](SecantCubic/SignedEmbedding.lean) removes the first `h` columns and then the first `h` rows. The normalized map `orbit` retains all permutations of the position labels, including different orderings within a class. A swap within a column acts by minus one, a swap within a row acts trivially, and a swap within the residual prefix acts by its Young matrix. The Gram identity accounts for all repeated labellings. `SignedFrame.prefix_casimir` records the intermediate content scalars.
* `full_strip_star` proves that the sum of exchanges between a full strip and **one** remaining position acts by the negative of the strip character. The proof excludes an extreme content by conjugating the subset star to a Jucys-Murphy matrix. Summing over any later class gives Equation (7) in `exists_signedColorEmbed_eq_seven`.
* [SignedInteractions.lean](SecantCubic/SignedInteractions.lean) proves self-adjointness, the one-sided class bound with its equality case, and the outgoing energy identity. On a unit vector obeying the signed laws and position symmetry, the squared error before division by `p²` for a letter of population `N_l` is at most `2N_l(2h+1) ≤ 2N(2h+1)`. Thus `eq_eight` proves the squared-norm version of (8) for `N ≤ 3p`, `p → ∞`, and `h/p → 0`, even for a varying ordinary letter. `SignedFrame.bundle_error_bound` derives the finite estimate directly for an embedded vector with permuted spectator coordinates.
* [ResidualEnergy.lean](SecantCubic/ResidualEnergy.lean) bounds the residual star energy by `s² + 2hN`, where `s` is the larger of the residual height and width. For a normalized embedded vector with position symmetry, the energy divided by `p²` tends to zero when `N ≤ 3p`, `h → ∞`, and `h/p → 0`. The corresponding normalized squared error for any sum of ordinary errors with coefficients of modulus at most one tends to zero under the stronger condition `h²/p → 0`.
* [SlotOrder.lean](SecantCubic/SlotOrder.lean) counts inversions between colors in different slots. The diagonal reordering is unitary. If the original adjacent exchange has the product of the within-color signs, its conjugate has sign `(-1)^(uv)` for total odd counts `u,v`.
* [JointSupport.lean](SecantCubic/JointSupport.lean) proves Parseval and simultaneous diagonalization of the prefix stars on permutation coordinates. For a suffix of length `m`, the squared error at each position after restricting to an ordered word is bounded by four times its single-letter error energy plus `6m²‖F‖²`. Given overlap at least `η ≥ 0` with a test vector of norm at most one, a total bound strictly below `δ²η²` gives a shared nonzero Fourier coordinate with every content within `δ` of its target.
* [SupportedStrip.lean](SecantCubic/SupportedStrip.lean) proves `word_horizontal_strip`. If the test vector is invariant under the adjacent suffix swaps, its nonzero Fourier row restricts to a nonzero invariant skew vector. The converse Pieri rule gives a horizontal strip with the joint content estimates and the exact sum identity for every function of the contents.
* [SpectralTransfer.lean](SecantCubic/SpectralTransfer.lean) proves `Strip.uniform_spectral` for the normalized contents of removed boxes, including columns with unbounded indices. `SelectedContentLimit.strips` reduces the remaining test to these contents. It still requires a proof of the pencil construction and survival of the tested tails. The finite ordered-word argument above works directly with content windows. It does not assert the general continuous functional-calculus statement (9).

### Selected multicolor states and count events

* [SelectedTypes.lean](SecantCubic/SelectedTypes.lean) proves `CubicState.selected_type` from the score maximum. The orbit calculation in `OrbitTypes` and strict dominance in `WeightOrder` apply with every other color fixed.
* [SelectedTail.lean](SecantCubic/SelectedTail.lean) proves `Cut.tail_of_support`. Apply the joint prefix projector before pinning a nonzero coefficient. The pinned form has the prescribed central types and the leading block is a horizontal strip in every color. Each surviving cover lifts through selection and pinning with its length unchanged.
* [ColorTransform.lean](SecantCubic/ColorTransform.lean) and [JointTail.lean](SecantCubic/JointTail.lean) use one Fourier coordinate for all colors. `Cut.Model.transfer` identifies the exact sum of every function of the removed contents. [ColorWord.lean](SecantCubic/ColorWord.lean) bounds the spectral error of an ordered word by single-letter errors before conditioning.
* [YoungPacket.lean](SecantCubic/YoungPacket.lean), [SignedProduct.lean](SecantCubic/SignedProduct.lean), [ModelSymmetry.lean](SecantCubic/ModelSymmetry.lean) and [Realization.lean](SecantCubic/Realization.lean) construct a normalized signed realization at every cutoff. Its residual tableaux remain explicit. The packet retains a nonzero component of the selected form. The signed product is isometric on the packet space, not necessarily injective on the original forms.
* [WordTransfer.lean](SecantCubic/WordTransfer.lean) and [CountTransfer.lean](SecantCubic/CountTransfer.lean) prove `Cut.count_transfer`. For fixed block size, cutoff tending to infinity and cutoff divided by degree tending to zero, any projected count event of squared mass bounded below gives a surviving selected tail of the required weight up to an arbitrarily small error. The assignment and packet may vary along the sequence.
* [MomentPencil.lean](SecantCubic/MomentPencil.lean) proves `Cut.LocalLimit.strips`. Given the local moments, Equation (11) bounds the density at every cutoff. Color projections commute with the positive square root of the singles corner. Removing the auxiliary indices converts a nonzero principal minor to a nonzero mixed determinant, and the trace equals twice the useful mass.
* [SlotSource.lean](SecantCubic/SlotSource.lean) traces discarded labels without adding cross terms. [CommonMixture.lean](SecantCubic/CommonMixture.lean) extracts one subsequence for all finite words and detects positive tests at support points.
* [PureSector.lean](SecantCubic/PureSector.lean) derives rank at most one and color separation from two-site tests. [CoefficientTests.lean](SecantCubic/CoefficientTests.lean) uses Fatou's lemma to force the limits of centered probes to vanish almost surely.
* [SlotMoments.lean](SecantCubic/SlotMoments.lean) constructs Equation (11) at one support point under `Tests`. [SlotTests.lean](SecantCubic/SlotTests.lean) derives the exchange and color tests from exact sector symmetries and bounds the mass test by one-slot erasure.
* [RowCounts.lean](SecantCubic/RowCounts.lean) derives the diagonal tests from retained counts by averaging over a second slot. Color separation handles the cross-color tests.
* [HeadScore.lean](SecantCubic/HeadScore.lean) bounds the head quadratic form below by the squared modulus of any selected product coefficient. `Projection.visible` transfers a positive coefficient to a projected count event under `Controls`.

### Theorem index

* **Unified cubic formats, polarization, and envelopes (`Format`, `Polarization`, `CubicPure`, `CubicProjection`, `CubicCertificate`, `CubicCover`, `Residual`, `Envelope`):** proves unconditionally polarization, orbit-stabilizer partition witnesses, `W_cubic_no_equation`, `cubic_elementary`, `alphaDeg_eq_succ_iff_budget_one`, the residual star-square and split-pair conjugation identities, and the exact broken polygonal envelope `polyF`, `jensen_blockCost`, `thresholdL_lt_two`, `polygonal_to_threshold`, `inversion_eventually`, and `endpoint_eventually`.
* **Compression rank, full substitution, and directional budget lower bounds (`PencilRank`, `ColoredPencil`, `SkewPencil`, `WeightedPrefix`, `FullSubstitution`, `DivisionAlgebra`, `DivisionElimination`, `CyclicField`, `CyclicBasis`, `CyclicProduct`, `BlowupImage`, `BlowupMatching`, `BlowupPath`, `SymmetricDoubling`, `SliceCoordinates`, `LinearMinor`, `Hodge`, `KoszulMinor`, `KoszulPacking`, `SymmetricKoszul`, `CubicKoszul`, `BudgetPfaffian`, `BudgetLower`):** proves unconditionally `compRank_le_two_mul_sub_two`, `H_ordinary_eq_Na`, `H_kappa_one = 3`, `H_kappa_two = 6`, `exists_reduced_H_kappa_maximizer`, `divisionRing_gaussian_elim`, `maxBlowupRank_dvd`, `full_substitution`, `direct_sum_skew_rank`, `cubic_below_two_construction`, `exists_budget_pfaffian_of_pencil`, `Pa_cubic_liminf_ge`, and `cubic_alpha_exact_below_three_halves`.
* **Higher-order exact range and all-order barrier (`HigherSpaces`, `HigherSingleton`, `TupleCard`, `VeroneseChart`, `HigherSegre`, `HigherVeronese`, `HigherOrder`, `HigherOdd`, `AllOrderBarrier`):** proves `segre_ge_four_asymptotic`, `veronese_ge_four_asymptotic`, `segre_odd_below_two` and `veronese_odd_below_two`. The abstract bounds `allOrder_W_bound` and `allOrder_barrier_eq21` take a growth hypothesis.
* **Main cubic assembly (`CubicLimit`):** proves `cubicProject_eq_zero_of_cubicBudget`, `CubicState.telescope_polyF`, and `cubic_alpha_theta_below_two` unconditionally, and assembles `polygonalBound_of_spectralLimit`, `Pa_cubic_limsup_le`, `cubic_alpha_gt_succ_above_three_halves`, `theorem_A`, and `theorem_B` from `CubicSpectralLimit`.

## Quantitative cubic endpoint rate (`SecantQuant`)

All names below live in namespace `SecantQuant`.

* **Section 1 thresholds and Gaussian algebra (`Thresholds`, `Gaussian`, `Main`):** proves unconditionally `delta_step_le_half`, `log_inv_delta_le`, `parseval_bound_le`, `tail_G_bound_le`, `halving_arm_step`, `halving_rank_induction`, `gaussian_product_positivity`, `gaussian_product_upper`, `gaussian_linear_bound`, `gaussian_matrix_energy_bound`, `gaussian_frobMoment_le`, `gaussNormSq_eq_polyGaussNormSq`, `wick_fourth_eq`, `wick_fourth_le`, `tail_ineq`, and `leading_singVal_sq_le`.
* **Sections 2-3 smoothed potential and scale separation (`Potential`, `ScaleSeparation`):** proves unconditionally `existsUnique_optThreshold`, `phiObj_strong_optimality`, `Phi_sandwich`, `optWeight_support_card_le`, `optWeight_eq_zero_of_ge_L`, `optWeight_lipschitz`, `potential_tail_drop`, `mul_hScale_eq`, `T0Param_eq`, `pigeonhole_stage`, `shapeContent_remove_first_row`, `shapeContent_remove_first_col`, `slot_failure_prob_bound`, `psd_discarded_trace_le_sqrt`, `markov_concentration_event`, and `good_event_eq8`.
* **Section 4 prefix summation and Pfaffian volume (`Prefix`, `GramBinet`, `GramLower`, `Inversions`, `TwoForm`, `ExteriorProduct`, `ExteriorPower`, `CrossBasic`, `Cross`, `CrossOne`, `PfaffianEmbedding`, `PfaffianPerm`, `PfaffianDuplicate`, `PfaffianBorder`, `PfaffianCayley`, `PfaffianSquares`, `PfaffianExp`, `Pfaffian`):** proves unconditionally `retained_rows_trace`, `prefix_summation_eq9`, `amgm_success_threshold`, `cauchy_binet_gram`, `gram_det_ge_of_orth_dist`, `bordered_det_pfaffian`, `det_eq_pfaffian_sq`, `sum_sq_pfaffian_sq_eq_det`, `sum_sq_pfaffian_le_exp`, and `pfaffian_volume_bound` (Eq. 10).
* **Sections 5-8 ordered norm, spectral transfer, counterexample, accounting, and assembly (`OrderedNorm`, `SpectralTransfer`, `Accounting`, `CubicSecant`, `Main`):** proves unconditionally `section5_factorial_ratio_le_one`, `gaussian_le_ordered_norm`, `pair_preservation_ratio_ge`, `split_pair_bracket_bound`, `section8_false_transfer_counterexample`, `spectral_gCutoff_lipschitz`, `duhamel_unitary_bound`, `fourier_cutoff_transfer`, `correct_order_support_inference`, `log_inv_delta_Hmax_le_U`, `log_log_p0_linear`, `endpoint_accounting_ineq`, `telescope_local_drop`, `telescoped_budget_le`, `eq1_specialization`, `cubic_polarization`, `cubic_partition_witness`, and `W_cubic_no_equation`; assembles `quant_W_bound` and `quant_endpoint_rate` (Theorem 1 Eq. 1) from `QuantLocalInterface`.

## Polynomial degree gap above `3d` (`SecantAboveThree`)

All names below live in namespace `SecantAboveThree`.

* **Section 1 Briancon-Skoda / Noether / Pfaffian reduction (`FrobeniusIdeal`, `NoetherNorm`, `Homogenize`, `Pfaffian`):** proves unconditionally `frobenius_ideal_power_charP`, `ideal_power_of_integral_rel_complex`, `homogeneous_noether_normalization`, `homogeneous_integral_relation`, `homogenize_power_integral`, `span_degree_reduction`, `pfaffian_span_cost_reduction`, `even_factor_compression`, `restricted_pfaffian_degree_le`, `restrictAllowed_pfaffianCoeff`, `restrictedPfaffianGen_finite_family`, and `exists_large_power_strict_ratio`; proves `two_odd_pfaffian_cost_bound` and `two_odd_pfaffian_span_bound` from `StrictFixedRatioBound` and `TwoOddSpectralBridge`.
* **Section 2 signed one-odd model and charging (`HorizontalStrip`, `SignedModel`, `OneOddGrowth`, `OneOddCharging`):** proves unconditionally `content_subtraction`, `missed_tallest_column`, `one_tall_bank_step_bound`, `one_odd_omitted_bank_bound`, `one_odd_three_bank_average`, `one_species_omitted_bank_bound`, `exists_nonzero_speciesProj`, `one_odd_charging_telescope`, and `one_tall_bank_charging_telescope`.
* **Section 3 regions, parameter budget, and main assembly (`Regions`, `Parameters`, `Main`):** proves unconditionally `region_X_exact_support`, `region_Y_exact_10`, `region_Z_zero_first`, `entirely_odd_singleton_bound`, `exists_maximal_allOdd_decomp`, `exists_region_XYZ_decomp`, `total_above_three_budget`, `excluded_degree_bound`, and `omega_ten_ninths_budget`; proves `one_odd_cost_bound` from `OneOddBranching`, and `above_three_W_bound`, `above_three_no_equation`, and `above_three_omega_ten_ninths` (`alpha_{floor(c*d)} = Omega_c(d^(10/9))` for `c > 3`) from `AboveThreeInterface`.

## Exact 2d fixed linear rank threshold (`SecantThreshold`)

All names below live in namespace `SecantThreshold`.

* **Section 5 skew-matrix rank inequality (unconditional):** `generic_pencil`, `maximal_compression`, `prefix_bound` (Eq. 12), `greedy_rows`, `principal_invertible`, `weighted_skew_rank` (Eq. 13), `extended_cap` (Eq. 11), `remove_aux`, and `Realization.truncation_witness` prove that any pointwise realization of Eq. (9) yields a finite exterior witness of odd weight strictly above `1 / (2 + eta)`.
* **Section 1 potential reduction and gradient estimate (unconditional):** `potential_cap`, `uniform_tail`, `State.telescope`, `State.zero_profile_step`, `W_no_equation`, `double_limit`, `above_two`, `pure_budget`, `pure_power_limsup`, and `gradient_estimate` (Eq. 3).
* **Sections 2 and 4 algebraic cores (unconditional):** `star_square` (Eq. 7 in any ring), `sector_unique`, `whole_pair_count`, and `split_conjugation` (exact two-stage split-pair conjugation identity).
* **Section 6 Koszul CAR construction (unconditional):** `Koszul.car`, `Koszul.commutator`, `Koszul.square_full`, `Koszul.Packing.equation`, and `below_two` construct explicit nonzero `MvPolynomial` equations of degree `O_c(d)` vanishing on `sigma_{floor(c*d)}` for every `0 < c < 2`.
* **Section 8 pure-power results:** `cubic_obstruction` proves unconditionally that nonzero `Killed b` annihilators exist at cubic degree `b^3 / 256` for every `b >= 16`. `G_homogeneous`, `G_budget`, `strassen_invertible`, `G_ne_zero`, `Q4_budget`, `dim_three_lower`, `vanish_order_sigma4`, and `dim_three_upper_of_div` are proved unconditionally; `dim_three_exact` gives exact `P_a(3) = floor(9*a/2)` conditional on `StrassenDivisibility`.
* **Main phase-transition assembly (`fixed_linear_rank_threshold`):** combines the unconditional Section 1, 5, and 6 theorems with the single explicit limit interface `SpectralDeFinettiLimit` to prove `LinearThreshold` (Eq. 1), `Superlinear` (`alpha_{floor(c*d)}/d -> infty` for every `c > 2`), and `LinearDegrees c` (for every `0 < c < 2`).

| Module | Key declarations |
| --- | --- |
| [Residual](SecantThreshold/Residual.lean) | `star_square`, `sector_unique`, `whole_pair_count`, `split_conjugation` |
| [Generic](SecantThreshold/Generic.lean) | `rank_minor`, `generic_pencil`, `maximal_compression` |
| [Compression](SecantThreshold/Compression.lean) | `range_projection`, `compression_trace`, `skew_dual_cap`, `prefix_bound` |
| [SkewRank](SecantThreshold/SkewRank.lean) | `row_rank`, `greedy_rows`, `principal_invertible`, `weighted_skew_rank` |
| [Auxiliary](SecantThreshold/Auxiliary.lean) | `extended_skew`, `extended_density`, `extended_cap`, `remove_aux` |
| [Truncation](SecantThreshold/Truncation.lean) | `Realization.corner_cap`, `Realization.weighted_limit`, `Realization.truncation_witness` |
| [Potential](SecantThreshold/Potential.lean) | `potential_cap`, `uniform_tail`, `State.telescope`, `State.zero_profile_step` |
| [Bounds](SecantThreshold/Bounds.lean) | `W_no_equation`, `double_limit`, `above_two`, `pure_budget`, `pure_power_limsup` |
| [Limit](SecantThreshold/Limit.lean) | `weighted_profile`, `limit_radius`, `SpectralDeFinettiLimit.flat_profiles`, `SpectralDeFinettiLimit.extraction`, `SpectralDeFinettiLimit.potential` |
| [Gradient](SecantThreshold/Gradient.lean) | `norm_support`, `Profile.radius`, `Profile.gradient`, `gradient_estimate` |
| [Exterior](SecantThreshold/Exterior.lean) | `Koszul.blade_card`, `Koszul.car`, `Koszul.anti_create`, `Koszul.degree_sum` |
| [Koszul](SecantThreshold/Koszul.lean) | `Koszul.commutator`, `Koszul.transfer_full`, `Koszul.square_full`, `Koszul.wedge_rank` |
| [Flattening](SecantThreshold/Flattening.lean) | `Koszul.Packing.pure_rank`, `Koszul.Packing.secant_rank`, `Koszul.Packing.specialized`, `Koszul.Packing.equation` |
| [Phase](SecantThreshold/Phase.lean) | `choose_ratio`, `packed_rank_gap`, `below_two` |
| [Annihilator](SecantThreshold/Annihilator.lean) | `annihilator_of_dimension_gap` |
| [PurePower](SecantThreshold/PurePower.lean) | `cubic_gap`, `exponential_ratio`, `cubic_obstruction` |
| [Direction](SecantThreshold/Direction.lean) | `Budget.mul`, `Budget.pow`, `det_line`, `mixedRows_zero`, `det_budget` |
| [Strassen](SecantThreshold/Strassen.lean) | `G_homogeneous`, `G_budget`, `strassen_invertible`, `G_ne_zero` |
| [DimThree](SecantThreshold/DimThree.lean) | `Q4_homogeneous`, `Q4_eval_witness`, `Q4_ne_zero`, `Q4_budget`, `dim_three_lower`, `vanish_order_sigma4`, `dim_three_upper_of_div`, `dim_three_exact` |
| [Main](SecantThreshold/Main.lean) | `fixed_linear_rank_threshold` |

## Three-bank and earlier results (`SecantDegree`)

Let `d : Fin 3 -> Nat` satisfy `d i <= D` for every bank. The predicate `NoEquation d r k` says that every degree-`k` homogeneous polynomial vanishing on the affine Zariski closure of sums of `r` pure tensors is zero.

* [`three_tensor_sixteen`](SecantDegree/TwoBank.lean) proves `NoEquation d r k` for `0 < D` and `16 * D * k <= r^2`. Both rank and degree are otherwise unrestricted.
* [`subdense_artinian`](SecantDegree/SubDense.lean) proves (3) in the polarized annihilator formulation. If `Diag univ f` and `Killed (a+1) f`, then `f = 0` for `p > max (48*D*a) (32^3*a^6)`. The projection version `subdense_project_zero` works on any active set of `p` slots.
* [`subdense_witness`](SecantDegree/SubDense.lean) proves (1). Every nonzero degree-`k` homogeneous polynomial has nonzero evaluation on a weighted sum of at most `48 D (1 + log k) + 40 k^(5/6)` pure tensors. The witness includes both the weights and the factors. Degree zero admits the empty sum.
* `subdense_no_equation` proves `NoEquation d r k` when `r` reaches that real bound. `subdense_six_fifths` gives the explicit sufficient conditions `k <= (r/80)^(6/5)` and `48 D (1 + log k) <= r/2`.
* **Quadratic three-tensor barrier (`SecantDegree.three_tensor`), matching dense upper bound (`SecantDegree.dense_upper_bound`, `SecantDegree.sharp_dense_cubic`), general tensor order (`SecantDegree.general_order`), Artinian directional-derivative bound (`SecantDegree.artinian`), and finite non-vacuity checks (`SecantDegree/Example.lean`)** remain unchanged and 100% unconditional.

| Module | Key declarations |
| --- | --- |
| [Energy](SecantDegree/Energy.lean) | `energy_eq`, `energy_pos`, `star_symmetric`, `spectral_bound` |
| [Grouped](SecantDegree/Grouped.lean) | `StarAction.head_bound`, `StarAction.tail_bound`, `StarAction.groupedJM` |
| [Projection](SecantDegree/Projection.lean) | `project_sym`, `project_selfAdjoint`, `project_energy`, `project_absorb`, `project_commute`, `Diag.project` |
| [Coset](SecantDegree/Coset.lean) | `coset` |
| [Regroup](SecantDegree/Regroup.lean) | `cut_full`, `label_card`, `regroup_bound` |
| [Growth](SecantDegree/Growth.lean) | `B_mono`, `tail_average`, `grow`, `cluster` |
| [Partition](SecantDegree/Partition.lean) | `Cover.certificate`, `Plan.extract`, `singletons` |
| [Power](SecantDegree/Power.lean) | `hist_count`, `hist_perm`, `hist_eval`, `power_test`, `symmetric_test` |
| [Polarization](SecantDegree/Polarization.lean) | `ml_perm`, `ml_span`, `pure_test`, `partition_witness`, `Plan.zero`, `killed_project`, `artinian` |
| [Polynomial](SecantDegree/Polynomial.lean) | `closure_iff`, `support_degree`, `polarization`, `exclude`, `elementary` |
| [Adaptive](SecantDegree/Adaptive.lean) | `cost_bound`, `residual`, `admissible`, `adaptive`, `general_order` |
| [ThreeTensor](SecantDegree/ThreeTensor.lean) | `three_site_B`, `adaptive_three`, `three_tensor` |
| [UpperBound](SecantDegree/UpperBound.lean) | `dense_upper_bound`, `sharp_dense_cubic` |
| [Example](SecantDegree/Example.lean) | `fmt222_no_eq_2_2`, `minor222_ne_zero`, `minor222_equation` |
| [TwoBank](SecantDegree/TwoBank.lean) | `omit_bank`, `project_two_bank`, `two_bank_tail_average`, `two_bank_grow`, `two_bank_cluster`, `two_bank_heights`, `two_bank_bounded`, `two_bank_cover`, `three_tensor_sixteen` |
| [Width](SecantDegree/Width.lean) | `swap_mem_cells`, `parity_mul`, `parity_swap`, `alternating_test`, `bank_mul`, `three_width` |
| [ShortBank](SecantDegree/ShortBank.lean) | `short_bank_dichotomy`, `short_bank_bound` |
| [SubDense](SecantDegree/SubDense.lean) | `short_height_bounds`, `three_width_arithmetic`, `subdense_height_bound`, `subdense_block_bound`, `subdense_project_zero`, `subdense_artinian`, `block_charge`, `harmonic_sum_bound`, `sixth_sum_bound`, `label_budget_bound`, `subdense_cover`, `subdense_witness_sum`, `subdense_witness`, `subdense_no_equation_sum`, `subdense_no_equation`, `subdense_six_fifths` |

## Reproduce

Run from this directory with the Mathlib cache in place. A fresh checkout can populate it once with `lake exe cache get`. The toolchain is Lean `v4.38.0-rc2` and `lake-manifest.json` pins Mathlib commit `bbbb05b640e11d0a3f7fbfa17418dee8d11a8e04`.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean Audit.lean
lake env lean AuditThreshold.lean
lake env lean AuditEndpoint.lean
lake env lean AuditCubic.lean
lake env lean AuditQuant.lean
lake env lean AuditAboveThree.lean
```

Each `Audit*.lean` script traverses all transitive dependencies of every declaration in its library namespace (including private and generated declarations), rejects any axiom outside `propext`, `Classical.choice`, and `Quot.sound`, and prints axiom reports for the declarations listed in that script.

| Audit script | Library | Modules | Audited theorems |
| --- | --- | ---: | ---: |
| [`Audit.lean`](Audit.lean) | `SecantDegree` | 18 | 98 |
| [`AuditThreshold.lean`](AuditThreshold.lean) | `SecantThreshold` | 20 | 102 |
| [`AuditEndpoint.lean`](AuditEndpoint.lean) | `SecantEndpoint` | 15 | 208 |
| [`AuditCubic.lean`](AuditCubic.lean) | `SecantCubic` | 85 | 579 |
| [`AuditQuant.lean`](AuditQuant.lean) | `SecantQuant` | 27 | 97 |
| [`AuditAboveThree.lean`](AuditAboveThree.lean) | `SecantAboveThree` | 11 | 162 |
| **Total** | **6 libraries** | **176** | **1,246** |
