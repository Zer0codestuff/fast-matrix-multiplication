import SecantCubic

/- Include generated declarations when rejecting any extra axiom dependency. -/
open Lean in
run_cmd
  let env ← getEnv
  let mut names : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SecantCubic).isPrefixOf mod then
      names := names ++ data.constNames
  if names.isEmpty then throwError "No SecantCubic declarations found"
  let mut seen : NameSet := {}
  while !names.isEmpty do
    let name := names.back!
    names := names.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | throwError m!"Missing declaration {name}"
    if let .axiomInfo _ := info then
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError m!"Unexpected axiom {name}"
    for dep in info.getUsedConstantsAsSet do
      if !seen.contains dep then names := names.push dep

-- Format, Polarization, CubicPure, CubicProjection, CubicCertificate, CubicCover
#print axioms SecantCubic.CubicFormat.mult_pos
#print axioms SecantCubic.CubicFormat.sum_mult
#print axioms SecantCubic.CubicFormat.sum_remMult
#print axioms SecantCubic.CubicFormat.hX_waring
#print axioms SecantCubic.CubicFormat.hX_mixed
#print axioms SecantCubic.CubicFormat.hX_ordinary
#print axioms SecantCubic.CubicFormat.deletedColor_unique
#print axioms SecantCubic.cubicEquation_closure_iff
#print axioms SecantCubic.CubicBudget.mul
#print axioms SecantCubic.CubicBudget.pow
#print axioms SecantCubic.lt_alphaDeg_iff
#print axioms SecantCubic.alphaDeg_eq_coe_iff
#print axioms SecantCubic.cubicBudget_pderiv
#print axioms SecantCubic.hasBudgetForm_of_le
#print axioms SecantCubic.cubicEquation_of_budget_one
#print axioms SecantCubic.budget_one_of_cubicEquation
#print axioms SecantCubic.alphaDeg_eq_succ_iff_budget_one
#print axioms SecantCubic.span_pureTensor_eq_top
#print axioms SecantCubic.cubic_polarization
#print axioms SecantCubic.cubicEval_span
#print axioms SecantCubic.cubic_pure_test
#print axioms SecantCubic.cubicProject_idem
#print axioms SecantCubic.cubicProject_commute
#print axioms SecantCubic.cubicProject_absorb
#print axioms SecantCubic.cubicProject_selfAdjoint
#print axioms SecantCubic.CubicCover.certificate
#print axioms SecantCubic.cubic_partition_witness
#print axioms SecantCubic.cubicSurvives_self
#print axioms SecantCubic.W_cubic_spec
#print axioms SecantCubic.W_cubic_le
#print axioms SecantCubic.W_cubic_zero
#print axioms SecantCubic.W_cubic_le_p
#print axioms SecantCubic.W_cubic_no_equation
#print axioms SecantCubic.cubic_elementary

-- Residual
#print axioms SecantCubic.sector_unique_cubic
#print axioms SecantCubic.cubic_whole_pair_count
#print axioms SecantCubic.splitPairFactor_waring
#print axioms SecantCubic.splitPairFactor_mixed
#print axioms SecantCubic.splitPairFactor_ordinary
#print axioms SecantCubic.skew_odd_marginal
#print axioms SecantCubic.split_conjugation_same_color
#print axioms SecantCubic.outgoing_swap_braid

-- Envelope
#print axioms SecantCubic.polyF_le_blockCost
#print axioms SecantCubic.rational_le_polyF
#print axioms SecantCubic.polyF_supporting_line
#print axioms SecantCubic.polyF_convexOn
#print axioms SecantCubic.polyF_strictAnti
#print axioms SecantCubic.polyF_gt_half
#print axioms SecantCubic.jensen_blockCost
#print axioms SecantCubic.thresholdL_lt_two
#print axioms SecantCubic.threshold_from_polyF
#print axioms SecantCubic.polygonal_to_threshold
#print axioms SecantCubic.thresholdL_lt_of_mid
#print axioms SecantCubic.thresholdL_lt_of_high
#print axioms SecantCubic.inversion_eventually
#print axioms SecantCubic.endpoint_eventually

-- PencilRank, ColoredPencil, SkewPencil, WeightedPrefix
#print axioms SecantCubic.compRank_eq_card_iff_noShrunk
#print axioms SecantCubic.frobenius_compRank_bound
#print axioms SecantCubic.exists_square_submatrix_compRank
#print axioms SecantCubic.exists_principal_submatrix_compRank
#print axioms SecantCubic.compRank_le_two_mul_sub_one
#print axioms SecantCubic.compRank_le_two_mul_sub_two
#print axioms SecantCubic.compRank_le_H_kappa
#print axioms SecantCubic.H_ordinary_eq_Na
#print axioms SecantCubic.H_le_waring
#print axioms SecantCubic.H_kappa_bounds
#print axioms SecantCubic.H_kappa_zero
#print axioms SecantCubic.H_kappa_one
#print axioms SecantCubic.H_kappa_two
#print axioms SecantCubic.exists_reduced_H_kappa_maximizer
#print axioms SecantCubic.weighted_prefix_ineq

-- FullSubstitution, DivisionAlgebra, Cyclic*, Blowup*, SymmetricDoubling
#print axioms SecantCubic.divisionRing_gaussian_elim
#print axioms SecantCubic.maxBlowupRank_dvd
#print axioms SecantCubic.Cyclic.cyclicEmbed_noZeroDiv
#print axioms SecantCubic.Cyclic.Bmat_span_eq_top
#print axioms SecantCubic.noShrunk_blowup
#print axioms SecantCubic.hall_matching_of_no_shrunk
#print axioms SecantCubic.terminal_escape
#print axioms SecantCubic.full_substitution
#print axioms SecantCubic.symmetric_doubling_rank
#print axioms SecantCubic.direct_sum_skew_rank

-- Koszul, BudgetPfaffian, BudgetLower
#print axioms SecantCubic.equation_from_linear_matrix
#print axioms SecantCubic.hodge_conjugate_contract
#print axioms SecantCubic.symKoszulSlice_symmetric
#print axioms SecantCubic.symKoszulBlock_rank
#print axioms SecantCubic.koszul_witness_rank
#print axioms SecantCubic.koszul_pure_rank
#print axioms SecantCubic.koszul_equation
#print axioms SecantCubic.cubic_koszul_finite
#print axioms SecantCubic.cubic_below_two_construction
#print axioms SecantCubic.pfaffianSum_isHomogeneous
#print axioms SecantCubic.pfaffianSum_ne_zero_of_skew_det_ne_zero
#print axioms SecantCubic.pfaffianSum_line_degree_le
#print axioms SecantCubic.exists_slice_tensor
#print axioms SecantCubic.hasBudgetForm_deg_le
#print axioms SecantCubic.Pa_cubic_spec
#print axioms SecantCubic.hasBudgetForm_iff_le_Pa_cubic
#print axioms SecantCubic.Pa_cubic_zero
#print axioms SecantCubic.alphaDeg_eq_succ_iff_Pa_cubic
#print axioms SecantCubic.exists_budget_pfaffian_of_pencil
#print axioms SecantCubic.Pa_cubic_liminf_ge
#print axioms SecantCubic.cubic_alpha_exact_below_three_halves

-- HigherOrder, HigherOdd, AllOrderBarrier
#print axioms SecantCubic.segre_elementary
#print axioms SecantCubic.veronese_elementary
#print axioms SecantCubic.span_veronesePure_eq_top
#print axioms SecantCubic.span_affine_veroneseTwo_eq_top
#print axioms SecantCubic.segre_ge_four_exact
#print axioms SecantCubic.segre_ge_four_asymptotic
#print axioms SecantCubic.segre_even_exact
#print axioms SecantCubic.veronese_flattening_exact
#print axioms SecantCubic.veronese_even_exact
#print axioms SecantCubic.veronese_ge_four_exact
#print axioms SecantCubic.veronese_ge_four_asymptotic
#print axioms SecantCubic.card_monotoneTuple_eq_choose
#print axioms SecantCubic.segre_odd_koszul_finite
#print axioms SecantCubic.segre_odd_below_two
#print axioms SecantCubic.veronese_odd_koszul_finite
#print axioms SecantCubic.veronese_odd_below_two
#print axioms SecantCubic.allOrder_growth_sufficient
#print axioms SecantCubic.allOrder_W_bound
#print axioms SecantCubic.allOrder_barrier_eq21
#print axioms SecantCubic.allOrder_dense_annihilator

-- CubicLimit (Theorem A and Theorem B assembly)
#print axioms SecantCubic.cubicProject_eq_zero_of_cubicBudget
#print axioms SecantCubic.CubicState.telescope_polyF
#print axioms SecantCubic.cubicCutoff_compRank_le_H_kappa
#print axioms SecantCubic.cubic_extraction
#print axioms SecantCubic.polygonalBound_of_spectralLimit
#print axioms SecantCubic.Pa_cubic_limsup_le
#print axioms SecantCubic.cubic_alpha_theta_below_two
#print axioms SecantCubic.cubic_alpha_gt_succ_above_three_halves
#print axioms SecantCubic.theorem_A
#print axioms SecantCubic.theorem_B

-- Finite selection, small-height partitions, row exchanges and strip estimates
#print axioms SecantCubic.SmallHeight.site_card
#print axioms SecantCubic.cubic_cluster
#print axioms SecantCubic.cubic_packing
#print axioms SecantCubic.Selection.Transport.inv
#print axioms SecantCubic.Selection.Transport.project
#print axioms SecantCubic.Selection.Transport.survives
#print axioms SecantCubic.Selection.rows_act
#print axioms SecantCubic.Selection.rows_total
#print axioms SecantCubic.Selection.rows_le
#print axioms SecantCubic.Selection.heights_total
#print axioms SecantCubic.Selection.score_bound
#print axioms SecantCubic.Selection.reduced_apply
#print axioms SecantCubic.Selection.reduced_rows
#print axioms SecantCubic.Selection.reduced_heights
#print axioms SecantCubic.Selection.select
#print axioms SecantCubic.Selection.Selected.row_sum_zero
#print axioms SecantCubic.Selection.Selected.row_sum_ne
#print axioms SecantCubic.Selection.score_eq
#print axioms SecantCubic.Selection.setAt_move
#print axioms SecantCubic.Selection.score_raise
#print axioms SecantCubic.Selection.Selected.row_exchange
#print axioms SecantCubic.Selection.Selected.row_interaction
#print axioms SecantCubic.Strip.pad_emb
#print axioms SecantCubic.Strip.subset
#print axioms SecantCubic.Strip.absent
#print axioms SecantCubic.Strip.powers
#print axioms SecantCubic.Strip.off
#print axioms SecantCubic.Strip.radius
#print axioms SecantCubic.Strip.mass_bound
#print axioms SecantCubic.Strip.drop
#print axioms SecantCubic.Strip.changes_card
#print axioms SecantCubic.Strip.scaled_profile
#print axioms SecantCubic.Strip.scaled_drop
#print axioms SecantCubic.Strip.gradient
#print axioms SecantCubic.Strip.uniform
#print axioms SecantCubic.SelectedStripLimit.positive
#print axioms SecantCubic.threshold_and_budgets_of_strips
#print axioms SecantCubic.Pa_cubic_linear
#print axioms SecantCubic.cubic_smallHeight
#print axioms SecantCubic.cubic_smallHeight_finish
#print axioms SecantCubic.cubic_select

-- Ordered central transposition sum on selected weights
#print axioms SecantCubic.Selection.transpose_eq
#print axioms SecantCubic.Selection.interaction_comm
#print axioms SecantCubic.Selection.Selected.interaction_eq
#print axioms SecantCubic.Selection.central_eq
#print axioms SecantCubic.Selection.Selected.central_eigen
#print axioms SecantCubic.Selection.content_formula
#print axioms SecantCubic.Selection.Selected.content

-- Unconditional exclusion when the ratio grows
#print axioms SecantCubic.cubic_no_equation_packing
#print axioms SecantCubic.cubic_alpha_gt_multiple
#print axioms SecantCubic.cubic_alpha_superlinear

-- Coxeter presentation, Young diagrams, Young's orthogonal form, Peter-Weyl idempotents
#print axioms SecantCubic.CoxeterPerm.perm_induction_adjSwap
#print axioms SecantCubic.CoxeterPerm.extend
#print axioms SecantCubic.CoxeterPerm.extend_adjSwap
#print axioms SecantCubic.CoxeterPerm.extend_unique
#print axioms SecantCubic.YD.peelCol_contentSum
#print axioms SecantCubic.YD.peelRow_contentSum
#print axioms SecantCubic.YD.addable_content_inj
#print axioms SecantCubic.YD.card_addableCorners
#print axioms SecantCubic.YD.diamond_upper_iff_lower
#print axioms SecantCubic.YD.vertStrip_content_le
#print axioms SecantCubic.YD.horizStrip_content_ge
#print axioms SecantCubic.YoungOrth.adjMat_sq
#print axioms SecantCubic.YoungOrth.adjMat_comm
#print axioms SecantCubic.YoungOrth.adjMat_braid
#print axioms SecantCubic.YoungOrth.yMat_mul
#print axioms SecantCubic.YoungOrth.yMat_adjSwap
#print axioms SecantCubic.YoungOrth.jmMat_eq_diagonal
#print axioms SecantCubic.YoungOrth.totalTransp_eq_contentSum
#print axioms SecantCubic.YoungOrth.content_vector_injective
#print axioms SecantCubic.YoungOrth.exists_swap_dec_lexInv
#print axioms SecantCubic.YoungRep.yMatN_unitary_left
#print axioms SecantCubic.YoungRep.intertwiner_eq_zero
#print axioms SecantCubic.YoungRep.intertwiner_eq_smul_one
#print axioms SecantCubic.YoungRep.yMatN_orthogonality
#print axioms SecantCubic.YoungRep.card_SYT_branching
#print axioms SecantCubic.YoungRep.sum_card_SYT_sq
#print axioms SecantCubic.YoungIdem.fourierMat_mul_conjTranspose
#print axioms SecantCubic.YoungIdem.sum_charN_eq_delta
#print axioms SecantCubic.YoungIdem.matrixUnit_mul
#print axioms SecantCubic.YoungIdem.centralIdem_comm
#print axioms SecantCubic.YoungIdem.centralIdem_mul
#print axioms SecantCubic.YoungIdem.sum_centralIdem
#print axioms SecantCubic.YoungIdem.height_le_of_centralIdem_ne_zero
#print axioms SecantCubic.YoungIdem.exists_embed_of_height_le
#print axioms SecantCubic.YoungIdem.sum_star_sq_eq
#print axioms SecantCubic.YoungIdem.subset_star_norm_sq_le

-- Finite and nested quantum de Finetti
#print axioms SecantCubic.QuantumDeFinetti.exists_weakStar_measure_limit
#print axioms SecantCubic.QuantumDeFinetti.sum_povmE
#print axioms SecantCubic.QuantumDeFinetti.povmE_posSemidef
#print axioms SecantCubic.QuantumDeFinetti.multi_entry_eq_sum_trace_povmE
#print axioms SecantCubic.QuantumDeFinetti.bernstein_tendsto_uniform
#print axioms SecantCubic.QuantumDeFinetti.collision_bound
#print axioms SecantCubic.QuantumDeFinetti.finite_quantum_de_finetti
#print axioms SecantCubic.QuantumDeFinetti.nested_quantum_de_finetti
