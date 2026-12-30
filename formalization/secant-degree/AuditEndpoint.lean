import SecantEndpoint

/- Include generated declarations when rejecting any extra axiom dependency. -/
open Lean in
run_cmd
  let env ← getEnv
  let mut names : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SecantEndpoint).isPrefixOf mod then
      names := names ++ data.constNames
  if names.isEmpty then throwError "No SecantEndpoint declarations found"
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

-- CompressionRank
#print axioms SecantEndpoint.rank_le_maxRank
#print axioms SecantEndpoint.exists_rank_eq_maxRank
#print axioms SecantEndpoint.maxRank_le_iff
#print axioms SecantEndpoint.maxRank_mono
#print axioms SecantEndpoint.maxRank_le_card_cols
#print axioms SecantEndpoint.maxRank_le_card_rows
#print axioms SecantEndpoint.maxRank_eq_zero_iff
#print axioms SecantEndpoint.mulVec_mem_imageSubspace
#print axioms SecantEndpoint.imageSubspace_le_iff
#print axioms SecantEndpoint.imageSubspace_mono_left
#print axioms SecantEndpoint.imageSubspace_mono_right
#print axioms SecantEndpoint.imageSubspace_bot
#print axioms SecantEndpoint.imageSubspace_sup
#print axioms SecantEndpoint.imageSubspace_inf_le
#print axioms SecantEndpoint.compressionRank_le
#print axioms SecantEndpoint.exists_compressionRank_eq
#print axioms SecantEndpoint.compressionRank_le_card_cols
#print axioms SecantEndpoint.compressionRank_le_card_rows
#print axioms SecantEndpoint.compressionRank_mono
#print axioms SecantEndpoint.rank_le_compressionCost
#print axioms SecantEndpoint.maxRank_le_compressionRank
#print axioms SecantEndpoint.compressionRank_eq_zero_iff
#print axioms SecantEndpoint.mem_transposeSpace
#print axioms SecantEndpoint.transposeSpace_transposeSpace
#print axioms SecantEndpoint.maxRank_transpose
#print axioms SecantEndpoint.finrank_dotAnnihilator_add
#print axioms SecantEndpoint.compressionRank_transpose
#print axioms SecantEndpoint.maxRank_mulSpace_le
#print axioms SecantEndpoint.compressionRank_mulSpace_le
#print axioms SecantEndpoint.mulSpace_mulSpace
#print axioms SecantEndpoint.mulSpace_one_one
#print axioms SecantEndpoint.maxRank_mulSpace_units
#print axioms SecantEndpoint.compressionRank_mulSpace_units
#print axioms SecantEndpoint.submatrixSpace_eq_mulSpace
#print axioms SecantEndpoint.maxRank_submatrixSpace_le
#print axioms SecantEndpoint.compressionRank_submatrixSpace_le
#print axioms SecantEndpoint.submatrixSpace_comp
#print axioms SecantEndpoint.maxRank_submatrixSpace_equiv
#print axioms SecantEndpoint.compressionRank_submatrixSpace_equiv
#print axioms SecantEndpoint.subspace_projection
#print axioms SecantEndpoint.gram_trace_le_compressionRank
#print axioms SecantEndpoint.prefix_compressionRank_le
#print axioms SecantEndpoint.exists_pivot_transform
#print axioms SecantEndpoint.block_lower_right_zero
#print axioms SecantEndpoint.block_schur_identities
#print axioms SecantEndpoint.maxRank_Q_add_R_le
#print axioms SecantEndpoint.compressionRank_le_add_Q
#print axioms SecantEndpoint.compressionRank_le_add_R
#print axioms SecantEndpoint.compressionRank_le_two_mul_maxRank_sub_one
#print axioms SecantEndpoint.compressionRank_le_two_mul_maxRank
#print axioms SecantEndpoint.compressionRank_eq_one_of_maxRank_eq_one
#print axioms SecantEndpoint.row_mem_jointRowSpan
#print axioms SecantEndpoint.jointRowSpan_le_iff
#print axioms SecantEndpoint.finrank_jointRowSpan_mulSpace_units
#print axioms SecantEndpoint.finrank_jointRowSpan_submatrixSpace_equiv
#print axioms SecantEndpoint.rank_one_varying_images_rowSpan
#print axioms SecantEndpoint.rank_two_compression_three_rowSpan
#print axioms SecantEndpoint.rank_four_compression_le_six
#print axioms SecantEndpoint.compressionRank_le_two_mul_maxRank_sub_two
#print axioms SecantEndpoint.exists_square_submatrix_compressionRank
#print axioms SecantEndpoint.exists_principal_submatrix_compressionRank
#print axioms SecantEndpoint.threeSetSkew_principal
#print axioms SecantEndpoint.threeSetSkew_equiv
#print axioms SecantEndpoint.achievableNa_of_threeSetSkew
#print axioms SecantEndpoint.achievableNa_zero
#print axioms SecantEndpoint.achievableNa_le_four_mul_sub_one
#print axioms SecantEndpoint.achievableNa_le_four_mul_sub_two
#print axioms SecantEndpoint.achievableNa_le_four_mul
#print axioms SecantEndpoint.achievableNa_coord_cap
#print axioms SecantEndpoint.Na_spec
#print axioms SecantEndpoint.le_Na_of_achievable
#print axioms SecantEndpoint.compressionRank_le_Na
#print axioms SecantEndpoint.Na_zero
#print axioms SecantEndpoint.Na_le_four_mul_sub_one
#print axioms SecantEndpoint.Na_le_four_mul_sub_two
#print axioms SecantEndpoint.three_mul_le_Na
#print axioms SecantEndpoint.Na_one
#print axioms SecantEndpoint.Na_two

-- SmoothedPotential
#print axioms SecantEndpoint.continuous_excessSum
#print axioms SecantEndpoint.antitone_excessSum
#print axioms SecantEndpoint.exists_unique_threshold
#print axioms SecantEndpoint.excessSum_threshold
#print axioms SecantEndpoint.threshold_unique
#print axioms SecantEndpoint.threshold_bounds
#print axioms SecantEndpoint.optWeight_nonneg
#print axioms SecantEndpoint.optWeight_sum
#print axioms SecantEndpoint.optWeight_onSimplex
#print axioms SecantEndpoint.normObj_sub_optWeight
#print axioms SecantEndpoint.normObj_le_optWeight
#print axioms SecantEndpoint.optWeight_unique
#print axioms SecantEndpoint.optWeight_lipschitz
#print axioms SecantEndpoint.potObj_eq_mul_normObj
#print axioms SecantEndpoint.potObj_le_Phi
#print axioms SecantEndpoint.Phi_unique_maximizer
#print axioms SecantEndpoint.Phi_mono
#print axioms SecantEndpoint.Phi_sandwich
#print axioms SecantEndpoint.Phi_drop_lower
#print axioms SecantEndpoint.abel_prefix_ratio
#print axioms SecantEndpoint.skew_prefix_rank_ratio

-- Envelopes
#print axioms SecantEndpoint.cTerm_pos
#print axioms SecantEndpoint.cPrimeTerm_pos
#print axioms SecantEndpoint.exists_min_cLam
#print axioms SecantEndpoint.cLam_pos
#print axioms SecantEndpoint.cLam_le
#print axioms SecantEndpoint.exists_min_cPrimeLam
#print axioms SecantEndpoint.cPrimeLam_pos
#print axioms SecantEndpoint.cPrimeLam_le
#print axioms SecantEndpoint.cTerm_ge_sq
#print axioms SecantEndpoint.cLam_ge_sq
#print axioms SecantEndpoint.smooth_envelope_bound
#print axioms SecantEndpoint.four_mul_div_lt_two
#print axioms SecantEndpoint.min_smooth_lt_two
#print axioms SecantEndpoint.cTerm_succ_sub
#print axioms SecantEndpoint.cLam_at_chord
#print axioms SecantEndpoint.chord_endpoints
#print axioms SecantEndpoint.cPrimeTerm_succ_sub
#print axioms SecantEndpoint.cPrimeLam_first_segment
#print axioms SecantEndpoint.cPrimeLam_at_chord
#print axioms SecantEndpoint.strong_envelope_ge_five
#print axioms SecantEndpoint.strongBound_lt_two
#print axioms SecantEndpoint.noEquation_zero
#print axioms SecantEndpoint.le_alphaDeg_of_noEquation
#print axioms SecantEndpoint.W_le_deg
#print axioms SecantEndpoint.endpointEnvelope_of_priceEnvelope
#print axioms SecantEndpoint.strongerEndpointEnvelope_of_priceEnvelope
#print axioms SecantEndpoint.endpoint_divergence
#print axioms SecantEndpoint.linear_degree_lower_bound
#print axioms SecantEndpoint.strong_degree_lower_mid
#print axioms SecantEndpoint.strong_degree_lower_high
#print axioms SecantEndpoint.theta_linear_degrees

-- LimitPrinciple
#print axioms SecantEndpoint.growth_bound_eq10
#print axioms SecantEndpoint.no_block_slot_cap
#print axioms SecantEndpoint.no_odd_slot_bound
#print axioms SecantEndpoint.splitPairFactor_eq_card_ratio
#print axioms SecantEndpoint.dotVec_self_nonneg
#print axioms SecantEndpoint.dotVec_cauchy_schwarz
#print axioms SecantEndpoint.dotVec_conjTranspose
#print axioms SecantEndpoint.split_pair_operator_bound
#print axioms SecantEndpoint.split_pair_averaging_bound
#print axioms SecantEndpoint.boundedBlock_mass_lower
#print axioms SecantEndpoint.Pa_le_of_killed
#print axioms SecantEndpoint.Pa_spec
#print axioms SecantEndpoint.Pa_limsup_le
#print axioms SecantEndpoint.local_assertion
#print axioms SecantEndpoint.telescope_statePhi
#print axioms SecantEndpoint.priceEnvelope_of_boundedBlock
#print axioms SecantEndpoint.theorem_one

-- Converse
#print axioms SecantEndpoint.matching_le_vertexCover
#print axioms SecantEndpoint.konig_matching_cover
#print axioms SecantEndpoint.exists_support_matching_of_compressionRank
#print axioms SecantEndpoint.isBlockDiag_one
#print axioms SecantEndpoint.isBlockDiag_mul
#print axioms SecantEndpoint.isBlockDiag_conjTranspose
#print axioms SecantEndpoint.isBlockDiag_smul
#print axioms SecantEndpoint.congruence_pairSupported
#print axioms SecantEndpoint.density_isBlockDiag
#print axioms SecantEndpoint.exists_block_svd
#print axioms SecantEndpoint.congruence_scaling
#print axioms SecantEndpoint.pfaffianSum_eq_zero_of_rank_lt
#print axioms SecantEndpoint.skew_pencil_pfaffian_vanish
#print axioms SecantEndpoint.Pa_liminf_ge
#print axioms SecantEndpoint.theorem_two

-- Transfer
#print axioms SecantEndpoint.achievableM_zero
#print axioms SecantEndpoint.achievableM_le_two_mul_sub_one
#print axioms SecantEndpoint.achievableM_le_two_mul_sub_two
#print axioms SecantEndpoint.achievableM_of_any
#print axioms SecantEndpoint.achievableM_bddAbove
#print axioms SecantEndpoint.M_spec
#print axioms SecantEndpoint.le_M_of_achievableM
#print axioms SecantEndpoint.le_M_of_space
#print axioms SecantEndpoint.M_le_two_mul_sub_one
#print axioms SecantEndpoint.M_le_two_mul_sub_two
#print axioms SecantEndpoint.self_le_M
#print axioms SecantEndpoint.M_zero
#print axioms SecantEndpoint.M_one
#print axioms SecantEndpoint.M_two
#print axioms SecantEndpoint.M_mono
#print axioms SecantEndpoint.skewDouble_skew
#print axioms SecantEndpoint.skewDouble_maxRank_le
#print axioms SecantEndpoint.compressionRank_skewDouble
#print axioms SecantEndpoint.two_mul_M_le_Na
#print axioms SecantEndpoint.wedgeMat_linear
#print axioms SecantEndpoint.wedgeGen_apply_eq
#print axioms SecantEndpoint.wedgeGen_norm_sq
#print axioms SecantEndpoint.wedgeGen_rowGram
#print axioms SecantEndpoint.wedgeGen_colGram
#print axioms SecantEndpoint.wedgeMat_rank_le
#print axioms SecantEndpoint.derksen_makam_exterior_lower
#print axioms SecantEndpoint.exists_M_ratio_gt
#print axioms SecantEndpoint.R_thresh_spec
#print axioms SecantEndpoint.R_thresh_le
#print axioms SecantEndpoint.M_ratio_le_of_lt_R_thresh
#print axioms SecantEndpoint.cTransferTerm_ge_half
#print axioms SecantEndpoint.eq18_transfer_price_bound
#print axioms SecantEndpoint.eq18_lower_bound
#print axioms SecantEndpoint.eq18_endpoint_scaling

-- BorderApolarity
#print axioms SecantEndpoint.card_chartVar
#print axioms SecantEndpoint.secant_equation_of_dim_lt
#print axioms SecantEndpoint.exists_not_mem_secant_of_dim_lt
#print axioms SecantEndpoint.fullBorderApolar_cube_pow
#print axioms SecantEndpoint.fillingRank_spec
#print axioms SecantEndpoint.fillingRank_le_cube
#print axioms SecantEndpoint.fillingRank_dim_lower
#print axioms SecantEndpoint.fillingRank_three_ge_five
#print axioms SecantEndpoint.no_linear_threshold_full_border_apolarity
#print axioms SecantEndpoint.lowDegreeApolarTest_of_fullBorderApolar
#print axioms SecantEndpoint.separation_full_vs_low_degree
#print axioms SecantEndpoint.nonsaturated_homogeneous_ideal_witness
