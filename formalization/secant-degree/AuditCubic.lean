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

-- Branching, signed embeddings and uniform strip costs
#print axioms SecantCubic.YoungIdem.subset_star_conj
#print axioms SecantCubic.YoungPieri.SkewSYT.branchEquiv
#print axioms SecantCubic.YoungPieri.SkewSYT.yMatN_embedLeft_glue
#print axioms SecantCubic.YoungPieri.SkewSYT.suffix_jm_sum_eq_strip
#print axioms SecantCubic.YoungPieri.yMatN_embedRight_adjSwap_glue
#print axioms SecantCubic.YoungPieri.horizPieri_only_if
#print axioms SecantCubic.YoungPieri.vertPieri_only_if
#print axioms SecantCubic.YoungPieri.vTriv_ne_zero
#print axioms SecantCubic.YoungPieri.vAlt_ne_zero
#print axioms SecantCubic.YoungPieri.skewAdjMat_vTriv
#print axioms SecantCubic.YoungPieri.skewAdjMat_vAlt
#print axioms SecantCubic.SignedModel.peelDiag_step_contentSum
#print axioms SecantCubic.SignedModel.peelDiag_card_add_sum
#print axioms SecantCubic.SignedModel.peelRes_height_le
#print axioms SecantCubic.SignedModel.peelRes_width_le
#print axioms SecantCubic.SignedModel.full_strip_star
#print axioms SecantCubic.SignedModel.liftStrip_prefix
#print axioms SecantCubic.SignedModel.liftStrip_suffix
#print axioms SecantCubic.SignedModel.one_strip
#print axioms SecantCubic.SignedModel.block_card
#print axioms SecantCubic.SignedModel.prefix_type
#print axioms SecantCubic.SignedModel.chain
#print axioms SecantCubic.SignedModel.normalize_orbit
#print axioms SecantCubic.SignedModel.orbit_equivariant
#print axioms SecantCubic.SignedModel.orbit_isometry
#print axioms SecantCubic.SignedModel.signedFrame_of_chain
#print axioms SecantCubic.SignedModel.positions_card
#print axioms SecantCubic.SignedModel.SignedFrame.swap_character
#print axioms SecantCubic.SignedModel.SignedFrame.swap_residual
#print axioms SecantCubic.SignedModel.SignedFrame.one_position
#print axioms SecantCubic.SignedModel.SignedFrame.eq_seven
#print axioms SecantCubic.SignedModel.exists_signedColorEmbed_eq_seven
#print axioms SecantCubic.Strip.last_box
#print axioms SecantCubic.Strip.depth_profile
#print axioms SecantCubic.Strip.uniform_depth
#print axioms SecantCubic.Strip.uniform_spectral
#print axioms SecantCubic.SelectedContentLimit.strips

-- Signed class energies and transitive position tests
#print axioms SecantCubic.SignedModel.pairing_nonneg
#print axioms SecantCubic.SignedModel.pairing_zero
#print axioms SecantCubic.SignedModel.cross_adjoint
#print axioms SecantCubic.SignedModel.gap_eigen
#print axioms SecantCubic.SignedModel.gap_energy
#print axioms SecantCubic.SignedModel.classInter_cross
#print axioms SecantCubic.SignedModel.classInter_selfAdjoint
#print axioms SecantCubic.SignedModel.labels_disjoint
#print axioms SecantCubic.SignedModel.classInter_psd_bound
#print axioms SecantCubic.SignedModel.pairing_add
#print axioms SecantCubic.SignedModel.pairing_scale
#print axioms SecantCubic.SignedModel.pairing_sum
#print axioms SecantCubic.SignedModel.cross_energy
#print axioms SecantCubic.SignedModel.class_energy
#print axioms SecantCubic.SignedModel.interaction_symm
#print axioms SecantCubic.SignedModel.labels_pairwise
#print axioms SecantCubic.SignedModel.labels_biUnion
#print axioms SecantCubic.SignedModel.SignedFrame.laws
#print axioms SecantCubic.SignedModel.SignedLaws.scalar
#print axioms SecantCubic.SignedModel.SignedLaws.energy_le
#print axioms SecantCubic.SignedModel.star_test
#print axioms SecantCubic.SignedModel.outgoing_total
#print axioms SecantCubic.SignedModel.SignedLaws.total_le
#print axioms SecantCubic.SignedModel.SignedLaws.error_eq
#print axioms SecantCubic.SignedModel.SignedLaws.error_bound
#print axioms SecantCubic.SignedModel.TransitiveAt.outgoing_eq
#print axioms SecantCubic.SignedModel.eq_eight
#print axioms SecantCubic.SignedModel.SignedFrame.bundle_laws
#print axioms SecantCubic.SignedModel.SignedFrame.bundle_isometry
#print axioms SecantCubic.SignedModel.SignedFrame.bundle_transitive
#print axioms SecantCubic.SignedModel.SignedFrame.bundle_error_bound

-- Residual star estimates
#print axioms SecantCubic.SignedModel.exchange_norm
#print axioms SecantCubic.SignedModel.exchange_le
#print axioms SecantCubic.SignedModel.reverse_energy
#print axioms SecantCubic.SignedModel.star_total
#print axioms SecantCubic.SignedModel.TransitiveAt.star_eq
#print axioms SecantCubic.SignedModel.SignedFrame.bundle_star_sum
#print axioms SecantCubic.SignedModel.SignedFrame.bundle_prefix
#print axioms SecantCubic.SignedModel.SignedFrame.prefix_energy
#print axioms SecantCubic.SignedModel.SignedFrame.residual_total
#print axioms SecantCubic.SignedModel.SignedFrame.residual_bound
#print axioms SecantCubic.SignedModel.residual_limit
#print axioms SecantCubic.SignedModel.weighted_error_bound
#print axioms SecantCubic.SignedModel.weighted_error_limit

-- Simultaneous support and Fourier coordinates
#print axioms SecantCubic.YoungIdem.prefix_star_diagonal
#print axioms SecantCubic.SignedModel.star_test_all
#print axioms SecantCubic.SignedModel.energy_sq
#print axioms SecantCubic.SignedModel.partial_energy
#print axioms SecantCubic.SignedModel.energy_sub_le
#print axioms SecantCubic.SignedModel.restrict_energy
#print axioms SecantCubic.SignedModel.restrict_partial
#print axioms SecantCubic.SignedModel.joint_support
#print axioms SecantCubic.SignedModel.coeff_pairing
#print axioms SecantCubic.SignedModel.coeff_energy
#print axioms SecantCubic.SignedModel.fourier_prefix
#print axioms SecantCubic.SignedModel.coeff_prefix
#print axioms SecantCubic.SignedModel.coeff_error
#print axioms SecantCubic.SignedModel.word_error
#print axioms SecantCubic.SignedModel.word_joint_support

-- Horizontal support from suffix invariance
#print axioms SecantCubic.SignedModel.suffix_block
#print axioms SecantCubic.SignedModel.coeff_invariant
#print axioms SecantCubic.SignedModel.invariant_strip
#print axioms SecantCubic.SignedModel.word_horizontal_strip

-- Color-to-slot sign transport
#print axioms SecantCubic.SignedModel.SlotOrder.crossing_partition
#print axioms SecantCubic.SignedModel.SlotOrder.phase_sq
#print axioms SecantCubic.SignedModel.SlotOrder.adjacent_count
#print axioms SecantCubic.SignedModel.SlotOrder.adjacent_phase
#print axioms SecantCubic.SignedModel.SlotOrder.reorder_unitary
#print axioms SecantCubic.SignedModel.SlotOrder.reorder_adjacent

#print axioms SecantCubic.WordType.count_comp
#print axioms SecantCubic.WordType.cols_comp
#print axioms SecantCubic.WordType.cols_zero
#print axioms SecantCubic.WordType.cols_prefix
#print axioms SecantCubic.WordType.cols_total
#print axioms SecantCubic.WordType.diag_total
#print axioms SecantCubic.WordType.diag_zero
#print axioms SecantCubic.WordType.points_identity
#print axioms SecantCubic.WordType.points_strict
#print axioms SecantCubic.WordType.row_count
#print axioms SecantCubic.WordType.row_cols
#print axioms SecantCubic.WordType.column_sets
#print axioms SecantCubic.WordType.dominance
#print axioms SecantCubic.WordType.shape_of_points
#print axioms SecantCubic.WordType.height_le
#print axioms SecantCubic.WordType.packet_tensor
#print axioms SecantCubic.WordType.packet_word
#print axioms SecantCubic.WordType.packet_trace
#print axioms SecantCubic.WordType.packet_stabilizer
#print axioms SecantCubic.WordType.packet_orbit
#print axioms SecantCubic.WordType.move_to_rows
#print axioms SecantCubic.WordType.packet_shape
#print axioms SecantCubic.Selection.strand_replace
#print axioms SecantCubic.Selection.replace_strand
#print axioms SecantCubic.Selection.replace_twice
#print axioms SecantCubic.Selection.freeze_move
#print axioms SecantCubic.Selection.cols_strand
#print axioms SecantCubic.Selection.points_replace
#print axioms SecantCubic.Selection.Selected.shape
#print axioms SecantCubic.Selection.strand_move
#print axioms SecantCubic.Selection.single_move
#print axioms SecantCubic.Selection.central_slice
#print axioms SecantCubic.Selection.Selected.central_shape
#print axioms SecantCubic.Selection.colLen_injective
#print axioms SecantCubic.Selection.Selected.central_fixed
#print axioms SecantCubic.Selection.Transport.central
#print axioms SecantCubic.CubicState.diagram_cols
#print axioms SecantCubic.CubicState.selected_type
#print axioms SecantCubic.YoungIdem.matrixUnit_mul_rho
#print axioms SecantCubic.YoungIdem.unit_central
#print axioms SecantCubic.YoungIdem.unitRow_equivariant
#print axioms SecantCubic.YoungIdem.prefix_action
#print axioms SecantCubic.YoungIdem.young_central
#print axioms SecantCubic.YoungIdem.intertwiner_central
#print axioms SecantCubic.YoungIdem.prefix_unitRow
#print axioms SecantCubic.YoungIdem.unitRow_strip
#print axioms SecantCubic.YoungIdem.prefix_support_strip
#print axioms SecantCubic.Cut.mem_last
#print axioms SecantCubic.Cut.rest
#print axioms SecantCubic.Cut.last_card
#print axioms SecantCubic.Cut.fill_up
#print axioms SecantCubic.Cut.fill_front
#print axioms SecantCubic.Cut.pin_move
#print axioms SecantCubic.Cut.act_project
#print axioms SecantCubic.Cut.pin_inv
#print axioms SecantCubic.Cut.grow_cover
#print axioms SecantCubic.Cut.grow_block
#print axioms SecantCubic.Cut.pin_project
#print axioms SecantCubic.Cut.pin_list
#print axioms SecantCubic.Cut.length_le
#print axioms SecantCubic.Cut.slot_index
#print axioms SecantCubic.Cut.slot_prefix
#print axioms SecantCubic.Cut.slot_extend
#print axioms SecantCubic.Cut.prefix_central
#print axioms SecantCubic.Cut.suffix_fixed
#print axioms SecantCubic.Cut.typeMap_apply
#print axioms SecantCubic.Cut.lift_cover
#print axioms SecantCubic.Cut.projected_strip
#print axioms SecantCubic.Cut.pin_types
#print axioms SecantCubic.Cut.selectTypes_fixed
#print axioms SecantCubic.Cut.tail_of_image
#print axioms SecantCubic.Cut.tail_of_projection
#print axioms SecantCubic.Cut.tail_of_support
#print axioms SecantCubic.Cut.kernel_unitary
#print axioms SecantCubic.Cut.transform_inner
#print axioms SecantCubic.Cut.transform_mass
#print axioms SecantCubic.Cut.change_self
#print axioms SecantCubic.Cut.kernel_shift
#print axioms SecantCubic.Cut.transform_translate
#print axioms SecantCubic.Cut.transform_star
#print axioms SecantCubic.Cut.Model.row_action
#print axioms SecantCubic.Cut.Model.central
#print axioms SecantCubic.Cut.Model.prefix
#print axioms SecantCubic.Cut.Model.joint
#print axioms SecantCubic.Cut.column_sum
#print axioms SecantCubic.Cut.branch_sum
#print axioms SecantCubic.Cut.Model.supported_tail
#print axioms SecantCubic.Cut.defect_mass
#print axioms SecantCubic.Cut.Model.transfer
#print axioms SecantCubic.Cut.slice_translate
#print axioms SecantCubic.Cut.slice_mass
#print axioms SecantCubic.Cut.mask_energy
#print axioms SecantCubic.Cut.slice_test
#print axioms SecantCubic.Cut.slice_defect
#print axioms SecantCubic.Cut.test_error
#print axioms SecantCubic.Cut.regular_nonzero
#print axioms SecantCubic.Cut.columns_update
#print axioms SecantCubic.Cut.exists_packet
#print axioms SecantCubic.Cut.factor_gram
#print axioms SecantCubic.Cut.joint_gram
#print axioms SecantCubic.Cut.embed_inner
#print axioms SecantCubic.Cut.join_self
#print axioms SecantCubic.Cut.join_update
#print axioms SecantCubic.Cut.split_matrix
#print axioms SecantCubic.Cut.slice_embed
#print axioms SecantCubic.Cut.Packet.contract_action
#print axioms SecantCubic.Cut.positions_labels
#print axioms SecantCubic.Cut.Model.all_labels
#print axioms SecantCubic.Cut.Model.move
#print axioms SecantCubic.Cut.move_position
#print axioms SecantCubic.Cut.Model.transitive
#print axioms SecantCubic.Cut.Model.project_bound
#print axioms SecantCubic.Cut.unit_packet
#print axioms SecantCubic.Cut.realization
#print axioms SecantCubic.Cut.Realization.normalized
#print axioms SecantCubic.Cut.Realization.projected
#print axioms SecantCubic.Cut.regroup_slice
#print axioms SecantCubic.Cut.reindex_transitive
#print axioms SecantCubic.Cut.reindex_error
#print axioms SecantCubic.Cut.pairing_one
#print axioms SecantCubic.Cut.bundle_error
#print axioms SecantCubic.Cut.Realization.letter_bound
#print axioms SecantCubic.Cut.suffix_card
#print axioms SecantCubic.Cut.head_card
#print axioms SecantCubic.Cut.total_error
#print axioms SecantCubic.Cut.cap_limit
#print axioms SecantCubic.Cut.supported_word
#print axioms SecantCubic.Cut.center_odd
#print axioms SecantCubic.Cut.uniform_profile
#print axioms SecantCubic.Cut.uniform_center
#print axioms SecantCubic.Cut.uniform_word_weight
#print axioms SecantCubic.Cut.word_transfer
#print axioms SecantCubic.selected_transport

#print axioms SecantCubic.Cut.ways_pos
#print axioms SecantCubic.Cut.ways_card
#print axioms SecantCubic.Cut.perm_head
#print axioms SecantCubic.Cut.reorder_weight
#print axioms SecantCubic.Cut.reorder_event
#print axioms SecantCubic.Cut.fixed
#print axioms SecantCubic.Cut.shifted_pair
#print axioms SecantCubic.Cut.average_pair
#print axioms SecantCubic.Cut.projected_pair
#print axioms SecantCubic.Cut.count_bound
#print axioms SecantCubic.Cut.one_large
#print axioms SecantCubic.Cut.choose_order
#print axioms SecantCubic.Cut.count_overlap
#print axioms SecantCubic.Cut.count_transfer
#print axioms SecantCubic.Cut.partners
#print axioms SecantCubic.Cut.together
#print axioms SecantCubic.Cut.Moments.selfadj
#print axioms SecantCubic.Cut.Moments.factor
#print axioms SecantCubic.Cut.Moments.root_bank
#print axioms SecantCubic.Cut.Moments.corner_limit
#print axioms SecantCubic.Cut.Moments.corner_eq
#print axioms SecantCubic.Cut.Moments.cap
#print axioms SecantCubic.Cut.Moments.diag_limit
#print axioms SecantCubic.Cut.Moments.trace_eq
#print axioms SecantCubic.Cut.LocalLimit.strips

#print axioms SecantCubic.QuantumDeFinetti.partial_trace_eq
#print axioms SecantCubic.QuantumDeFinetti.entry_bound
#print axioms SecantCubic.QuantumDeFinetti.Nested.bounded
#print axioms SecantCubic.QuantumDeFinetti.Nested.common
#print axioms SecantCubic.QuantumDeFinetti.Nested.Term.continuous_complex
#print axioms SecantCubic.QuantumDeFinetti.Nested.Term.continuous
#print axioms SecantCubic.QuantumDeFinetti.Nested.Represents.limit
#print axioms SecantCubic.QuantumDeFinetti.Nested.Represents.detect
#print axioms SecantCubic.QuantumDeFinetti.Nested.Represents.vanish

#print axioms SecantCubic.QuantumDeFinetti.Source.keep_some
#print axioms SecantCubic.QuantumDeFinetti.Source.recover
#print axioms SecantCubic.QuantumDeFinetti.Source.joint_injective
#print axioms SecantCubic.QuantumDeFinetti.Source.separate
#print axioms SecantCubic.QuantumDeFinetti.Source.positive
#print axioms SecantCubic.QuantumDeFinetti.Source.trace_one
#print axioms SecantCubic.QuantumDeFinetti.Source.symmetric
#print axioms SecantCubic.QuantumDeFinetti.Source.split_word
#print axioms SecantCubic.QuantumDeFinetti.Source.retained
#print axioms SecantCubic.QuantumDeFinetti.Source.reduced
#print axioms SecantCubic.QuantumDeFinetti.Source.diagonal
#print axioms SecantCubic.QuantumDeFinetti.Source.mixture
#print axioms SecantCubic.QuantumDeFinetti.Source.raw_limits

#print axioms SecantCubic.QuantumDeFinetti.Kernel.psd
#print axioms SecantCubic.QuantumDeFinetti.Kernel.herm
#print axioms SecantCubic.QuantumDeFinetti.Kernel.diag
#print axioms SecantCubic.QuantumDeFinetti.Kernel.minor
#print axioms SecantCubic.QuantumDeFinetti.Kernel.column
#print axioms SecantCubic.QuantumDeFinetti.Kernel.pure
#print axioms SecantCubic.QuantumDeFinetti.Kernel.support_zero
#print axioms SecantCubic.QuantumDeFinetti.Kernel.cont
#print axioms SecantCubic.QuantumDeFinetti.Source.Law.two
#print axioms SecantCubic.QuantumDeFinetti.Source.Law.separate
#print axioms SecantCubic.QuantumDeFinetti.Source.Law.pure

#print axioms SecantCubic.QuantumDeFinetti.ae_zero_of_mean
#print axioms SecantCubic.QuantumDeFinetti.Source.Law.single
#print axioms SecantCubic.QuantumDeFinetti.Source.Law.joint_limit
#print axioms SecantCubic.QuantumDeFinetti.Source.Probe.continuous_eval
#print axioms SecantCubic.QuantumDeFinetti.Source.Probe.continuous
#print axioms SecantCubic.QuantumDeFinetti.Source.Probe.noise_limit
#print axioms SecantCubic.QuantumDeFinetti.Source.Probe.force

#print axioms SecantCubic.Cut.Slot.skew
#print axioms SecantCubic.Cut.Slot.colors
#print axioms SecantCubic.Cut.Slot.pair_addr
#print axioms SecantCubic.Cut.Slot.contract
#print axioms SecantCubic.Cut.Slot.row_eq
#print axioms SecantCubic.Cut.Slot.mass_eq
#print axioms SecantCubic.Cut.Slot.diagonal_sum
#print axioms SecantCubic.Cut.Slot.squares
#print axioms SecantCubic.Cut.Slot.cross
#print axioms SecantCubic.Cut.Slot.heads
#print axioms SecantCubic.Cut.Slot.boxes
#print axioms SecantCubic.Cut.Slot.row_converges
#print axioms SecantCubic.Cut.Slot.mass_converges
#print axioms SecantCubic.Cut.Slot.useful_eq
#print axioms SecantCubic.Cut.Slot.full_mass
#print axioms SecantCubic.Cut.Slot.alphabet_mono
#print axioms SecantCubic.Cut.Slot.Tests.extract

#print axioms SecantCubic.Cut.Slot.unique_tail
#print axioms SecantCubic.Cut.Slot.same_amplitude
#print axioms SecantCubic.Cut.Slot.Sectors.tests
#print axioms SecantCubic.Cut.Slot.mark_first
#print axioms SecantCubic.Cut.Slot.mark_second
#print axioms SecantCubic.Cut.Slot.joint_diagonal
#print axioms SecantCubic.Cut.Slot.noise_diagonal
#print axioms SecantCubic.Cut.Slot.label_injective
#print axioms SecantCubic.Cut.Slot.mass_weight
#print axioms SecantCubic.Cut.Slot.mass_response
#print axioms SecantCubic.Cut.Slot.mass_noise_le
#print axioms SecantCubic.Cut.Slot.Tight.mass

#print axioms SecantCubic.Cut.Slot.Sectors.banks
#print axioms SecantCubic.Cut.Slot.move_second
#print axioms SecantCubic.Cut.Slot.pair_bound
#print axioms SecantCubic.Cut.Slot.atRow_inj
#print axioms SecantCubic.Cut.Slot.row_weight
#print axioms SecantCubic.Cut.Slot.row_response
#print axioms SecantCubic.Cut.Slot.diagonal_noise_le
#print axioms SecantCubic.Cut.Slot.CountLaw.small
#print axioms SecantCubic.Cut.Slot.different_colors
#print axioms SecantCubic.Cut.Slot.finite_tests

#print axioms SecantCubic.Cut.Slot.gram_pos
#print axioms SecantCubic.Cut.Slot.gram_le
#print axioms SecantCubic.Cut.Slot.column_le
#print axioms SecantCubic.Cut.Slot.HeadTest.site_pos
#print axioms SecantCubic.Cut.Slot.HeadTest.score
#print axioms SecantCubic.Cut.Slot.HeadTest.select_le
#print axioms SecantCubic.Cut.Slot.HeadTest.score_pos
#print axioms SecantCubic.Cut.Slot.Projection.visible
#print axioms SecantCubic.Cut.Slot.FiniteEstimates.localLimit
