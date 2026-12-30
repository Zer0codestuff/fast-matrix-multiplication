import SecantQuant

/- Include generated declarations when rejecting any extra axiom dependency. -/
open Lean in
run_cmd
  let env ← getEnv
  let mut names : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SecantQuant).isPrefixOf mod then
      names := names ++ data.constNames
  if names.isEmpty then throwError "No SecantQuant declarations found"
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

-- Thresholds
#print axioms SecantQuant.delta_step_le_half
#print axioms SecantQuant.delta_antitone
#print axioms SecantQuant.log_inv_delta_le
#print axioms SecantQuant.parseval_bound_le
#print axioms SecantQuant.tail_G_bound_le
#print axioms SecantQuant.halving_arm_step

-- Gaussian
#print axioms SecantQuant.gaussian_product_positivity
#print axioms SecantQuant.gaussian_product_upper
#print axioms SecantQuant.gaussian_linear_bound
#print axioms SecantQuant.gaussian_matrix_energy_bound
#print axioms SecantQuant.gaussian_frobMoment_le
#print axioms SecantQuant.gaussNormSq_eq_polyGaussNormSq
#print axioms SecantQuant.wick_fourth_eq
#print axioms SecantQuant.trace_sq_le_trace_of_posSemidef_le_one
#print axioms SecantQuant.wick_fourth_le
#print axioms SecantQuant.tail_ineq
#print axioms SecantQuant.leading_singVal_sq_le

-- Potential
#print axioms SecantQuant.existsUnique_optThreshold
#print axioms SecantQuant.phiObj_strong_optimality
#print axioms SecantQuant.phiObj_le_Phi
#print axioms SecantQuant.Phi_sandwich
#print axioms SecantQuant.Phi_mono
#print axioms SecantQuant.optWeight_support_card_le
#print axioms SecantQuant.optWeight_eq_zero_of_ge_L
#print axioms SecantQuant.optWeight_lipschitz
#print axioms SecantQuant.potential_tail_drop

-- ScaleSeparation
#print axioms SecantQuant.mul_hScale_eq
#print axioms SecantQuant.T0Param_eq
#print axioms SecantQuant.pigeonhole_stage
#print axioms SecantQuant.weighted_stage_cut
#print axioms SecantQuant.shapeContent_remove_first_row
#print axioms SecantQuant.shapeContent_remove_first_col
#print axioms SecantQuant.slot_failure_prob_bound
#print axioms SecantQuant.psd_discarded_trace_le_sqrt
#print axioms SecantQuant.markov_concentration_event
#print axioms SecantQuant.good_event_eq8

-- Prefix
#print axioms SecantQuant.retained_rows_trace
#print axioms SecantQuant.prefix_summation_eq9
#print axioms SecantQuant.amgm_success_threshold

-- Gram & Pfaffian calculus
#print axioms SecantQuant.cauchy_binet_gram
#print axioms SecantQuant.gram_det_ge_of_orth_dist
#print axioms SecantQuant.wedge_assoc
#print axioms SecantQuant.wedge_comm_of_even
#print axioms SecantQuant.extExp_add
#print axioms SecantQuant.extExp_crossForm_univ
#print axioms SecantQuant.twoForm_eq_zero_of_card_ne
#print axioms SecantQuant.twoForm_pair
#print axioms SecantQuant.pfaffian_submatrix_perm
#print axioms SecantQuant.pfaffian_submatrix_perm_univ
#print axioms SecantQuant.pfaffian_submatrix_inj
#print axioms SecantQuant.pfaffian_eq_zero_of_duplicate_row
#print axioms SecantQuant.bordered_det_pfaffian
#print axioms SecantQuant.det_eq_pfaffian_sq
#print axioms SecantQuant.sum_sq_pfaffian_sq_eq_det
#print axioms SecantQuant.sum_sq_pfaffian_le_exp
#print axioms SecantQuant.pfaffian_volume_bound

-- OrderedNorm
#print axioms SecantQuant.section5_factorial_ratio_le_one
#print axioms SecantQuant.gaussian_le_ordered_norm
#print axioms SecantQuant.pair_preservation_ratio_ge
#print axioms SecantQuant.split_pair_bracket_bound
#print axioms SecantQuant.split_pair_xi_p_ge_four

-- SpectralTransfer
#print axioms SecantQuant.jmSwapSum_jmDir
#print axioms SecantQuant.pTOp_idempotent
#print axioms SecantQuant.pTOp_symmetric
#print axioms SecantQuant.selectLast_symLast_comm
#print axioms SecantQuant.pTOp_closed_form
#print axioms SecantQuant.pTOp_symLast_comm
#print axioms SecantQuant.section8_false_transfer_counterexample
#print axioms SecantQuant.gCutoff_lipschitz
#print axioms SecantQuant.spectral_lipschitz
#print axioms SecantQuant.spectral_gCutoff_lipschitz
#print axioms SecantQuant.duhamel_unitary_bound
#print axioms SecantQuant.fourier_cutoff_transfer
#print axioms SecantQuant.correct_order_support_inference

-- Accounting
#print axioms SecantQuant.log_inv_delta_Hmax_le_U
#print axioms SecantQuant.log_log_p0_linear
#print axioms SecantQuant.endpoint_accounting_ineq
#print axioms SecantQuant.telescope_local_drop
#print axioms SecantQuant.telescoped_budget_le
#print axioms SecantQuant.eq1_specialization

-- CubicSecant
#print axioms SecantQuant.cubicEquation_closure_iff
#print axioms SecantQuant.lt_alphaDeg_iff
#print axioms SecantQuant.le_alphaDeg_of_noEquation
#print axioms SecantQuant.cubicProject_singleton
#print axioms SecantQuant.cubicSurvives_self
#print axioms SecantQuant.cubic_polarization
#print axioms SecantQuant.cubicEval_span
#print axioms SecantQuant.cubic_partition_witness
#print axioms SecantQuant.W_cubic_spec
#print axioms SecantQuant.W_cubic_le
#print axioms SecantQuant.W_cubic_zero
#print axioms SecantQuant.W_cubic_le_p
#print axioms SecantQuant.W_cubic_no_equation
#print axioms SecantQuant.cubic_elementary

-- Main
#print axioms SecantQuant.halving_rank_induction
#print axioms SecantQuant.quant_W_bound
#print axioms SecantQuant.quant_endpoint_rate
