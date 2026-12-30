import SecantAboveThree

/- Include generated declarations when rejecting any extra axiom dependency. -/
open Lean in
run_cmd
  let env ← getEnv
  let mut names : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SecantAboveThree).isPrefixOf mod then
      names := names ++ data.constNames
  if names.isEmpty then throwError "No SecantAboveThree declarations found"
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

-- FrobeniusIdeal
#print axioms SecantAboveThree.pow_mem_ideal_pow_of_integral_rel
#print axioms SecantAboveThree.pigeonhole_floor_sum
#print axioms SecantAboveThree.ideal_span_pow_eq
#print axioms SecantAboveThree.prod_pow_mem_ideal_pow
#print axioms SecantAboveThree.mem_ideal_pow_explicit
#print axioms SecantAboveThree.frobenius_ideal_power_charP
#print axioms SecantAboveThree.int_isJacobsonRing
#print axioms SecantAboveThree.exists_prime_char_quotient
#print axioms SecantAboveThree.homogeneousComponent_mul_homogeneous
#print axioms SecantAboveThree.homPowBasis_isHomogeneous
#print axioms SecantAboveThree.homogeneous_mem_ideal_pow_iff_span
#print axioms SecantAboveThree.ideal_power_of_integral_rel_complex

-- NoetherNorm
#print axioms SecantAboveThree.prod_pow_isHomogeneous
#print axioms SecantAboveThree.aeval_homogeneous_isHomogeneous
#print axioms SecantAboveThree.homogeneousComponent_adjoin_mem_ideal_pow
#print axioms SecantAboveThree.homogeneous_alg_dep
#print axioms SecantAboveThree.homogeneous_noether_step
#print axioms SecantAboveThree.homogeneous_noether_normalization
#print axioms SecantAboveThree.homogeneous_integral_relation

-- Homogenize
#print axioms SecantAboveThree.prodSpan_mono
#print axioms SecantAboveThree.prodSpan_mul
#print axioms SecantAboveThree.prodSpan_prod
#print axioms SecantAboveThree.monomial_mem_prodSpan_vars
#print axioms SecantAboveThree.homogeneous_mem_prodSpan_vars
#print axioms SecantAboveThree.degree_le_of_pow_mem_prodSpan
#print axioms SecantAboveThree.homGen_isHomogeneous
#print axioms SecantAboveThree.homogenize_power_integral
#print axioms SecantAboveThree.dehom_rename_some
#print axioms SecantAboveThree.dehom_homGen
#print axioms SecantAboveThree.dehom_monomial_mem_prodSpan
#print axioms SecantAboveThree.span_degree_reduction
#print axioms SecantAboveThree.pfaffian_span_cost_reduction

-- HorizontalStrip
#print axioms SecantAboveThree.sum_succ_ge_card_add_choose_two
#print axioms SecantAboveThree.headTailJM_ge
#print axioms SecantAboveThree.content_subtraction
#print axioms SecantAboveThree.missed_tallest_column
#print axioms SecantAboveThree.one_tall_bank_step_bound

-- OneOddCharging
#print axioms SecantAboveThree.cube_root_step
#print axioms SecantAboveThree.cube_root_sum_bound
#print axioms SecantAboveThree.one_odd_const_lt_four
#print axioms SecantAboveThree.one_odd_budget_lt
#print axioms SecantAboveThree.one_odd_budget_le
#print axioms SecantAboveThree.one_odd_budget_mono
#print axioms SecantAboveThree.low_height_tail_cost
#print axioms SecantAboveThree.greedy_slot_charge
#print axioms SecantAboveThree.one_odd_budget_step
#print axioms SecantAboveThree.one_odd_charging_telescope
#print axioms SecantAboveThree.one_tall_bank_budget_le
#print axioms SecantAboveThree.one_tall_bank_budget_mono
#print axioms SecantAboveThree.one_tall_bank_slot_charge
#print axioms SecantAboveThree.one_tall_bank_budget_step
#print axioms SecantAboveThree.one_tall_bank_charging_telescope

-- Parameters
#print axioms SecantAboveThree.Q_pos
#print axioms SecantAboveThree.U_pos
#print axioms SecantAboveThree.H1_pos
#print axioms SecantAboveThree.H2_pos
#print axioms SecantAboveThree.Q_le_U
#print axioms SecantAboveThree.Q_le_two_rpow
#print axioms SecantAboveThree.U_le_two_rpow
#print axioms SecantAboveThree.H1_le_two_rpow
#print axioms SecantAboveThree.H2_le_two_rpow
#print axioms SecantAboveThree.w_le_three_Q_U
#print axioms SecantAboveThree.pfaffian_error_poly
#print axioms SecantAboveThree.pfaffian_error_rpow
#print axioms SecantAboveThree.singleton_error_rpow
#print axioms SecantAboveThree.extra_H1_rpow
#print axioms SecantAboveThree.region_Y_error_rpow
#print axioms SecantAboveThree.region_Z_cost_rpow
#print axioms SecantAboveThree.total_above_three_budget
#print axioms SecantAboveThree.excluded_degree_bound
#print axioms SecantAboveThree.omega_ten_ninths_budget

-- Regions
#print axioms SecantAboveThree.regionX_disjoint_Y
#print axioms SecantAboveThree.regionX_disjoint_Z
#print axioms SecantAboveThree.regionY_disjoint_Z
#print axioms SecantAboveThree.region_union_eq
#print axioms SecantAboveThree.region_card_sum
#print axioms SecantAboveThree.regionX_card_eq
#print axioms SecantAboveThree.regionCountsMatch_self
#print axioms SecantAboveThree.region_X_total_two
#print axioms SecantAboveThree.region_X_exact_support
#print axioms SecantAboveThree.region_outside_X_no_20
#print axioms SecantAboveThree.region_Y_exact_10
#print axioms SecantAboveThree.region_Z_zero_first
#print axioms SecantAboveThree.column_cut_box_bound
#print axioms SecantAboveThree.column_cut_H1_bound
#print axioms SecantAboveThree.column_cut_H2_bound

-- SignedModel
#print axioms SecantAboveThree.oddSign_one
#print axioms SecantAboveThree.oddSign_mul
#print axioms SecantAboveThree.oddSign_swap_even_even
#print axioms SecantAboveThree.oddSign_swap_odd_odd
#print axioms SecantAboveThree.sAct_one
#print axioms SecantAboveThree.sAct_mul
#print axioms SecantAboveThree.sAct_bank_comm
#print axioms SecantAboveThree.sAct_dot
#print axioms SecantAboveThree.sProject_sym
#print axioms SecantAboveThree.sSym.sProject_eq
#print axioms SecantAboveThree.sProject_selfAdjoint
#print axioms SecantAboveThree.sProject_energy
#print axioms SecantAboveThree.sProject_absorb
#print axioms SecantAboveThree.sOmit_bank
#print axioms SecantAboveThree.sProject_two_bank
#print axioms SecantAboveThree.sDiag.sProject
#print axioms SecantAboveThree.sCoset_two
#print axioms SecantAboveThree.sEnergy_two_coset
#print axioms SecantAboveThree.UnitaryStar.block
#print axioms SecantAboveThree.UnitaryStar.tail_bound
#print axioms SecantAboveThree.entirely_odd_singleton_bound
#print axioms SecantAboveThree.projectRegionCounts_commute_sProject
#print axioms SecantAboveThree.entirely_odd_singleton_bound_threeKind
#print axioms SecantAboveThree.exists_maximal_allOdd_decomp
#print axioms SecantAboveThree.exists_region_XYZ_decomp

-- OneOddGrowth
#print axioms SecantAboveThree.OneOddSupport.sProject_tail
#print axioms SecantAboveThree.one_odd_parity_swap_zero
#print axioms SecantAboveThree.one_odd_even_swap_bound
#print axioms SecantAboveThree.one_odd_paired_swap_bound
#print axioms SecantAboveThree.one_odd_omitted_bank_bound
#print axioms SecantAboveThree.one_odd_three_bank_average
#print axioms SecantAboveThree.exists_supported_tail_bound
#print axioms SecantAboveThree.one_species_omitted_bank_bound
#print axioms SecantAboveThree.exists_nonzero_speciesProj
#print axioms SecantAboveThree.speciesProj_commute_sProject
#print axioms SecantAboveThree.speciesProj_sDiag
#print axioms SecantAboveThree.speciesProj_singleSpecies
#print axioms SecantAboveThree.speciesProj_witness_lift

-- Pfaffian
#print axioms SecantAboveThree.allowedPair_card
#print axioms SecantAboveThree.twoOddVar_card
#print axioms SecantAboveThree.even_factor_compression
#print axioms SecantAboveThree.blockPerm2_swap_parity
#print axioms SecantAboveThree.blockPerm2_parity
#print axioms SecantAboveThree.crossingSign_mul_self
#print axioms SecantAboveThree.crossingSign_sMove_diag
#print axioms SecantAboveThree.toSlotOrder_involution
#print axioms SecantAboveThree.toSlotOrder_dot
#print axioms SecantAboveThree.toSlotOrder_diag_symm
#print axioms SecantAboveThree.pfaffian_empty
#print axioms SecantAboveThree.pfaffian_nonempty
#print axioms SecantAboveThree.pfaffian_pair
#print axioms SecantAboveThree.pfaffian_odd_card
#print axioms SecantAboveThree.pfaffian_isHomogeneous
#print axioms SecantAboveThree.restricted_pfaffian_eq_zero_of_gt
#print axioms SecantAboveThree.restricted_pfaffian_degree_le
#print axioms SecantAboveThree.pfaffian_map
#print axioms SecantAboveThree.oddIdx_lt_of_bank_lt
#print axioms SecantAboveThree.firstOddIdx_card
#print axioms SecantAboveThree.pfaffianCoeff_isHomogeneous
#print axioms SecantAboveThree.pfaffianCoeff_z_degree
#print axioms SecantAboveThree.restrictedPfaffianCoeff_degree_le
#print axioms SecantAboveThree.var_mem_pfaffianGen
#print axioms SecantAboveThree.restrictAllowed_embedAllowed
#print axioms SecantAboveThree.embedAllowed_isHomogeneous
#print axioms SecantAboveThree.restrictAllowed_pfaffianCoeff
#print axioms SecantAboveThree.restrictAllowed_prodSpan
#print axioms SecantAboveThree.restrictedPfaffianGen_finite_family
#print axioms SecantAboveThree.hasCoordDegCap_mul
#print axioms SecantAboveThree.hasCoordDegCap_pow
#print axioms SecantAboveThree.exists_large_power_strict_ratio
#print axioms SecantAboveThree.two_odd_pfaffian_cost_bound
#print axioms SecantAboveThree.two_odd_pfaffian_span_bound

-- Main
#print axioms SecantAboveThree.one_odd_cost_bound
#print axioms SecantAboveThree.above_three_W_bound
#print axioms SecantAboveThree.above_three_no_equation
#print axioms SecantAboveThree.above_three_omega_ten_ninths
