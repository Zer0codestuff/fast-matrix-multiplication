import SecantThreshold

/- Include generated declarations when rejecting any extra axiom dependency. -/
open Lean in
run_cmd
  let env ← getEnv
  let mut names : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SecantThreshold).isPrefixOf mod then
      names := names ++ data.constNames
  if names.isEmpty then throwError "No SecantThreshold declarations found"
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

-- Residual
#print axioms SecantThreshold.star_square
#print axioms SecantThreshold.sector_unique
#print axioms SecantThreshold.movePairs_injective
#print axioms SecantThreshold.whole_pair_count
#print axioms SecantThreshold.cycle_conjugate
#print axioms SecantThreshold.split_conjugation

-- Generic
#print axioms SecantThreshold.rank_minor
#print axioms SecantThreshold.generic_pencil
#print axioms SecantThreshold.maximal_compression

-- Compression
#print axioms SecantThreshold.range_projection
#print axioms SecantThreshold.compression_trace
#print axioms SecantThreshold.skew_dual_cap
#print axioms SecantThreshold.prefix_bound

-- SkewRank
#print axioms SecantThreshold.row_rank
#print axioms SecantThreshold.greedy_rows
#print axioms SecantThreshold.principal_invertible
#print axioms SecantThreshold.weighted_skew_rank

-- Auxiliary
#print axioms SecantThreshold.extended_skew
#print axioms SecantThreshold.extended_density
#print axioms SecantThreshold.extended_cap
#print axioms SecantThreshold.remove_aux

-- Truncation
#print axioms SecantThreshold.head_mono
#print axioms SecantThreshold.Realization.corner_limit
#print axioms SecantThreshold.Realization.corner_eq
#print axioms SecantThreshold.Realization.corner_cap
#print axioms SecantThreshold.Realization.diag_eq
#print axioms SecantThreshold.Realization.weighted_limit
#print axioms SecantThreshold.Realization.truncation_witness

-- Potential
#print axioms SecantThreshold.power_mass_bound
#print axioms SecantThreshold.potential_cap
#print axioms SecantThreshold.uniform_tail
#print axioms SecantThreshold.State.total_mass
#print axioms SecantThreshold.State.cap
#print axioms SecantThreshold.State.n_le
#print axioms SecantThreshold.State.profile_mem
#print axioms SecantThreshold.State.R_mono
#print axioms SecantThreshold.State.telescope
#print axioms SecantThreshold.State.zero_profile_step

-- Bounds
#print axioms SecantThreshold.W_spec
#print axioms SecantThreshold.W_le
#print axioms SecantThreshold.W_no_equation
#print axioms SecantThreshold.double_limit
#print axioms SecantThreshold.above_two
#print axioms SecantThreshold.pure_budget
#print axioms SecantThreshold.pure_power_limsup

-- Limit
#print axioms SecantThreshold.weighted_profile
#print axioms SecantThreshold.limit_radius
#print axioms SecantThreshold.SpectralDeFinettiLimit.flat_profiles
#print axioms SecantThreshold.SpectralDeFinettiLimit.extraction
#print axioms SecantThreshold.SpectralDeFinettiLimit.potential

-- Gradient
#print axioms SecantThreshold.norm_support
#print axioms SecantThreshold.Profile.height
#print axioms SecantThreshold.Profile.radius
#print axioms SecantThreshold.Profile.gradient
#print axioms SecantThreshold.gradient_estimate

-- Exterior
#print axioms SecantThreshold.Koszul.blade_card
#print axioms SecantThreshold.Koszul.number_entry
#print axioms SecantThreshold.Koszul.car
#print axioms SecantThreshold.Koszul.anti_create
#print axioms SecantThreshold.Koszul.degree_sum

-- Koszul
#print axioms SecantThreshold.Koszul.commutator
#print axioms SecantThreshold.Koszul.transfer_full
#print axioms SecantThreshold.Koszul.square_full
#print axioms SecantThreshold.Koszul.wedge_square
#print axioms SecantThreshold.Koszul.wedge_contraction
#print axioms SecantThreshold.Koszul.contract_rank
#print axioms SecantThreshold.Koszul.wedge_rank

-- Flattening
#print axioms SecantThreshold.det_homogeneous
#print axioms SecantThreshold.rank_sum_bound
#print axioms SecantThreshold.Koszul.Packing.eval_det
#print axioms SecantThreshold.Koszul.Packing.pure_rank
#print axioms SecantThreshold.Koszul.Packing.secant_rank
#print axioms SecantThreshold.Koszul.Packing.specialized
#print axioms SecantThreshold.Koszul.Packing.equation

-- Phase
#print axioms SecantThreshold.choose_ratio
#print axioms SecantThreshold.packed_rank_gap
#print axioms SecantThreshold.below_two

-- Annihilator
#print axioms SecantThreshold.annihilator_of_dimension_gap

-- PurePower
#print axioms SecantThreshold.cubic_gap
#print axioms SecantThreshold.exponential_ratio
#print axioms SecantThreshold.cubic_obstruction

-- Direction
#print axioms SecantThreshold.Budget.mul
#print axioms SecantThreshold.Budget.pow
#print axioms SecantThreshold.det_line
#print axioms SecantThreshold.mixedRows_zero
#print axioms SecantThreshold.det_budget

-- Strassen
#print axioms SecantThreshold.G_homogeneous
#print axioms SecantThreshold.eval_G
#print axioms SecantThreshold.strassen_line
#print axioms SecantThreshold.strassen_pure
#print axioms SecantThreshold.G_budget
#print axioms SecantThreshold.strassen_invertible
#print axioms SecantThreshold.G_ne_zero

-- DimThree
#print axioms SecantThreshold.Q4_homogeneous
#print axioms SecantThreshold.Q4_eval_witness
#print axioms SecantThreshold.Q4_ne_zero
#print axioms SecantThreshold.Q4_budget
#print axioms SecantThreshold.dim_three_lower
#print axioms SecantThreshold.vanish_order_sigma4
#print axioms SecantThreshold.dim_three_upper_of_div
#print axioms SecantThreshold.dim_three_exact

-- Main
#print axioms SecantThreshold.fixed_linear_rank_threshold
