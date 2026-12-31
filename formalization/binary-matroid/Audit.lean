import BinaryMatroid

/- Include generated declarations when rejecting any extra axiom dependency. -/
open Lean in
run_cmd
  let env ← getEnv
  let mut names : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if #[`BinaryMatroid, `Lemmata.BoundedIndependence, `TauCeti, `PaperLib, `Papers].any
        (fun root => root.isPrefixOf mod) then
      for name in data.constNames do names := names.push name
  if names.isEmpty then throwError "No project declarations found"
  logInfo m!"Auditing {names.size} declarations including generated declarations"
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

-- Compiler
#print axioms BinaryMatroid.independent_iff
#print axioms BinaryMatroid.map_dim
#print axioms BinaryMatroid.cols_span
#print axioms BinaryMatroid.Defect.D0_inj
#print axioms BinaryMatroid.Defect.D0_range
#print axioms BinaryMatroid.Defect.D0_mem
#print axioms BinaryMatroid.Defect.shifted_range
#print axioms BinaryMatroid.Defect.shifted_inj
#print axioms BinaryMatroid.Defect.left_inverse
#print axioms BinaryMatroid.Defect.H_kills
#print axioms BinaryMatroid.Defect.H_shift
#print axioms BinaryMatroid.Defect.H_bijective
#print axioms BinaryMatroid.Defect.fixed_range
#print axioms BinaryMatroid.Defect.fixed_dim
#print axioms BinaryMatroid.Defect.bank_independent
#print axioms BinaryMatroid.Defect.space_dim
#print axioms BinaryMatroid.Defect.graph_apply
#print axioms BinaryMatroid.Defect.col_span
#print axioms BinaryMatroid.Defect.contracted_ker
#print axioms BinaryMatroid.Defect.contracted_rank
#print axioms BinaryMatroid.Defect.elimination
#print axioms BinaryMatroid.Defect.residual_center
#print axioms BinaryMatroid.Defect.residual_shift
#print axioms BinaryMatroid.Defect.center_rank
#print axioms BinaryMatroid.Defect.shift_rank
#print axioms BinaryMatroid.Defect.shift_basis

-- Binary
#print axioms BinaryMatroid.group_span
#print axioms BinaryMatroid.group_rank
#print axioms BinaryMatroid.indep_iff
#print axioms BinaryMatroid.base_size
#print axioms BinaryMatroid.inter_bound
#print axioms BinaryMatroid.attain
#print axioms BinaryMatroid.label_inj
#print axioms BinaryMatroid.pick_size
#print axioms BinaryMatroid.pick_inter
#print axioms BinaryMatroid.dist_le
#print axioms BinaryMatroid.Defect.loops_zero
#print axioms BinaryMatroid.Defect.ground_size
#print axioms BinaryMatroid.Defect.pick_rank
#print axioms BinaryMatroid.Defect.binary_center
#print axioms BinaryMatroid.Defect.binary_basis

-- Uniform
#print axioms BinaryMatroid.Uniform.count
#print axioms BinaryMatroid.Uniform.lift
#print axioms BinaryMatroid.KWise.mono
#print axioms BinaryMatroid.code_uniform
#print axioms BinaryMatroid.KWise.bits

-- Curve
#print axioms BinaryMatroid.OnePointCurveData.divisor_kernel
#print axioms BinaryMatroid.OnePointCurveData.nested
#print axioms BinaryMatroid.OnePointCurveData.product
#print axioms BinaryMatroid.OnePointCurveData.code_dimension
#print axioms BinaryMatroid.OnePointCurveData.surjective
#print axioms BinaryMatroid.OnePointCurveData.uniform
#print axioms BinaryMatroid.OnePointCurveData.jump
#print axioms BinaryMatroid.OnePointCurveData.no_overlap
#print axioms BinaryMatroid.OnePointCurveData.compile

-- Noise
#print axioms BinaryMatroid.literal_affine
#print axioms BinaryMatroid.block_card
#print axioms BinaryMatroid.degree_bound
#print axioms BinaryMatroid.polynomial_eval
#print axioms BinaryMatroid.noise_apply
#print axioms BinaryMatroid.kernel_sum
#print axioms BinaryMatroid.noise_term
#print axioms BinaryMatroid.noise_const
#print axioms BinaryMatroid.noise_polynomial
#print axioms BinaryMatroid.correlation
#print axioms BinaryMatroid.mismatch_bound
#print axioms BinaryMatroid.noisy_column
#print axioms BinaryMatroid.noisy_average

-- Slack
#print axioms BinaryMatroid.Defect.defect_le
#print axioms BinaryMatroid.Defect.outside
#print axioms BinaryMatroid.Defect.attain_both
#print axioms BinaryMatroid.Defect.pick_outside
#print axioms BinaryMatroid.Defect.distance
#print axioms BinaryMatroid.Defect.exact_slack
#print axioms BinaryMatroid.Defect.optimal
#print axioms BinaryMatroid.Defect.normalized
#print axioms BinaryMatroid.epsilon_pos
#print axioms BinaryMatroid.margins

-- Farkas
#print axioms BinaryMatroid.Lifts.Proof.farkas_fin
#print axioms BinaryMatroid.Lifts.Proof.farkas
#print axioms BinaryMatroid.Lifts.Proof.farkas_converse
#print axioms BinaryMatroid.Lifts.Proof.homog_apply
#print axioms BinaryMatroid.Lifts.Proof.affine_apply_smul_vadd
#print axioms BinaryMatroid.Lifts.Proof.affine_linear_vsub
#print axioms BinaryMatroid.Lifts.Proof.homog_nonneg_of_pos
#print axioms BinaryMatroid.Lifts.Proof.affine_farkas_on
#print axioms BinaryMatroid.Lifts.Proof.affine_farkas
#print axioms BinaryMatroid.Lifts.Proof.farkas_infeasible_on
#print axioms BinaryMatroid.Lifts.Proof.farkas_infeasible

-- SDPFarkas
#print axioms BinaryMatroid.Lifts.Proof.posSemidef_of_quadratic
#print axioms BinaryMatroid.Lifts.Proof.quadratic_nonneg
#print axioms BinaryMatroid.Lifts.Proof.transpose_eq_of_posSemidef
#print axioms BinaryMatroid.Lifts.Proof.exists_diagonal_dominates
#print axioms BinaryMatroid.Lifts.Proof.affineMat_apply_smul_vadd
#print axioms BinaryMatroid.Lifts.Proof.affineMat_linear_vsub
#print axioms BinaryMatroid.Lifts.Proof.quadratic_single
#print axioms BinaryMatroid.Lifts.Proof.quadratic_vecMulVec
#print axioms BinaryMatroid.Lifts.Proof.sdp_farkas_slater
#print axioms BinaryMatroid.Lifts.Proof.mem_kerSub
#print axioms BinaryMatroid.Lifts.Proof.ker_add_posSemidef
#print axioms BinaryMatroid.Lifts.Proof.exists_minimal_kernel
#print axioms BinaryMatroid.Lifts.Proof.rangeBasis_spec
#print axioms BinaryMatroid.Lifts.Proof.trace_mul_nonneg
#print axioms BinaryMatroid.Lifts.Proof.sdp_farkas

-- Factorization
#print axioms BinaryMatroid.Lifts.enat_le_of_forall_nat
#print axioms BinaryMatroid.Lifts.natCast_lt_of_forall_le
#print axioms BinaryMatroid.Lifts.isNonnegFactorization_iff
#print axioms BinaryMatroid.Lifts.IsLPFactorization.nonneg
#print axioms BinaryMatroid.Lifts.IsNonnegFactorization.nonneg
#print axioms BinaryMatroid.Lifts.IsLPFactorization.reindex
#print axioms BinaryMatroid.Lifts.IsLPFactorization.sumInl
#print axioms BinaryMatroid.Lifts.IsLPFactorization.exists_fin
#print axioms BinaryMatroid.Lifts.lpRank_le_iff
#print axioms BinaryMatroid.Lifts.IsLPFactorization.lpRank_le
#print axioms BinaryMatroid.Lifts.IsNonnegFactorization.exists_fin
#print axioms BinaryMatroid.Lifts.nonnegRank_le_iff
#print axioms BinaryMatroid.Lifts.IsNonnegFactorization.nonnegRank_le
#print axioms BinaryMatroid.Lifts.IsLPFactorization.toNonneg
#print axioms BinaryMatroid.Lifts.Proof.lpRank_le_nonnegRank
#print axioms BinaryMatroid.Lifts.Proof.nonnegRank_le_lpRank_add_one
#print axioms BinaryMatroid.Lifts.isPSDFactorization_iff
#print axioms BinaryMatroid.Lifts.IsSDPFactorization.nonneg
#print axioms BinaryMatroid.Lifts.trace_submatrix_equiv
#print axioms BinaryMatroid.Lifts.IsSDPFactorization.reindex
#print axioms BinaryMatroid.Lifts.posSemidef_fromBlocks_diag
#print axioms BinaryMatroid.Lifts.trace_fromBlocks_mul
#print axioms BinaryMatroid.Lifts.IsSDPFactorization.sumInl
#print axioms BinaryMatroid.Lifts.IsSDPFactorization.exists_fin
#print axioms BinaryMatroid.Lifts.sdpRank_le_iff
#print axioms BinaryMatroid.Lifts.IsSDPFactorization.sdpRank_le
#print axioms BinaryMatroid.Lifts.IsPSDFactorization.exists_fin
#print axioms BinaryMatroid.Lifts.psdRank_le_iff
#print axioms BinaryMatroid.Lifts.IsPSDFactorization.psdRank_le
#print axioms BinaryMatroid.Lifts.IsSDPFactorization.toPSD
#print axioms BinaryMatroid.Lifts.Proof.sdpRank_le_psdRank
#print axioms BinaryMatroid.Lifts.Proof.psdRank_le_sdpRank_add_one
#print axioms BinaryMatroid.Lifts.coord_apply
#print axioms BinaryMatroid.Lifts.affineForm_apply
#print axioms BinaryMatroid.Lifts.mem_polyhedron
#print axioms BinaryMatroid.Lifts.Proof.formulation_factorization
#print axioms BinaryMatroid.Lifts.Proof.factorization_formulation
#print axioms BinaryMatroid.Lifts.IsLPFormulation.lpRank_le
#print axioms BinaryMatroid.Lifts.Proof.formulation_complexity
#print axioms BinaryMatroid.Lifts.mem_spectrahedron
#print axioms BinaryMatroid.Lifts.traceForm_apply
#print axioms BinaryMatroid.Lifts.IsSDPFormulation.map_equiv
#print axioms BinaryMatroid.Lifts.Proof.sdp_formulation_factorization
#print axioms BinaryMatroid.Lifts.Proof.sdp_factorization_formulation
#print axioms BinaryMatroid.Lifts.IsSDPFormulation.sdpRank_le
#print axioms BinaryMatroid.Lifts.Proof.sdp_formulation_complexity

-- Formulations
#print axioms BinaryMatroid.lp_factorization
#print axioms BinaryMatroid.sdp_factorization
#print axioms BinaryMatroid.region_rank
#print axioms BinaryMatroid.selected_rank
#print axioms BinaryMatroid.weight_vertex
#print axioms BinaryMatroid.extension_formulates

-- LowerBound
#print axioms BinaryMatroid.finite_ranks
#print axioms BinaryMatroid.exponent_pos
#print axioms BinaryMatroid.exponent_le
#print axioms BinaryMatroid.Defect.slack_range
#print axioms BinaryMatroid.Defect.rank_lower
#print axioms BinaryMatroid.Defect.finite_bound

-- Parameters
#print axioms BinaryMatroid.delta_pos
#print axioms BinaryMatroid.parameters
#print axioms BinaryMatroid.square_card
#print axioms BinaryMatroid.select_field
#print axioms BinaryMatroid.tower_large
#print axioms BinaryMatroid.tower_bracket

-- Family
#print axioms BinaryMatroid.certify
#print axioms BinaryMatroid.family_certificate

-- Physical
#print axioms BinaryMatroid.Defect.physical_rank
#print axioms BinaryMatroid.Defect.complete_groups
#print axioms BinaryMatroid.Defect.no_loops_selected
#print axioms BinaryMatroid.Defect.pad_columns
#print axioms BinaryMatroid.cost_sum

-- Example
#print axioms BinaryMatroid.RS4.independent
#print axioms BinaryMatroid.RS4.shifted
#print axioms BinaryMatroid.RS4.witness
#print axioms BinaryMatroid.RS4.matrix_ranks

-- Main theorem
#print axioms BinaryMatroid.absorb
#print axioms BinaryMatroid.simultaneous
#print axioms BinaryMatroid.binary_matroid_exponential

-- Separate the theorem types from the kernel dependency check.
#check BinaryMatroid.binary_matroid_exponential
#check BinaryMatroid.binary_matroid_exponential_of_squares
#check BinaryMatroid.binary_matroid_reed_solomon
#print axioms Lemmata.BoundedIndependence.Method.rank_lower_bound

-- Walsh
#print axioms BinaryMatroid.Walsh.uniform
#print axioms BinaryMatroid.Walsh.bit_moment
#print axioms BinaryMatroid.Walsh.character
#print axioms BinaryMatroid.Walsh.noise_eq

-- Analytic
#print axioms BinaryMatroid.Walsh.degree
#print axioms BinaryMatroid.pelleritiPokutta

-- SquareCode
#print axioms BinaryMatroid.SquareCode.dual_surjective
#print axioms BinaryMatroid.SquareCode.information
#print axioms BinaryMatroid.SquareCode.shift
#print axioms BinaryMatroid.SquareCode.compile

-- ReedSolomon
#print axioms BinaryMatroid.ReedSolomon.at_point
#print axioms BinaryMatroid.ReedSolomon.zero
#print axioms BinaryMatroid.ReedSolomon.dimension
#print axioms BinaryMatroid.ReedSolomon.square_distance
#print axioms BinaryMatroid.ReedSolomon.witness

-- Growing
#print axioms BinaryMatroid.ReedSolomon.le_size
#print axioms BinaryMatroid.ReedSolomon.bracket
#print axioms BinaryMatroid.ReedSolomon.levels

-- Rate
#print axioms BinaryMatroid.ReedSolomon.rate_large
#print axioms BinaryMatroid.ReedSolomon.constant_pos
#print axioms BinaryMatroid.ReedSolomon.compare

-- Supply
#print axioms BinaryMatroid.certificate_of_squares
#print axioms BinaryMatroid.bundle
#print axioms BinaryMatroid.binary_matroid_exponential_of_squares
#print axioms BinaryMatroid.binary_matroid_reed_solomon

-- Distance obstruction
#print axioms BinaryMatroid.SquareCode.mix_dimension
#print axioms BinaryMatroid.SquareCode.mix_far
#print axioms BinaryMatroid.SquareCode.mix_dual_far
#print axioms BinaryMatroid.SquareCode.mix_bad

-- Curve and unconditional corollary
#print axioms BinaryMatroid.Goppa.product
#print axioms BinaryMatroid.Goppa.square_distance
#print axioms BinaryMatroid.Goppa.level
#print axioms BinaryMatroid.tower_length_eq
#print axioms BinaryMatroid.tower_codes
#print axioms BinaryMatroid.schur_supply
#check BinaryMatroid.binary_matroid_exact
#print axioms BinaryMatroid.binary_matroid_exact
