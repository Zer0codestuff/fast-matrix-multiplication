import SecantDegree

/- Include generated declarations when rejecting any extra axiom dependency. -/
open Lean in
run_cmd
  let env ← getEnv
  let mut names : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SecantDegree).isPrefixOf mod then
      names := names ++ data.constNames
  if names.isEmpty then throwError "No project declarations found"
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

-- Energy
#print axioms SecantDegree.energy_eq
#print axioms SecantDegree.energy_nonneg
#print axioms SecantDegree.energy_pos
#print axioms SecantDegree.pair_sum
#print axioms SecantDegree.dot_swap
#print axioms SecantDegree.pair_swap
#print axioms SecantDegree.swap_real
#print axioms SecantDegree.star_symmetric
#print axioms SecantDegree.spectral_bound

-- Grouped
#print axioms SecantDegree.StarAction.head_bound
#print axioms SecantDegree.StarAction.tail_bound
#print axioms SecantDegree.StarAction.groupedJM

-- Projection
#print axioms SecantDegree.move_mul
#print axioms SecantDegree.On.mem
#print axioms SecantDegree.Diag.mono
#print axioms SecantDegree.separated
#print axioms SecantDegree.project_sym
#print axioms SecantDegree.Sym.project_eq
#print axioms SecantDegree.project_selfAdjoint
#print axioms SecantDegree.project_energy
#print axioms SecantDegree.project_absorb
#print axioms SecantDegree.project_commute
#print axioms SecantDegree.Diag.project
#print axioms SecantDegree.project_empty

-- Coset
#print axioms SecantDegree.coset

-- Regroup
#print axioms SecantDegree.cut_full
#print axioms SecantDegree.label_card
#print axioms SecantDegree.regroup_bound

-- Growth
#print axioms SecantDegree.B_mono
#print axioms SecantDegree.tail_average
#print axioms SecantDegree.grow
#print axioms SecantDegree.cluster

-- Partition
#print axioms SecantDegree.Cover.certificate
#print axioms SecantDegree.Plan.extract
#print axioms SecantDegree.singletons

-- Power
#print axioms SecantDegree.hist_count
#print axioms SecantDegree.hist_perm
#print axioms SecantDegree.hist_eval
#print axioms SecantDegree.power_test
#print axioms SecantDegree.symmetric_test

-- Polarization
#print axioms SecantDegree.ml_perm
#print axioms SecantDegree.ml_span
#print axioms SecantDegree.pure_test
#print axioms SecantDegree.partition_witness
#print axioms SecantDegree.Plan.zero
#print axioms SecantDegree.killed_project
#print axioms SecantDegree.artinian

-- Polynomial
#print axioms SecantDegree.closure_iff
#print axioms SecantDegree.support_degree
#print axioms SecantDegree.polarization
#print axioms SecantDegree.exclude
#print axioms SecantDegree.elementary

-- Adaptive
#print axioms SecantDegree.cost_bound
#print axioms SecantDegree.residual
#print axioms SecantDegree.admissible
#print axioms SecantDegree.adaptive
#print axioms SecantDegree.general_order

-- ThreeTensor
#print axioms SecantDegree.three_site_B
#print axioms SecantDegree.adaptive_three
#print axioms SecantDegree.three_tensor

-- UpperBound
#print axioms SecantDegree.dense_upper_bound
#print axioms SecantDegree.sharp_dense_cubic

-- Example
#print axioms SecantDegree.fmt222_no_eq_2_2
#print axioms SecantDegree.minor222_ne_zero
#print axioms SecantDegree.minor222_equation
