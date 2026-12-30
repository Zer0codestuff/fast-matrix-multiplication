import SecantQuant.Thresholds
import SecantQuant.Gaussian
import SecantQuant.Potential
import SecantQuant.ScaleSeparation
import SecantQuant.Prefix
import SecantQuant.Pfaffian
import SecantQuant.OrderedNorm
import SecantQuant.SpectralTransfer
import SecantQuant.Accounting
import SecantQuant.CubicSecant
import SecantQuant.Main

/-!
# Quantitative Cubic Secant Endpoint Rate

Lean 4 formalization of `results/quantitative-cubic-secant-endpoint`,
sharing the compiled Mathlib build with `SecantDegree`, `SecantThreshold`,
`SecantEndpoint`, `SecantCubic`, and `SecantAboveThree` without modifying any prior module.

All modules depend only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`, with zero `sorry` and zero custom axioms.

## Unconditional theorems (zero external hypotheses)

- Section 1 (`Thresholds`, `Gaussian`, `Main`): halving threshold sequence `delta_r` with
  geometric decay `delta_step_le_half`, explicit double-logarithmic bound `log_inv_delta_le`,
  Parseval and tail arithmetic `parseval_bound_le`, `tail_G_bound_le`, `halving_arm_step`,
  `halving_rank_induction`, Bargmann-Fock Gaussian product positivity and degree-linear energy
  bound Eq. (3) (`gaussian_product_positivity`, `gaussian_product_upper`, `gaussian_linear_bound`,
  `gaussian_matrix_energy_bound`, `gaussian_frobMoment_le`), monomial Bargmann-Fock equivalence
  `gaussNormSq_eq_polyGaussNormSq`, exact Wick fourth-moment identity `wick_fourth_eq`,
  `wick_fourth_le`, `tail_ineq`, and `leading_singVal_sq_le`.
- Section 2 & 6 (`Potential`): unique simplex-projection threshold `existsUnique_optThreshold`,
  strong concavity `phiObj_strong_optimality`, sandwich bounds `Phi_sandwich`, coordinatewise
  monotonicity `Phi_mono`, support cardinality and per-color cutoff `optWeight_support_card_le`,
  `optWeight_eq_zero_of_ge_L`, Lipschitz continuity `optWeight_lipschitz`, and Section 6
  tail-optimizer drop `potential_tail_drop`.
- Section 3 (`ScaleSeparation`): nested scale recurrence `mul_hScale_eq`, `log_hScale_le`,
  stage count `T0Param_eq`, pigeonhole stage selection `pigeonhole_stage`, `weighted_stage_cut`,
  nested Young-diagram shell content identities `shapeContent_remove_first_row` and
  `shapeContent_remove_first_col`, Eq. (6) slot failure bound `slot_failure_prob_bound`,
  PSD leading eigencomponent discard bound `psd_discarded_trace_le_sqrt`, and Markov
  concentration Eqs. (7)-(8) (`markov_concentration_event`, `good_event_eq8`).
- Section 4 (`Prefix`, `GramBinet`, `GramLower`, `Inversions`, `TwoForm`, `ExteriorProduct`,
  `ExteriorPower`, `CrossBasic`, `Cross`, `CrossOne`, `PfaffianEmbedding`, `PfaffianPerm`,
  `PfaffianDuplicate`, `PfaffianBorder`, `PfaffianCayley`, `PfaffianSquares`, `PfaffianExp`,
  `Pfaffian`): retained rows trace `retained_rows_trace`, Abel prefix summation Eq. (9)
  `prefix_summation_eq9`, AM-GM success threshold `amgm_success_threshold`, Cauchy-Binet Gram
  determinant, orthogonal-distance Gram lower bound, bordered determinant-to-Pfaffian expansion,
  `sum_sq_pfaffian_le_exp`, and the full Eq. (10) Pfaffian volume bound `pfaffian_volume_bound`.
- Section 5 (`OrderedNorm`): factorial ratio bound `section5_factorial_ratio_le_one`,
  `gaussian_le_ordered_norm`, pair-preservation ratio `pair_preservation_ratio_ge` across all
  three cubic formats, and Eq. (11) split-pair bracket bounds `split_pair_bracket_bound` and
  `split_pair_xi_p_ge_four`.
- Section 6 & 8 (`SpectralTransfer`): exact finite counterexample against reversed operator
  order (`section8_false_transfer_counterexample`) with literal Jucys-Murphy swap sums
  (`jmSwapSum_jmDir`, `pTOp_idempotent`, `pTOp_symLast_comm`), spectral Lipschitz inequality
  `spectral_lipschitz` and `spectral_gCutoff_lipschitz`, Duhamel unitary transfer
  `duhamel_unitary_bound`, Fourier cutoff transfer `fourier_cutoff_transfer`, and
  `correct_order_support_inference`.
- Section 7 (`Accounting`, `CubicSecant`): explicit parameter chain `log_inv_delta_Hmax_le_U`,
  `log_log_p0_linear`, exact rational accounting inequality `endpoint_accounting_ineq`,
  abstract telescoping `telescope_local_drop`, `telescoped_budget_le`, `eq1_specialization`,
  and cubic secant variety polarization and witness bridge across all three formats
  (`cubic_polarization`, `cubic_partition_witness`, `W_cubic_no_equation`, `cubic_elementary`,
  `lt_alphaDeg_iff`).

## End-to-end assembly with narrow explicit interface

- `SecantQuant.quant_W_bound` and `SecantQuant.quant_endpoint_rate` (`Main.lean`):
  assemble the quantitative endpoint bound `W_cubic kappa p d <= 2 * d - d / (20 * K)` and
  Theorem 1 Eq. (1) (`alpha_r > floor (c1 * d * log (log d))` for
  `r >= 2 * d - c0 * d / log (log d)`) across all three cubic formats, conditional on the
  single explicit finite-size local-drop interface `QuantLocalInterface`.
-/
