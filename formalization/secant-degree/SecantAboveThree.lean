import SecantAboveThree.FrobeniusIdeal
import SecantAboveThree.NoetherNorm
import SecantAboveThree.Homogenize
import SecantAboveThree.HorizontalStrip
import SecantAboveThree.OneOddCharging
import SecantAboveThree.Parameters
import SecantAboveThree.Regions
import SecantAboveThree.SignedModel
import SecantAboveThree.OneOddGrowth
import SecantAboveThree.Pfaffian
import SecantAboveThree.Main

/-!
# Polynomial Degree Gap Above Three Times the Dimension

Lean 4 formalization of `results/three-factor-secant-degrees-above-three-times-dimension`,
sharing the compiled Mathlib build with `SecantDegree` and `SecantThreshold` while leaving
all existing libraries untouched.

All modules depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
with zero `sorry` and zero custom axioms.

## Unconditional theorems (zero external hypotheses)

- Section 1 (`FrobeniusIdeal`, `NoetherNorm`, `Homogenize`, `Pfaffian`):
  `pow_mem_ideal_pow_of_integral_rel`, `pigeonhole_floor_sum`, `frobenius_ideal_power_charP`,
  `int_isJacobsonRing`, `exists_prime_char_quotient`, `ideal_power_of_integral_rel_complex`,
  `homogeneous_alg_dep`, `homogeneous_noether_step`, `homogeneous_noether_normalization`,
  `homogeneous_integral_relation`, `homogenize_power_integral`, `span_degree_reduction`,
  `pfaffian_span_cost_reduction`, `allowedPair_card`, `twoOddVar_card`, `even_factor_compression`,
  `blockPerm2_parity`, `crossingSign_mul_self`, `pfaffian_pair`, `pfaffian_odd_card`,
  `pfaffian_isHomogeneous`, `restricted_pfaffian_eq_zero_of_gt`, `restricted_pfaffian_degree_le`,
  `hasCoordDegCap_pow`, `exists_large_power_strict_ratio`.
- Section 2 (`HorizontalStrip`, `SignedModel`, `OneOddGrowth`, `OneOddCharging`):
  `sum_succ_ge_card_add_choose_two`, `headTailJM_ge`, `content_subtraction`,
  `missed_tallest_column`, `one_tall_bank_step_bound`, `oddSign_mul`, `oddSign_swap_even_even`,
  `oddSign_swap_odd_odd`, `sAct_mul`, `sOmit_bank`, `sProject_two_bank`, `sCoset_two`,
  `sEnergy_two_coset`, `UnitaryStar.tail_bound`, `one_odd_parity_swap_zero`,
  `one_odd_even_swap_bound`, `one_odd_paired_swap_bound`, `one_odd_omitted_bank_bound`,
  `one_odd_three_bank_average`, `exists_supported_tail_bound`, `cube_root_step`,
  `cube_root_sum_bound`, `one_odd_budget_lt`, `one_odd_budget_le`, `low_height_tail_cost`,
  `greedy_slot_charge`, `one_odd_budget_step`, `one_odd_charging_telescope`,
  `one_tall_bank_budget_le`.
- Section 3 (`Regions`, `SignedModel`, `Parameters`):
  `entirely_odd_singleton_bound`, `projectRegionCounts_commute_sProject`,
  `region_X_total_two`, `region_X_exact_support`, `region_outside_X_no_20`,
  `region_Y_exact_10`, `region_Z_zero_first`, `column_cut_box_bound`, `column_cut_H1_bound`,
  `column_cut_H2_bound`, `w_le_three_Q_U`, `pfaffian_error_poly`, `pfaffian_error_rpow`,
  `singleton_error_rpow`, `extra_H1_rpow`, `region_Y_error_rpow`, `region_Z_cost_rpow`,
  `total_above_three_budget`, `excluded_degree_bound`, `omega_ten_ninths_budget`.

## End-to-end assembly with narrow explicit interfaces

- `SecantAboveThree.two_odd_pfaffian_cost_bound` (`Pfaffian.lean`): proves Eq. (2) cost
  `2 * D + (3 * Q - 1) * (3 * w^2 + 1)` from `StrictFixedRatioBound` and `TwoOddSpectralBridge`.
- `SecantAboveThree.one_odd_cost_bound` (`Main.lean`): proves Eq. (3) cost
  `D + 16 * p^(2/3) * H^(1/3)` from `OneOddBranching`.
- `SecantAboveThree.above_three_W_bound`, `SecantAboveThree.above_three_no_equation`,
  `SecantAboveThree.above_three_omega_ten_ninths` (`Main.lean`): prove Eq. (1)
  `W(p, d) <= 3 * d + 6000 * p^(9/10)` and `alpha_{floor(c*d)} = Omega_c(d^(10/9))` for every
  fixed `c > 3`, conditional on `AboveThreeInterface`.
-/
