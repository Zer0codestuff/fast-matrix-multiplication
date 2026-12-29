import SecantThreshold.Residual
import SecantThreshold.Generic
import SecantThreshold.Compression
import SecantThreshold.SkewRank
import SecantThreshold.Auxiliary
import SecantThreshold.Truncation
import SecantThreshold.Potential
import SecantThreshold.Bounds
import SecantThreshold.Limit
import SecantThreshold.Gradient
import SecantThreshold.Exterior
import SecantThreshold.Koszul
import SecantThreshold.Flattening
import SecantThreshold.Phase
import SecantThreshold.Annihilator
import SecantThreshold.PurePower
import SecantThreshold.Direction
import SecantThreshold.Strassen
import SecantThreshold.DimThree
import SecantThreshold.Main

/-!
# Exact Fixed Linear Rank Threshold at 2d for Three-Tensor Secant Equations

Lean 4 formalization of `results/fixed-linear-rank-secant-equation-threshold`
(commit `94b5b798f`), sharing the compiled Mathlib build with `SecantDegree`
while leaving all 98 original theorems in `SecantDegree` untouched.

All modules depend only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`, with zero `sorry` and zero custom axioms.

## Unconditional theorems (zero external hypotheses)

- Section 1 (`Potential`, `Bounds`, `Gradient`): `potential_cap`, `uniform_tail`,
  `State.telescope`, `State.zero_profile_step`, `W_no_equation`, `double_limit`,
  `above_two`, `pure_budget`, `pure_power_limsup`, `gradient_estimate` (Eq. 3).
- Sections 2 and 4 (`Residual`): `star_square` (Eq. 7 in any ring), `sector_unique`,
  `whole_pair_count`, `split_conjugation` (two-stage split-pair identity).
- Section 5 (`Generic`, `Compression`, `SkewRank`, `Auxiliary`, `Truncation`):
  `generic_pencil`, `maximal_compression`, `prefix_bound` (Eq. 12), `greedy_rows`,
  `principal_invertible`, `weighted_skew_rank` (Eq. 13), `extended_cap` (Eq. 11),
  `remove_aux`, `Realization.truncation_witness`.
- Section 6 (`Exterior`, `Koszul`, `Flattening`, `Phase`): `Koszul.car`,
  `Koszul.commutator`, `Koszul.square_full`, `Koszul.Packing.equation`, `below_two`.
- Section 8 (`Annihilator`, `PurePower`, `Direction`, `Strassen`, `DimThree`):
  `cubic_obstruction` (for all `b >= 16`), `G_homogeneous`, `G_budget`,
  `strassen_invertible`, `G_ne_zero`, `Q4_budget`, `dim_three_lower`,
  `vanish_order_sigma4`, `dim_three_upper_of_div`.

## End-to-end assembly with explicit hypotheses

- `SecantThreshold.fixed_linear_rank_threshold` (`Main.lean`): proves `LinearThreshold`
  (Eq. 1), `Superlinear` (`alpha_{floor(c*d)}/d -> infty` for all `c > 2`), and
  `LinearDegrees c` (for all `0 < c < 2`), conditional on the single explicit
  representation-theoretic / quantum de Finetti interface `SpectralDeFinettiLimit`.
- `SecantThreshold.dim_three_exact` (`DimThree.lean`): proves exact `P_a(3) = floor(9*a/2)`
  for all `a >= 0`, conditional on the single explicit hypersurface divisibility
  hypothesis `StrassenDivisibility`.
-/
