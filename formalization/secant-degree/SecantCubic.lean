import SecantCubic.CubicLimit
import SecantCubic.Residual
import SecantCubic.HigherOrder
import SecantCubic.HigherOdd
import SecantCubic.AllOrderBarrier

/-!
# Cubic Secant Equation Threshold, Directional Budgets, and Higher-Order Barriers

Lean 4 formalization of `results/cubic-secant-equation-threshold-and-directional-budgets`,
sharing the compiled Mathlib build with `SecantDegree`, `SecantThreshold`,
`SecantEndpoint`, `SecantQuant`, and `SecantAboveThree` without modifying any prior module.

All 41 modules depend only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`, with zero `sorry` and zero custom axioms.

## Unconditional theorems (zero external hypotheses)

- Sections 1-2 (`Format`, `Polarization`, `CubicPure`, `CubicProjection`, `CubicCertificate`,
  `CubicCover`, `CubicKoszul`, `Envelope`): unified cubic formats `kappa in {(3), (2,1), (1,1,1)}`,
  full polarization and orbit-stabilizer partition witness, covering number `W_cubic`,
  unconditional linear-degree upper bound below `2 * d` (`cubic_alpha_theta_below_two`),
  and exact broken polygonal envelope `polyF`, `thresholdL`, `polygonal_to_threshold`,
  `inversion_eventually`, and `endpoint_eventually`.
- Section 3 (`Residual`): exact residual star-square identity, whole-pair count, and
  split-pair conjugation across all three cubic formats.
- Sections 4-7 (`PencilRank`, `ColoredPencil`, `SkewPencil`, `WeightedPrefix`,
  `FullSubstitution`, `DivisionAlgebra`, `DivisionElimination`, `CyclicField`, `CyclicBasis`,
  `CyclicProduct`, `BlowupImage`, `BlowupMatching`, `BlowupPath`, `SymmetricDoubling`,
  `SliceCoordinates`, `LinearMinor`, `Hodge`, `KoszulMinor`, `KoszulPacking`, `SymmetricKoszul`,
  `BudgetPfaffian`, `BudgetLower`):
  skew compression-rank loss `u(S) <= 2*r - 2` (`r >= 3`), full substitution lemma via
  `SL_h x SL_h`, cyclic division-algebra blowup construction, symmetric doubling,
  exact directional budget constants `H_kappa kappa 1 = 3`, `H_kappa kappa 2 = 6`,
  `3 * a <= H_kappa kappa a <= 4 * a - min a 2`, finite-size attainment
  (`exists_reduced_H_kappa_maximizer`), and unconditional lower bound
  `liminf Pa_cubic kappa a d / d >= H_kappa kappa a / 2` (`Pa_cubic_liminf_ge`) together with
  `alpha_{floor(c*d)} = floor(c*d) + 1` for `0 < c < 3/2` (`cubic_alpha_exact_below_three_halves`).
- Sections 10-11 (`HigherSpaces`, `HigherSingleton`, `TupleCard`, `VeroneseChart`, `HigherSegre`,
  `HigherVeronese`, `HigherOrder`, `HigherOdd`, `AllOrderBarrier`):
  for order `k >= 4`, `alpha_{floor(c*d)} = floor(c*d) + 1` for every fixed `c > 0`
  (Segre, partially symmetric, and Veronese); symmetric odd-order Koszul construction up to `2 * D`;
  and the universal all-order quantitative degree barrier and dense tightness.

## End-to-end assembly with narrow explicit interface

- `SecantCubic.polygonalBound_of_spectralLimit`, `SecantCubic.Pa_cubic_limsup_le`,
  `SecantCubic.cubic_alpha_gt_succ_above_three_halves`, `SecantCubic.theorem_A`, and
  `SecantCubic.theorem_B` (`CubicLimit.lean`): assemble the full Theorem A (phase transition at
  `c = 2`, exact range `c = 3/2`, and explicit linear `liminf` lower bounds) and Theorem B
  (`lim Pa_cubic kappa a d / d = H_kappa kappa a / 2` across all three cubic formats),
  conditional on the single explicit spectral-limit interface `CubicSpectralLimit`.
-/
