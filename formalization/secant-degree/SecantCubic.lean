import SecantCubic.RowSpectrum
import SecantCubic.Strip
import SecantCubic.Superlinear
import SecantCubic.Residual
import SecantCubic.HigherOrder
import SecantCubic.HigherOdd
import SecantCubic.AllOrderBarrier
import SecantCubic.HeadScore
import SecantCubic.SlotOrder

/-!
# Cubic Secant Equation Threshold, Directional Budgets, and Higher-Order Barriers

Lean 4 formalization of `results/cubic-secant-equation-threshold-and-directional-budgets`,
sharing the compiled Mathlib build with `SecantDegree`, `SecantThreshold`,
`SecantEndpoint`, `SecantQuant`, and `SecantAboveThree` without modifying any prior module.

All 85 modules depend only on the standard Lean axioms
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
  (Segre and Veronese), and the symmetric odd-order Koszul construction up to `2 * D`.
  The general growth recurrence in Section 11 remains an explicit premise of
  `allOrder_W_bound` and `allOrder_barrier_eq21`.

- Finite selection and small heights (`Selection`, `RowExchange`, `RowSpectrum`, `SmallHeight`, `CubicLimit`):
  extremal weight selection, the row exchange and content identities, surviving partitions at small
  heights and a linear degree bound for each fixed directional budget.
- Superlinear rank (`Superlinear`): `cubic_alpha_superlinear` proves that if
  rank divided by dimension tends to infinity, degree divided by rank does too.
- Horizontal strips (`Strip`): uniform control of the potential drop for every
  bounded family of surviving strips, in all three formats.
- Symmetric-group representation theory and quantum de Finetti (`CoxeterPerm`, `YoungDiagram`,
  `YoungOrthogonal`, `YoungRep`, `YoungIdempotents`, `QuantumDeFinetti`):
  elementary Coxeter extension on `Perm (Fin N)`, Young's lattice and strip content bounds,
  Young's orthogonal unitary representations with Jucys-Murphy diagonalization, Schur's lemma
  and orthogonality of matrix coefficients, Frobenius-Young degree identity, Peter-Weyl
  completeness and central idempotents, tensor-space height bounds and reverse isometric
  embeddings, star-square and subset star-sum norm bounds, and finite and nested quantum
  de Finetti theorems via explicit informationally complete POVMs and Bernstein approximation.

- Skew branching and both Pieri rules (`YoungPieri`), single-color isometric
  embeddings in permutation coordinates and the exact class interaction
  identity (7) (`SignedEmbedding`), the class energy formula and the
  squared-norm limit (8) under position symmetry (`SignedInteractions`),
  the residual and weighted star estimates (`ResidualEnergy`),
  the uniform comparison of content and column costs on bounded surviving
  strips (`SpectralTransfer`), and transfer from a fixed word to a common
  supported tableau by the unitary Fourier transform (`JointSupport`).
  Suffix invariance of the test vector forces the resulting strip to be
  horizontal in one color (`SupportedStrip`). The color-to-slot change of
  coordinates is unitary and transports the adjacent sign (`SlotOrder`).
- The selected type (`SelectedTypes`), restriction and survival of joint prefix shapes
  (`SelectedTail`), the joint Young transform and signed realization (`ColorTransform`,
  `SignedProduct`, `Realization`), and transfer from projected count events to surviving
  tails with the correct weight (`CountTransfer`).

## Conditional assembly

- `SecantCubic.polygonalBound_of_spectralLimit`, `SecantCubic.Pa_cubic_limsup_le`,
  `SecantCubic.cubic_alpha_gt_succ_above_three_halves`, `SecantCubic.theorem_A`, and
  `SecantCubic.theorem_B` (`CubicLimit.lean`): assemble the full Theorem A (phase transition at
  `c = 2`, strict regimes either side of `c = 3/2`, and explicit linear `liminf` lower bounds) and Theorem B
  (`lim Pa_cubic kappa a d / d = H_kappa kappa a / 2` across all three cubic formats),
  conditional on the spectral-limit interface `CubicSpectralLimit`.
  `threshold_and_budgets_of_strips` specializes the reduction to an explicit selected
  weight. `SelectedContentLimit.strips` permits using the removed box contents instead.
  `Cut.LocalLimit.strips` constructs the cutoff pencils and proves `SelectedStripLimit`
  from local moments, visibility of mixed minors and unit useful mass at fixed budget.
  `Cut.Slot.FiniteEstimates.localLimit` obtains those data from finite sources,
  retained counts, same-color replacements, projected coefficient estimates and
  the one-slot erasure bound.
  Proving these estimates for the signed model remains open.
-/
