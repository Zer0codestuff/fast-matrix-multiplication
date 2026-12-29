# Degree barriers for secant varieties of tensors

This Lean 4 project contains two libraries sharing one Mathlib build:

1. [`SecantDegree.lean`](SecantDegree.lean) (98 audited theorems, 100% unconditional): proves the [universal barrier at fa7992888](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/fa7992888f3463095e5e03c3f8ccc93264b90a57/results/universal-secant-equation-degree-barrier/README.md) and the bounds in Sections 1 to 3 of the [sub-dense result at 09fd672ae](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/09fd672ae/results/subdense-secant-equation-degree-and-linear-rank-barrier/README.md).
2. [`SecantThreshold.lean`](SecantThreshold.lean) (20 modules, 102 audited theorems): formalizes the [exact fixed linear rank threshold at 94b5b798f](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/94b5b798f/results/fixed-linear-rank-secant-equation-threshold). All finitary, algebraic, analytic, and combinatorial cores (Sections 1, 5, 6, 8, and the algebraic identities of Sections 2 and 4) are proved unconditionally; the full phase transition (`fixed_linear_rank_threshold`) and exact dimension-3 characterization (`dim_three_exact`) take explicit narrow Lean hypotheses (`SpectralDeFinettiLimit` and `StrassenDivisibility`) with zero `sorry` and zero custom axioms.

## Exact 2d fixed linear rank threshold (`SecantThreshold`)

All names below live in namespace `SecantThreshold`.

* **Section 5 skew-matrix rank inequality (unconditional):** `generic_pencil`, `maximal_compression`, `prefix_bound` (Eq. 12), `greedy_rows`, `principal_invertible`, `weighted_skew_rank` (Eq. 13), `extended_cap` (Eq. 11), `remove_aux`, and `Realization.truncation_witness` prove that any pointwise realization of Eq. (9) yields a finite exterior witness of odd weight strictly above `1 / (2 + eta)`.
* **Section 1 potential reduction and gradient estimate (unconditional):** `potential_cap`, `uniform_tail`, `State.telescope`, `State.zero_profile_step`, `W_no_equation`, `double_limit`, `above_two`, `pure_budget`, `pure_power_limsup`, and `gradient_estimate` (Eq. 3).
* **Sections 2 and 4 algebraic cores (unconditional):** `star_square` (Eq. 7 in any ring), `sector_unique`, `whole_pair_count`, and `split_conjugation` (exact two-stage split-pair conjugation identity).
* **Section 6 Koszul CAR construction (unconditional):** `Koszul.car`, `Koszul.commutator`, `Koszul.square_full`, `Koszul.Packing.equation`, and `below_two` construct explicit nonzero `MvPolynomial` equations of degree `O_c(d)` vanishing on `sigma_{floor(c*d)}` for every `0 < c < 2`.
* **Section 8 pure-power results:** `cubic_obstruction` proves unconditionally that nonzero `Killed b` annihilators exist at cubic degree `b^3 / 256` for every `b >= 16`. `G_homogeneous`, `G_budget`, `strassen_invertible`, `G_ne_zero`, `Q4_budget`, `dim_three_lower`, `vanish_order_sigma4`, and `dim_three_upper_of_div` are proved unconditionally; `dim_three_exact` gives exact `P_a(3) = floor(9*a/2)` conditional on `StrassenDivisibility`.
* **Main phase-transition assembly (`fixed_linear_rank_threshold`):** combines the unconditional Section 1, 5, and 6 theorems with the single explicit limit interface `SpectralDeFinettiLimit` to prove `LinearThreshold` (Eq. 1), `Superlinear` (`alpha_{floor(c*d)}/d -> infty` for every `c > 2`), and `LinearDegrees c` (for every `0 < c < 2`).

| Module | Key declarations |
| --- | --- |
| [Residual](SecantThreshold/Residual.lean) | `star_square`, `sector_unique`, `whole_pair_count`, `split_conjugation` |
| [Generic](SecantThreshold/Generic.lean) | `rank_minor`, `generic_pencil`, `maximal_compression` |
| [Compression](SecantThreshold/Compression.lean) | `range_projection`, `compression_trace`, `skew_dual_cap`, `prefix_bound` |
| [SkewRank](SecantThreshold/SkewRank.lean) | `row_rank`, `greedy_rows`, `principal_invertible`, `weighted_skew_rank` |
| [Auxiliary](SecantThreshold/Auxiliary.lean) | `extended_skew`, `extended_density`, `extended_cap`, `remove_aux` |
| [Truncation](SecantThreshold/Truncation.lean) | `Realization.corner_cap`, `Realization.weighted_limit`, `Realization.truncation_witness` |
| [Potential](SecantThreshold/Potential.lean) | `potential_cap`, `uniform_tail`, `State.telescope`, `State.zero_profile_step` |
| [Bounds](SecantThreshold/Bounds.lean) | `W_no_equation`, `double_limit`, `above_two`, `pure_budget`, `pure_power_limsup` |
| [Limit](SecantThreshold/Limit.lean) | `weighted_profile`, `limit_radius`, `SpectralDeFinettiLimit.flat_profiles`, `SpectralDeFinettiLimit.extraction`, `SpectralDeFinettiLimit.potential` |
| [Gradient](SecantThreshold/Gradient.lean) | `norm_support`, `Profile.radius`, `Profile.gradient`, `gradient_estimate` |
| [Exterior](SecantThreshold/Exterior.lean) | `Koszul.blade_card`, `Koszul.car`, `Koszul.anti_create`, `Koszul.degree_sum` |
| [Koszul](SecantThreshold/Koszul.lean) | `Koszul.commutator`, `Koszul.transfer_full`, `Koszul.square_full`, `Koszul.wedge_rank` |
| [Flattening](SecantThreshold/Flattening.lean) | `Koszul.Packing.pure_rank`, `Koszul.Packing.secant_rank`, `Koszul.Packing.specialized`, `Koszul.Packing.equation` |
| [Phase](SecantThreshold/Phase.lean) | `choose_ratio`, `packed_rank_gap`, `below_two` |
| [Annihilator](SecantThreshold/Annihilator.lean) | `annihilator_of_dimension_gap` |
| [PurePower](SecantThreshold/PurePower.lean) | `cubic_gap`, `exponential_ratio`, `cubic_obstruction` |
| [Direction](SecantThreshold/Direction.lean) | `Budget.mul`, `Budget.pow`, `det_line`, `mixedRows_zero`, `det_budget` |
| [Strassen](SecantThreshold/Strassen.lean) | `G_homogeneous`, `G_budget`, `strassen_invertible`, `G_ne_zero` |
| [DimThree](SecantThreshold/DimThree.lean) | `Q4_homogeneous`, `Q4_eval_witness`, `Q4_ne_zero`, `Q4_budget`, `dim_three_lower`, `vanish_order_sigma4`, `dim_three_upper_of_div`, `dim_three_exact` |
| [Main](SecantThreshold/Main.lean) | `fixed_linear_rank_threshold` |

## Three-bank results

Let `d : Fin 3 → ℕ` satisfy `d i ≤ D` for every bank. The predicate `NoEquation d r k` says that every degree-`k` homogeneous polynomial vanishing on the affine Zariski closure of sums of `r` pure tensors is zero.

* [`three_tensor_sixteen`](SecantDegree/TwoBank.lean) proves `NoEquation d r k` for `0 < D` and `16 * D * k ≤ r^2`. Both rank and degree are otherwise unrestricted.
* [`subdense_artinian`](SecantDegree/SubDense.lean) proves (3) in the polarized annihilator formulation. If `Diag univ f` and `Killed (a+1) f`, then `f = 0` for `p > max (48*D*a) (32^3*a^6)`. The projection version `subdense_project_zero` works on any active set of `p` slots.
* [`subdense_witness`](SecantDegree/SubDense.lean) proves (1). Every nonzero degree-`k` homogeneous polynomial has nonzero evaluation on a weighted sum of at most `48 D (1 + log k) + 40 k^(5/6)` pure tensors. The witness includes both the weights and the factors. Degree zero admits the empty sum.
* `subdense_no_equation` proves `NoEquation d r k` when `r` reaches that real bound. `subdense_six_fifths` gives the explicit sufficient conditions `k ≤ (r/80)^(6/5)` and `48 D (1 + log k) ≤ r/2`. These conditions use real division and real powers.

### How the short-bank proof works

1. [TwoBank](SecantDegree/TwoBank.lean) normalizes a triple of permutations by its omitted entry to prove (4). It applies this identity to the original invariant before absorbing the smaller projection. The existing grouped swap bound gives (5) with separate dimension bounds `H₁,H₂,H₃` and threshold `a*(1 + H₂ + H₃) + a^2*H₁`. Inactive slots may carry arbitrary data.
2. [Width](SecantDegree/Width.lean) calls a bank narrow when all its symmetrizers on more than `w` active slots vanish. On a permutation orbit, the least permutation with nonzero coefficient cannot have a decreasing subsequence longer than `w`. Lengths of decreasing subsequences give at most `w` increasing color classes. Subtracting a signed coset supported on these classes eliminates the least coefficient while preserving every required vanishing. Finite induction gives `alternating_test`. Applying it in all three banks gives `three_width`. Two slots with the same triple of colors would reverse all three signs while leaving the diagonal invariant unchanged, so there are at most `w^3` slots.
3. [ShortBank](SecantDegree/ShortBank.lean) takes as many disjoint symmetric rows of size greater than `w = p / (H+1)` as possible, up to `H` rows, retaining a nonzero product. If they cover at least half the current slots, summing over matchings to their row colors realizes an invariant on an alphabet of size `H`. This construction commutes with the required projections. Otherwise the remaining slots are narrow in that bank and retain all earlier width bounds. Three such remainders would contradict `8*w^3 < p`. The theorem `short_bank_dichotomy` supplies the subset with at least `p/8` slots and a nonzero `ShortModel` preserving block absence.
4. [SubDense](SecantDegree/SubDense.lean) checks both cube inequalities for `H = floor(2 p^(2/3))`, derives (6), and proves (3) using integer arithmetic. Greedy extraction of a largest surviving block charges each slot at most `48 D / s + 6 / s^(1/6)` at residual size `s`. The sum for `s = 1,...,k` is `labelBudget D k`. Theorems `subdense_witness_sum` and `subdense_no_equation_sum` retain this finer bound. The harmonic estimate and the telescoping power estimate yield (1).

This covers the stated degree bounds and the polarized formulation of (3). The separate commutative-algebra presentation of the quotient and the linear-rank results in later sections are outside this formalization.

## Earlier results

* **Quadratic three-tensor barrier (`SecantDegree.three_tensor`)**: for every three-tensor format `d : Fin 3 -> Nat` with `0 < D`, `forall i, d i <= D`, and every `r <= D^2`, every homogeneous polynomial of degree `k <= r^2 / (64 * D)` vanishing on the Zariski closure `secant d r` is identically zero (`NoEquation d r k`).
* **Matching dense upper bound and tightness (`SecantDegree.dense_upper_bound`, `SecantDegree.sharp_dense_cubic`)**: for every `0 < eps < 1/3`, there exist `C > 0` and `d0` such that for all `d >= d0` and `r = floor(eps * d^2)`, no nonzero equation exists up to degree `floor(r^2 / (64 * d))`, while a nonzero defining equation does exist at degree `C * d^3`.
* **General tensor order (`SecantDegree.general_order`)**: for every tensor order `t + 3` with nonempty-cut bound `D`, every `k <= D^(t+3)`, and every `r` satisfying `(t+2)^(t+2) * (2^(t+4) * D) * k^(t+1) <= r^(t+2)`, `NoEquation d r k` holds.
* **Artinian directional-derivative bound (`SecantDegree.artinian`)**: any diagonally symmetric `p`-linear form annihilating all `(a+1)`-fold rank-one directional derivatives vanishes identically whenever `B d a < p`.
* **Finite non-vacuity checks (`SecantDegree/Example.lean`)**: `fmt222_no_eq_2_2` verifies `NoEquation fmt222 2 2`, while `minor222_ne_zero` and `minor222_equation` exhibit an explicit nonzero degree-2 flattening minor vanishing on `secant fmt222 1`.

### Earlier proof architecture

The formalization proves every intermediate step from first principles without assuming Schur-Weyl duality, Young tableaux, or Stirling's approximation:

* The grouped Jucys-Murphy lower bound (`SecantDegree.StarAction.groupedJM`) is derived directly in [`SecantDegree/Grouped.lean`](SecantDegree/Grouped.lean) via finite-dimensional Hilbert-space symmetry, stabilizer averaging, and spectral bounds for involution sums.
* The adaptive clustering recurrence in [`SecantDegree/Adaptive.lean`](SecantDegree/Adaptive.lean) and [`SecantDegree/ThreeTensor.lean`](SecantDegree/ThreeTensor.lean) uses pure integer budget arithmetic (`a = ((t+2)*k - 1) / (r + 1)`), avoiding fractional-power rounding estimates.
* The matching `O_eps(d^3)` upper bound in [`SecantDegree/UpperBound.lean`](SecantDegree/UpperBound.lean) uses exact stars-and-bars monomial counting, the elementary bound `m^m <= 3^m * m!`, and a linear-algebraic kernel argument on the rank-`r` parameterization map.

## Declaration map

All names below live in namespace `SecantDegree`.

| Module | Key declarations |
| --- | --- |
| [Energy](SecantDegree/Energy.lean) | `energy_eq`, `energy_pos`, `star_symmetric`, `spectral_bound` |
| [Grouped](SecantDegree/Grouped.lean) | `StarAction.head_bound`, `StarAction.tail_bound`, `StarAction.groupedJM` |
| [Projection](SecantDegree/Projection.lean) | `project_sym`, `project_selfAdjoint`, `project_energy`, `project_absorb`, `project_commute`, `Diag.project` |
| [Coset](SecantDegree/Coset.lean) | `coset` |
| [Regroup](SecantDegree/Regroup.lean) | `cut_full`, `label_card`, `regroup_bound` |
| [Growth](SecantDegree/Growth.lean) | `B_mono`, `tail_average`, `grow`, `cluster` |
| [Partition](SecantDegree/Partition.lean) | `Cover.certificate`, `Plan.extract`, `singletons` |
| [Power](SecantDegree/Power.lean) | `hist_count`, `hist_perm`, `hist_eval`, `power_test`, `symmetric_test` |
| [Polarization](SecantDegree/Polarization.lean) | `ml_perm`, `ml_span`, `pure_test`, `partition_witness`, `Plan.zero`, `killed_project`, `artinian` |
| [Polynomial](SecantDegree/Polynomial.lean) | `closure_iff`, `support_degree`, `polarization`, `exclude`, `elementary` |
| [Adaptive](SecantDegree/Adaptive.lean) | `cost_bound`, `residual`, `admissible`, `adaptive`, `general_order` |
| [ThreeTensor](SecantDegree/ThreeTensor.lean) | `three_site_B`, `adaptive_three`, `three_tensor` |
| [UpperBound](SecantDegree/UpperBound.lean) | `dense_upper_bound`, `sharp_dense_cubic` |
| [Example](SecantDegree/Example.lean) | `fmt222_no_eq_2_2`, `minor222_ne_zero`, `minor222_equation` |
| [TwoBank](SecantDegree/TwoBank.lean) | `omit_bank`, `project_two_bank`, `two_bank_tail_average`, `two_bank_grow`, `two_bank_cluster`, `two_bank_heights`, `two_bank_bounded`, `two_bank_cover`, `three_tensor_sixteen` |
| [Width](SecantDegree/Width.lean) | `swap_mem_cells`, `parity_mul`, `parity_swap`, `alternating_test`, `bank_mul`, `three_width` |
| [ShortBank](SecantDegree/ShortBank.lean) | `short_bank_dichotomy`, `short_bank_bound` |
| [SubDense](SecantDegree/SubDense.lean) | `short_height_bounds`, `three_width_arithmetic`, `subdense_height_bound`, `subdense_block_bound`, `subdense_project_zero`, `subdense_artinian`, `block_charge`, `harmonic_sum_bound`, `sixth_sum_bound`, `label_budget_bound`, `subdense_cover`, `subdense_witness_sum`, `subdense_witness`, `subdense_no_equation_sum`, `subdense_no_equation`, `subdense_six_fifths` |

## Reproduce

Run from this directory with the Mathlib cache in place. A fresh checkout can populate it once with `lake exe cache get`. The toolchain is Lean `v4.38.0-rc2` and `lake-manifest.json` pins Mathlib commit `bbbb05b640e11d0a3f7fbfa17418dee8d11a8e04`.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean Audit.lean
lake env lean AuditThreshold.lean
```

[`Audit.lean`](Audit.lean) traverses all transitive dependencies of every declaration in the `SecantDegree` namespace, rejects any axiom outside `propext`, `Classical.choice`, and `Quot.sound`, and prints axiom reports for 98 named theorems, including the original 65. [`AuditThreshold.lean`](AuditThreshold.lean) runs the same exhaustive dependency audit across the entire `SecantThreshold` namespace and prints axiom reports for all 102 named theorems. Both dependency checks cover private and generated declarations.
