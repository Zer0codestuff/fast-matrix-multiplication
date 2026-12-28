# Universal degree barrier for secant varieties of tensors

Unconditional Lean 4 formalization of [the proof at fa7992888](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/fa7992888f3463095e5e03c3f8ccc93264b90a57/results/universal-secant-equation-degree-barrier/README.md).
The entry points are [`SecantDegree.three_tensor`](SecantDegree/ThreeTensor.lean), [`SecantDegree.general_order`](SecantDegree/Adaptive.lean), [`SecantDegree.sharp_dense_cubic`](SecantDegree/UpperBound.lean), and [`SecantDegree.artinian`](SecantDegree/Polarization.lean), all re-exported from [`SecantDegree.lean`](SecantDegree.lean).

## Main formalized theorems

All results below are proved unconditionally over the complex numbers with **zero external hypotheses**, **zero `sorry`**, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Quadratic three-tensor barrier (`SecantDegree.three_tensor`)**: for every three-tensor format `d : Fin 3 -> Nat` with `0 < D`, `forall i, d i <= D`, and every `r <= D^2`, every homogeneous polynomial of degree `k <= r^2 / (64 * D)` vanishing on the Zariski closure `secant d r` is identically zero (`NoEquation d r k`).
* **Matching dense upper bound and tightness (`SecantDegree.dense_upper_bound`, `SecantDegree.sharp_dense_cubic`)**: for every `0 < eps < 1/3`, there exist `C > 0` and `d0` such that for all `d >= d0` and `r = floor(eps * d^2)`, no nonzero equation exists up to degree `floor(r^2 / (64 * d))`, while a nonzero defining equation does exist at degree `C * d^3`.
* **General tensor order (`SecantDegree.general_order`)**: for every tensor order `t + 3` with nonempty-cut bound `D`, every `k <= D^(t+3)`, and every `r` satisfying `(t+2)^(t+2) * (2^(t+4) * D) * k^(t+1) <= r^(t+2)`, `NoEquation d r k` holds.
* **Artinian directional-derivative bound (`SecantDegree.artinian`)**: any diagonally symmetric `p`-linear form annihilating all `(a+1)`-fold rank-one directional derivatives vanishes identically whenever `B d a < p`.
* **Finite non-vacuity checks (`SecantDegree/Example.lean`)**: `fmt222_no_eq_2_2` verifies `NoEquation fmt222 2 2`, while `minor222_ne_zero` and `minor222_equation` exhibit an explicit nonzero degree-2 flattening minor vanishing on `secant fmt222 1`.

## Proof architecture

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

## Reproduce

Run from this directory with `elan` on `PATH`. The toolchain is Lean `v4.38.0-rc2` and `lake-manifest.json` pins Mathlib commit `bbbb05b640e11d0a3f7fbfa17418dee8d11a8e04`.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
lake build
lake env lean Audit.lean
```

[`Audit.lean`](Audit.lean) traverses all transitive dependencies of every declaration in the `SecantDegree` namespace, rejects any axiom outside `propext`, `Classical.choice`, and `Quot.sound`, and prints axiom reports for all 65 named theorems.
