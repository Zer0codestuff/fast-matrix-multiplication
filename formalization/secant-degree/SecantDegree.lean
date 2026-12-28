import SecantDegree.Energy
import SecantDegree.Grouped
import SecantDegree.Projection
import SecantDegree.Coset
import SecantDegree.Regroup
import SecantDegree.Growth
import SecantDegree.Partition
import SecantDegree.Power
import SecantDegree.Polarization
import SecantDegree.Polynomial
import SecantDegree.Adaptive
import SecantDegree.ThreeTensor
import SecantDegree.UpperBound
import SecantDegree.Example

/-!
# Universal Degree Barrier for Secant Varieties of Tensors

Unconditional Lean 4 formalization of the results in
`results/universal-secant-equation-degree-barrier` (commit `fa7992888`).

Main exported theorems (all unconditional, zero external hypotheses, zero `sorry`,
standard axioms `[propext, Classical.choice, Quot.sound]` only):

- `SecantDegree.StarAction.groupedJM`: grouped Jucys-Murphy lower bound via elementary Hilbert-space symmetry.
- `SecantDegree.artinian`: Artinian / directional-derivative vanishing above the growth threshold `B d a`.
- `SecantDegree.elementary`: absence of nonzero equations of degree `k <= r` on `sigma_r`.
- `SecantDegree.general_order`: universal polynomial-degree barrier for arbitrary tensor order `t + 3`.
- `SecantDegree.three_tensor`: sharp quadratic three-tensor barrier `NoEquation d r k`
  whenever `d i <= D`, `r <= D^2`, and `k <= r^2 / (64 * D)`.
- `SecantDegree.dense_upper_bound`: matching `O_eps(d^3)` upper bound in the dense balanced regime
  `r = floor(eps * d^2)`, `0 < eps < 1/3`.
- `SecantDegree.sharp_dense_cubic`: combined `Theta_eps(d^3)` tightness theorem in the dense regime.
- `SecantDegree.fmt222_no_eq_2_2`, `SecantDegree.minor222_ne_zero`, `SecantDegree.minor222_equation`:
  finite non-vacuity checks on `2 x 2 x 2` tensors.
-/
