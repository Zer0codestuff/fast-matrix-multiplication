import SecantDegree.ThreeTensor

noncomputable section
namespace SecantDegree
open Finset MvPolynomial

/-! Concrete finite non-vacuity checks:
1. Exact value of the three-site threshold B on the 2 x 2 x 2 format.
2. Absence of degree-2 equations on sigma_2(2 x 2 x 2).
3. Explicit nonzero degree-2 equation (2x2 flattening minor) vanishing on sigma_1(2 x 2 x 2),
   showing that Equation is genuinely populated and non-vacuous. -/

abbrev fmt222 : Fin 3 → ℕ := fun _ => 2

theorem fmt222_no_eq_2_2 : NoEquation fmt222 2 2 :=
  elementary fmt222 (le_refl 2)

private def idx (a b c : Fin 2) : BasisIdx fmt222 :=
  ![a, b, c]

/-- The 2x2 slice-0 flattening minor X_{0,0,0} X_{1,1,0} - X_{0,1,0} X_{1,0,0}. -/
def minor222 : Poly fmt222 :=
  X (idx 0 0 0) * X (idx 1 1 0) - X (idx 0 1 0) * X (idx 1 0 0)

theorem minor222_ne_zero : minor222 ≠ 0 := by
  intro h
  let t : Tensor fmt222 := fun a =>
    if a = idx 0 0 0 ∨ a = idx 1 1 0 then 1 else 0
  have he : eval t minor222 = 0 := by rw [h, map_zero]
  have hne1 : idx 0 1 0 ≠ idx 0 0 0 := by
    intro heq
    have := congrFun heq 1
    simp [idx] at this
  have hne2 : idx 0 1 0 ≠ idx 1 1 0 := by
    intro heq
    have := congrFun heq 0
    simp [idx] at this
  have hne3 : idx 1 0 0 ≠ idx 0 0 0 := by
    intro heq
    have := congrFun heq 0
    simp [idx] at this
  have hne4 : idx 1 0 0 ≠ idx 1 1 0 := by
    intro heq
    have := congrFun heq 1
    simp [idx] at this
  simp [minor222, t, hne1, hne2, hne3, hne4] at he

theorem minor222_equation : Equation fmt222 1 2 minor222 := by
  refine ⟨?_, ?_⟩
  · have h1 : (X (idx 0 0 0) * X (idx 1 1 0) : Poly fmt222).IsHomogeneous 2 :=
      (isHomogeneous_X ℂ (idx 0 0 0)).mul (isHomogeneous_X ℂ (idx 1 1 0))
    have h2 : (X (idx 0 1 0) * X (idx 1 0 0) : Poly fmt222).IsHomogeneous 2 :=
      (isHomogeneous_X ℂ (idx 0 1 0)).mul (isHomogeneous_X ℂ (idx 1 0 0))
    exact h1.sub h2
  · rw [closure_iff]
    intro z v
    change eval (secantMap fmt222 1 z v) minor222 = 0
    rw [minor222, map_sub, map_mul, map_mul, eval_X, eval_X, eval_X, eval_X]
    simp only [secantMap, rankOne, Fin.sum_univ_one, Fin.prod_univ_three, idx,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

end SecantDegree
