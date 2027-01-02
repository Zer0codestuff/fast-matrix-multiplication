import LaplacianMinimum
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

open Filter
open scoped Topology InnerProductSpace Laplacian BigOperators
namespace Brezis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First directional derivative along an actual affine line. -/
theorem line_first_eq_fderiv (u : E → ℝ) (x e : E) (hu : DifferentiableAt ℝ u x) :
    deriv (fun t : ℝ => u (x+t•e)) 0 = fderiv ℝ u x e := by
  let l : ℝ → E := fun t => x+t•e
  have hl : HasDerivAt l e 0 := by
    dsimp [l]
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add x
  have he : x = l 0 := by simp [l]
  exact (HasFDerivAt.comp_hasDerivAt_of_eq 0 hu.hasFDerivAt hl he).deriv

/-- Actual second-derivative scalar composition, computed using the same
    affine line and the ordinary one-dimensional chain rule. -/
theorem hessian_scalar_comp (u : E → ℝ) (g : ℝ → ℝ) (x e : E)
    (hu : ContDiffAt ℝ 2 u x) (hg : ContDiffAt ℝ 2 g (u x)) :
    fderiv ℝ (fderiv ℝ (g ∘ u)) x e e =
      deriv (deriv g) (u x)*(fderiv ℝ u x e)^2 +
      deriv g (u x)*fderiv ℝ (fderiv ℝ u) x e e := by
  let l : ℝ → E := fun t => x+t•e
  have hl : ContDiffAt ℝ 2 l 0 := by dsimp [l]; fun_prop
  have hl0 : l 0=x := by simp [l]
  have huv : ContDiffAt ℝ 2 (u ∘ l) 0 := (by rw [hl0]; exact hu : ContDiffAt ℝ 2 u (l 0)).comp 0 hl
  have hgv : ContDiffAt ℝ 2 g ((u ∘ l) 0) := by simpa [Function.comp_def, hl0] using hg
  have hcomp := iteratedDeriv_comp_two hgv huv
  simp only [iteratedDeriv_succ, Function.comp_apply, hl0] at hcomp
  change deriv (deriv (fun t : ℝ => (g ∘ u) (x+t•e))) 0 =
     deriv (deriv g) (u x)*(deriv (fun t : ℝ => u (x+t•e)) 0)^2 +
     deriv g (u x)*deriv (deriv (fun t : ℝ => u (x+t•e))) 0 at hcomp
  rw [line_second_eq_hessian (g ∘ u) x e (hg.comp x hu),
    line_first_eq_fderiv u x e (hu.differentiableAt (by norm_num)),
    line_second_eq_hessian u x e hu] at hcomp
  exact hcomp

/-- Squared norm of the actual first derivative in the orthonormal basis. -/
noncomputable def gradientSquare [FiniteDimensional ℝ E] (u : E → ℝ) (x : E) : ℝ :=
  ∑ i, (fderiv ℝ u x ((stdOrthonormalBasis ℝ E) i))^2

/-- The ordinary multidimensional scalar-composition Laplacian identity,
    essential for pressure tests and the explicit moving-plane barrier. -/
theorem laplacian_scalar_comp [FiniteDimensional ℝ E]
    (u : E → ℝ) (g : ℝ → ℝ) (x : E)
    (hu : ContDiffAt ℝ 2 u x) (hg : ContDiffAt ℝ 2 g (u x)) :
    (Δ (g ∘ u)) x = deriv (deriv g) (u x)*gradientSquare u x + deriv g (u x)*(Δ u) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, gradientSquare,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact hessian_scalar_comp u g x _ hu hg

end Brezis
