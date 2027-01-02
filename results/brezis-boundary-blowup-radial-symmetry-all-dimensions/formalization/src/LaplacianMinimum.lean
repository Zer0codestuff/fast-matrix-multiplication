import BrezisPrelude
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.Laplacian

open Filter
open scoped Topology InnerProductSpace Laplacian
namespace Brezis

/-- The necessary second derivative sign, obtained from the usual sufficient
    test plus local constancy if both a maximum and a minimum occur. -/
theorem real_second_nonneg_of_local_min (g : ℝ → ℝ) (x : ℝ)
    (hmin : IsLocalMin g x) (hc : ContinuousAt g x) : 0 ≤ deriv (deriv g) x := by
  by_contra! hn
  have hmax := isLocalMax_of_deriv_deriv_neg hn hmin.deriv_eq_zero hc
  have heq : g =ᶠ[𝓝 x] fun _ => g x := by
    filter_upwards [hmin, hmax] with y hlo hhi
    exact le_antisymm hhi hlo
  have hz := heq.deriv.deriv_eq
  simp at hz
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Second derivative on a line equals the same-direction Fréchet Hessian.
    Only C² at the given point is needed, not global smoothness. -/
theorem line_second_eq_hessian (u : E → ℝ) (x e : E) (hu : ContDiffAt ℝ 2 u x) :
    deriv (deriv (fun t : ℝ => u (x+t•e))) 0 =
      fderiv ℝ (fderiv ℝ u) x e e := by
  let l : ℝ → E := fun t => x+t•e
  have hl : ∀ t, HasDerivAt l e t := by
    intro t
    dsimp [l]
    simpa using ((hasDerivAt_id t).smul_const e).const_add x
  have hl0 : l 0 = x := by simp [l]
  have hlt : Tendsto l (𝓝 0) (𝓝 x) := hl0 ▸ (hl 0).continuousAt
  have heq : deriv (u ∘ l) =ᶠ[𝓝 0] fun t => fderiv ℝ u (l t) e := by
    filter_upwards [hlt.eventually (hu.eventually (by norm_num))] with t ht
    exact (HasFDerivAt.comp_hasDerivAt t (ht.differentiableAt (by norm_num)).hasFDerivAt (hl t)).deriv
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hline := HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hd.hasFDerivAt (hl 0) hl0.symm
  have happ := hline.clm_apply (hasDerivAt_const (0:ℝ) e)
  calc
    _ = deriv (fun t => fderiv ℝ u (l t) e) 0 := heq.deriv_eq
    _ = _ := by simpa [Function.comp_def] using happ.deriv

/-- The actual arbitrary-dimensional Laplacian has nonnegative sign at a
    local minimum of a C² function. This is the pointwise maximum-principle
    prerequisite for the explicit scalar barriers. -/
theorem laplacian_nonneg_of_local_min [FiniteDimensional ℝ E]
    (u : E → ℝ) (x : E) (hu : ContDiffAt ℝ 2 u x) (hmin : IsLocalMin u x) : 0 ≤ (Δ u) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply Finset.sum_nonneg
  intro i hi
  let e := (stdOrthonormalBasis ℝ E) i
  have hline : ContinuousAt (fun t : ℝ => x+t•e) 0 := by fun_prop
  have hl0 : x+(0:ℝ)•e=x := by simp
  have hmin' : IsLocalMin (fun t : ℝ => u (x+t•e)) 0 := by
    apply IsLocalMin.comp_continuous _ hline
    simpa using hmin
  have hc : ContinuousAt (fun t : ℝ => u (x+t•e)) 0 := by
    exact ContinuousAt.comp (by simpa using hu.continuousAt) hline
  have hs := real_second_nonneg_of_local_min _ _ hmin' hc
  rw [line_second_eq_hessian u x e hu] at hs
  rw [iteratedFDeriv_two_apply]
  simpa [e] using hs

end Brezis
