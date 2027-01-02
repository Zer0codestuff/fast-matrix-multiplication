import LaplacianChain

open Filter
open scoped Topology InnerProductSpace Laplacian BigOperators
namespace Brezis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Parseval identifies the squared derivative norm appearing in the chain rule. -/
theorem gradientSquare_eq_norm_gradient (u : E → ℝ) (x : E) :
    gradientSquare u x = ‖gradient u x‖^2 := by
  unfold gradientSquare
  simp_rw [← inner_gradient_left]
  exact OrthonormalBasis.sum_sq_inner_left _ _

/-- Ordinary exp specialization of the Laplacian chain rule. -/
theorem laplacian_exp_comp (u : E → ℝ) (x : E) (hu : ContDiffAt ℝ 2 u x) :
    (Δ (fun y => Real.exp (u y))) x = Real.exp (u x)*(gradientSquare u x + (Δ u) x) := by
  change (Δ (Real.exp ∘ u)) x = _
  rw [laplacian_scalar_comp u Real.exp x hu Real.contDiff_exp.contDiffAt, Real.deriv_exp, Real.deriv_exp]
  ring

/-- At a negative minimum of w/ψ, an explicit positive barrier with
    Δψ/ψ<−C contradicts Δw≤C|w|.  This uses a smooth touching function,
    not any weak negative-part or Sobolev argument. -/
theorem positive_barrier_impossible_negative_minimum (w ψ : E → ℝ) (x : E) (C : ℝ)
    (hw : ContDiffAt ℝ 2 w x) (hψ : ContDiffAt ℝ 2 ψ x)
    (hpos : 0 < ψ x) (hneg : w x < 0)
    (hmin : IsLocalMin (fun y => w y / ψ y) x)
    (hΔw : (Δ w) x ≤ C*(-w x)) (hΔψ : (Δ ψ) x < -(C*ψ x)) : False := by
  let a := w x/ψ x
  have ha : a < 0 := div_neg_of_neg_of_pos hneg hpos
  have haeq : a*ψ x = w x := div_mul_cancel₀ _ hpos.ne'
  have hp : ∀ᶠ y in 𝓝 x, 0 < ψ y := hψ.continuousAt.eventually (Ioi_mem_nhds hpos)
  have hm : IsLocalMin (w-a • ψ) x := by
    change ∀ᶠ y in 𝓝 x, w x-a*ψ x ≤ w y-a*ψ y
    filter_upwards [hmin, hp] with y hy hyp
    rw [haeq, sub_self]
    exact sub_nonneg.mpr ((le_div_iff₀ hyp).mp hy)
  have hc : ContDiffAt ℝ 2 (a • ψ) x := hψ.const_smul a
  have hns := laplacian_nonneg_of_local_min (w-a • ψ) x (hw.sub hc) hm
  rw [hw.laplacian_sub hc, InnerProductSpace.laplacian_smul a hψ] at hns
  change 0 ≤ (Δ w) x - a*(Δ ψ) x at hns
  have hmul := mul_lt_mul_of_neg_left hΔψ ha
  have hstrict : C*(-w x) < a*(Δ ψ) x := by
    calc
      _ = a*(-(C*ψ x)) := by rw [← haeq]; ring
      _ < _ := hmul
  linarith

/-- Exact Laplacian of the radius squared. -/
theorem laplacian_norm_sq (x : E) : (Δ (fun y : E => ‖y‖^2)) x = 2*(Module.finrank ℝ E : ℝ) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, fderiv_norm_sq]
  have hlin : fderiv ℝ (2 • ⇑(innerSL ℝ (E := E))) x = 2 • innerSL ℝ := by
    change fderiv ℝ (⇑(2 • (innerSL ℝ (E := E)))) x = _
    rw [ContinuousLinearMap.fderiv]
  rw [hlin]
  simp
  change (∑ i, (2:ℝ)*⟪(stdOrthonormalBasis ℝ E) i, (stdOrthonormalBasis ℝ E) i⟫_ℝ) = _
  simp [OrthonormalBasis.norm_eq_one]
  ring

end Brezis
