import Kreiss.MainTheorem
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace Kreiss
open Complex Polynomial Metric Real Set Filter

theorem avg_extreme {f : ℂ → ℝ} (hc : ContinuousOn f T) {M : ℝ}
    (hu : ∀ w : ℂ, ‖w‖ = 1 → f w ≤ M) (he : Avg f = M) {w : ℂ} (hw : ‖w‖ = 1) :
    f w = M := by
  refine (hu w hw).eq_or_lt.resolve_right fun hlt => ?_
  have hw' : w ∈ sphere (0:ℂ) |(1:ℝ)| := by simpa using hw
  rw [← image_circleMap_Ioc] at hw'
  obtain ⟨θ,hθ,rfl⟩ := hw'
  have hh : Avg f < Avg (fun _ => M) := by
    rw [Avg, Avg, circleAverage_def, circleAverage_def, smul_eq_mul, smul_eq_mul]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      two_pi_pos _ continuousOn_const (fun t _ => hu _ (by simp))
      ⟨θ,Ioc_subset_Icc_self hθ,hlt⟩
    exact hc.comp (continuous_circleMap _ _).continuousOn
      (fun t _ => circleMap_mem_sphere _ zero_le_one _)
  rw [he, Avg, circleAverage_const] at hh
  exact lt_irrefl _ hh

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem norm_attained [FiniteDimensional ℂ E] [Nontrivial E] (T : E →L[ℂ] E) :
    ∃ x : E, ‖x‖ = 1 ∧ ‖T x‖ = ‖T‖ := by
  let := FiniteDimensional.proper ℂ E
  obtain ⟨x,hx,he⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) T.continuous.norm.continuousOn
  have hx' := mem_sphere_zero_iff_norm.mp hx
  refine ⟨x,hx',le_antisymm (by simpa [hx'] using T.le_opNorm x) ?_⟩
  exact ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
    (fun y hy => he (mem_sphere_zero_iff_norm.mpr hy))

theorem support_unique {x : E} (hx : ‖x‖ = 1) (hd : DifferentiableAt ℝ (fun y : E => ‖y‖) x)
    {M : ℝ} (f g : E →L[ℂ] ℂ)
    (hf : ∀ y, ‖f y‖ ≤ M * ‖y‖) (hg : ∀ y, ‖g y‖ ≤ M * ‖y‖)
    (hfx : (f x).re = M) (hgx : (g x).re = M) : f = g := by
  let H := fun y : E => M * ‖y‖
  have aux (l : E →L[ℂ] ℂ) (hl : ∀ y, ‖l y‖ ≤ M * ‖y‖) (hlx : (l x).re = M) :
      ∀ y, (l y).re = fderiv ℝ H x y := by
    let r := reCLM.comp (l.restrictScalars ℝ)
    have hmin : IsLocalMin (H - ⇑r) x := by
      apply Eventually.of_forall
      intro y
      change M * ‖x‖ - (l x).re ≤ M * ‖y‖ - (l y).re
      rw [hx,mul_one,hlx]
      linarith [(re_le_norm _).trans (hl y)]
    have he := hmin.fderiv_eq_zero
    rw [fderiv_sub (hd.const_mul M) r.differentiableAt, r.fderiv, sub_eq_zero] at he
    intro y
    exact DFunLike.congr_fun he.symm y
  have he (y : E) := (aux f hf hfx y).trans (aux g hg hgx y).symm
  ext y
  apply Complex.ext
  · exact he y
  · have hh := he (I • y)
    simp only [map_smul,smul_eq_mul,I_mul_re,neg_inj] at hh
    exact hh

theorem support_contradiction {A : E →L[ℂ] E} {k : ℕ} (hk : 0 < k)
    {φ ψ : E →L[ℂ] ℂ} (h1 : ∀ y, φ y = ψ y - ψ (A y))
    (h2 : ∀ y, (-1:ℂ)^k * φ y = ψ y + ψ (A y)) :
    ∀ x, φ ((A^k) x) = 0 := by
  have hs : (-1:ℂ)^k = 1 ∨ (-1:ℂ)^k = -1 := by
    rcases Nat.even_or_odd k with he|ho
    · exact Or.inl he.neg_one_pow
    · exact Or.inr ho.neg_one_pow
  rcases hs with he|he
  · have hh (y : E) : ψ (A y) = 0 := by
      have hh := h2 y
      rw [he,one_mul,h1 y] at hh
      linear_combination -hh/2
    intro x
    rw [h1,hh,sub_zero]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ']
    exact hh _
  · have hh (y : E) : ψ y = 0 := by
      have hh := h2 y
      rw [he,neg_one_mul,h1 y] at hh
      linear_combination -hh/2
    intro x
    rw [h1,hh,hh,sub_zero]
end Kreiss
