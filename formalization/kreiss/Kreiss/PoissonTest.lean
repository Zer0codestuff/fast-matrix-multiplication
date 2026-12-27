import Kreiss.IntegratedLoss

noncomputable section
namespace Kreiss
open Complex Polynomial Metric Real
open scoped ComplexConjugate

def dPoisson (p w : ℂ) : ℝ := ((-2*p*w*I)/(w-p)^2).re

theorem poisson_deriv {p : ℂ} (hp : ‖p‖ < 1) (θ : ℝ) :
    HasDerivAt (fun t => poissonKernel 0 p (circleMap 0 1 t))
      (dPoisson p (circleMap 0 1 θ)) θ := by
  have hw : circleMap 0 1 θ - p ≠ 0 :=
    sub_ne_zero.mpr (fun he => hp.ne (by rw [← he]; simp))
  have hd := hasDerivAt_circleMap 0 1 θ
  have hf := (hd.add_const p).fun_div (hd.sub_const p) hw
  simp only [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply,
    herglotzRieszKernel_def, sub_zero]
  refine (reCLM.hasFDerivAt.comp_hasDerivAt θ hf).congr_deriv ?_
  unfold dPoisson
  change Complex.re _ = _
  congr 2
  ring

theorem poisson_bounds {p w : ℂ} (hp : ‖p‖ < 1) (hw : ‖w‖ = 1) :
    r₀ p * poissonKernel 0 p w ≤ 1 ∧
    r₀ p * |dPoisson p w| ≤ 1/2 * poissonKernel 0 p w := by
  have h0 := norm_sub_norm_le w p
  rw [hw] at h0
  have hr : 0 < 1 - ‖p‖ := by linarith
  have hpos : 0 < ‖w-p‖ := hr.trans_le h0
  simp only [poissonKernel_def, sub_zero, hw]
  constructor
  · rw [r₀, div_mul_div_comm, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h0 2)
      (by positivity : 0 ≤ 1+‖p‖)]
  · have hh : |dPoisson p w| ≤ 2*‖p‖ / ‖w-p‖^2 := by
      unfold dPoisson
      refine (abs_re_le_norm _).trans_eq ?_
      simp [norm_pow, hw]
    apply (mul_le_mul_of_nonneg_left hh (show 0 ≤ r₀ p from div_nonneg hr.le (by positivity))).trans
    rw [r₀]
    field_simp
    nlinarith [mul_nonneg hr.le (sq_nonneg (1-‖p‖))]

theorem dPoisson_cont {p : ℂ} (hp : ‖p‖ < 1) : ContinuousOn (dPoisson p) T := by
  have he : ∀ w ∈ T, (w-p)^2 ≠ 0 := fun w hw =>
    pow_ne_zero _ (sub_ne_zero.mpr (by rintro rfl; exact hp.ne (mem_sphere_zero_iff_norm.mp hw)))
  exact continuous_re.comp_continuousOn
    ((show ContinuousOn (fun w : ℂ => -2*p*w*I) T by fun_prop).div
      (show ContinuousOn (fun w : ℂ => (w-p)^2) T by fun_prop) he)

def byParts (p : ℂ) (g : ℂ → ℂ) (k : ℕ) (w : ℂ) :=
  dPoisson p w * (mode k g w).im + poissonKernel 0 p w *
    ((mode k (shifted g 1) w).re - (k+1/2:ℝ)*(mode k g w).re)

variable {P Q : ℂ[X]} {n : ℕ} {p : ℂ}

theorem poisson_parts (hq : Regular Q) (hp : ‖p‖ < 1) (k : ℕ) :
    CI (byParts p (rat P Q) k) ∧ Avg (byParts p (rat P Q) k) = 0 := by
  have hz := mode_cont k (hq.rat_cont P)
  have hZ := mode_cont k (hq.shift_cont P 1)
  have hc : ContinuousOn (byParts p (rat P Q) k) T :=
    ((dPoisson_cont hp).mul (continuous_im.comp_continuousOn hz)).add
      ((poisson_cont hp).mul ((continuous_re.comp_continuousOn hZ).sub
      (continuousOn_const.mul (continuous_re.comp_continuousOn hz))))
  have hi := hc.circleIntegrable zero_le_one
  refine ⟨hi, ?_⟩
  let f := fun t => poissonKernel 0 p (circleMap 0 1 t) * (mode k (rat P Q) (circleMap 0 1 t)).im
  have hd (θ : ℝ) : HasDerivAt f (byParts p (rat P Q) k (circleMap 0 1 θ)) θ :=
    (poisson_deriv hp θ).fun_mul (ode_72 k θ (hq.rat_da P (by simp)))
  rw [Avg, circleAverage_def, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ) hi]
  simp [f, circleMap_zero, exp_two_pi_mul_I]

/-- A smooth test kernel gives a direct estimate uniform in the large-power range. -/
theorem smooth_test (h : Full P Q n) (hp : ‖p‖ < 1) (k : ℕ) :
    r₀ p * (k+1/2:ℝ) * (1 - expectation p (loss (rat P Q) k)) ≤ n := by
  let g := rat P Q
  let t := r₀ p * (k+1/2:ℝ)
  let W := poissonKernel 0 p
  have hr : 0 ≤ r₀ p := div_nonneg (sub_nonneg.mpr hp.le) (by positivity)
  have ht : 0 ≤ t := by unfold t; positivity
  obtain ⟨hi,ha⟩ := poisson_parts (P := P) h.hq hp k
  have hj : CI (fun w => W w * loss g k w) :=
    ((poisson_cont hp).mul (loss_cont (h.hq.rat_cont P) k)).circleIntegrable zero_le_one
  have h1 : CI (fun w => t * (W w - W w * loss g k w)) :=
    ((poisson_ci hp).sub hj).const_smul (a := t)
  have h2 : CI (fun w => r₀ p * byParts p g k w) := hi.const_smul (a := r₀ p)
  have h3 : CI (fun w => 1/2 * W w) := (poisson_ci hp).const_smul (a := (1/2:ℝ))
  have he : t * (Avg W - Avg (fun w => W w * loss g k w)) + r₀ p * Avg (byParts p g k) ≤
      Avg (μ P Q n) + 1/2 * Avg W := by
    have hh : Avg W - Avg (fun w => W w * loss g k w) =
        Avg (fun w => W w - W w * loss g k w) := (circleAverage_fun_sub (poisson_ci hp) hj).symm
    rw [hh, ← avg_mul, ← avg_mul, ← avg_mul, Avg, Avg, Avg, Avg,
      ← circleAverage_fun_add h1 h2, ← circleAverage_fun_add h.mean.1 h3]
    apply circleAverage_mono (h1.add h2) (h.mean.1.add h3)
    intro w hw
    have hw' : ‖w‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hw
    have hW : 0 ≤ W w := poisson_nn hp hw'
    obtain ⟨hb,hb'⟩ := poisson_bounds hp hw'
    have hZ := (mul_le_mul_of_nonneg_left (h.dominates k hw') (mul_nonneg hr hW)).trans
      (mul_le_of_le_one_left (h.positive hw') hb)
    have hz : |(mode k g w).im| ≤ 1 :=
      (abs_im_le_norm _).trans ((norm_mode k g hw').le.trans (h.hg w hw'))
    have hd : r₀ p * (dPoisson p w * (mode k g w).im) ≤ 1/2 * W w := by
      refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) hr).trans hb'
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hz
    have hl : 1 - (mode k g w).re ≤ loss g k w := le_max_right _ _
    have hl' := mul_le_mul_of_nonneg_left hl (mul_nonneg ht hW)
    simp only [Pi.add_apply, byParts, t, W] at *
    unfold g at *
    linarith only [hd, hZ, hl']
  have hw : Avg W = 1 := poisson_avg hp
  rw [hw, h.mean.2, show Avg (byParts p g k) = 0 from ha] at he
  change t * (1 - Avg (fun w => W w * loss g k w)) ≤ _
  linarith
end Kreiss
