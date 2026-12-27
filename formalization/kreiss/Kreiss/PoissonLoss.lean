import Kreiss.Coefficients

noncomputable section
namespace Kreiss
open Complex Polynomial Metric Real
open scoped ComplexConjugate

def r₀ (p : ℂ) := (1-‖p‖)/(1+‖p‖)
def loss (g : ℂ → ℂ) (k : ℕ) (w : ℂ) := V (mode k g w)
def expectation (p : ℂ) (f : ℂ → ℝ) := Avg (fun w => poissonKernel 0 p w * f w)

theorem poisson_min {p w : ℂ} (hp : ‖p‖ < 1) (hw : ‖w‖ = 1) :
    r₀ p ≤ poissonKernel 0 p w := by
  have hpos : 0 < ‖w-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by rintro rfl; linarith))
  rw [r₀, poissonKernel_def, sub_zero, sub_zero, hw]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he := norm_sub_le w p
  rw [hw] at he
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le he 2) (sub_nonneg.mpr hp.le)]

theorem poisson_cont {p : ℂ} (hp : ‖p‖ < 1) : ContinuousOn (poissonKernel 0 p) T := by
  simpa [T] using continuousOn_poissonKernel_sphere
    (c := 0) (R := 1) (w := p) (by simp [hp.ne])

theorem poisson_nn {p w : ℂ} (hp : ‖p‖ < 1) (hw : ‖w‖ = 1) :
    0 ≤ poissonKernel 0 p w :=
  (div_nonneg (sub_nonneg.mpr hp.le) (by positivity : 0 ≤ 1 + ‖p‖)).trans (poisson_min hp hw)

theorem loss_cont {g : ℂ → ℂ} (hg : ContinuousOn g T) (k : ℕ) : ContinuousOn (loss g k) T := by
  have hv : Continuous V := by unfold V; fun_prop
  exact hv.comp_continuousOn (mode_cont k hg)

variable {P Q : ℂ[X]} {n : ℕ} {p : ℂ}

theorem lemma_10i (hq : Regular Q) (hp : p ∈ inside P) (k : ℕ) :
    ‖p‖^(2*k) ≤ expectation p (loss (rat P Q) k) := by
  obtain ⟨hp',hp0⟩ := Multiset.mem_filter.mp hp
  have hz : P.eval p = 0 := isRoot_of_mem_roots hp'
  let g := rat P Q
  let f := fun w => w^k - g w
  have hf : DiffContOnCl ℂ f (ball 0 1) :=
    ((differentiable_id.pow k).differentiableOn.diffContOnCl).sub (hq.rat_diff P)
  have hc : ContinuousOn f T := (continuousOn_id.pow k).sub (hq.rat_cont P)
  have ha := hf.circleAverage_poissonKernel_smul (mem_ball_zero_iff.mpr hp0)
  have hnorm : ‖p‖^k ≤ Avg (fun w => poissonKernel 0 p w * ‖f w‖) := by
    have hh := norm_circleAverage_le_circleAverage_norm (f := poissonKernel 0 p • f) (c := 0) (R := 1)
    rw [ha, show f p = p^k by simp [f,g,rat,hz], norm_pow] at hh
    refine hh.trans_eq (circleAverage_congr_sphere ?_)
    intro w hw
    have hw' : ‖w‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hw
    change ‖poissonKernel 0 p w • f w‖ = _
    rw [ norm_smul, Real.norm_of_nonneg (poisson_nn hp0 hw')]
  let t := ‖p‖^k
  have hi : CI (fun w => poissonKernel 0 p w * ‖f w‖) :=
    ((poisson_cont hp0).mul hc.norm).circleIntegrable zero_le_one
  have hj : CI (fun w => poissonKernel 0 p w * loss g k w) :=
    ((poisson_cont hp0).mul (loss_cont (hq.rat_cont P) k)).circleIntegrable zero_le_one
  have h1 : CI (fun w => 2*t*(poissonKernel 0 p w * ‖f w‖)) := hi.const_smul (a := 2*t)
  have h2 : CI (fun w => t^2 * poissonKernel 0 p w) := (poisson_ci hp0).const_smul (a := t^2)
  have he : 2*t*Avg (fun w => poissonKernel 0 p w * ‖f w‖) - t^2 * Avg (poissonKernel 0 p) ≤
      expectation p (loss g k) := by
    rw [← avg_mul, ← avg_mul, Avg, Avg, ← circleAverage_fun_sub h1 h2]
    apply circleAverage_mono (h1.sub h2) hj
    intro w hw
    have hw' : ‖w‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hw
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw']; norm_num)
    have hfw : ‖f w‖ = ‖1 - mode k g w‖ := by
      have hh : f w = w^k * (1-mode k g w) := by
        simp [f, mode, mul_sub, hw0]
      rw [hh, norm_mul, norm_pow, hw', one_pow, one_mul]
    have hl : ‖f w‖^2 ≤ loss g k w := by rw [hfw]; exact le_max_left _ _
    have hb := mul_le_mul_of_nonneg_left
      (show 2*t*‖f w‖-t^2 ≤ loss g k w by nlinarith [sq_nonneg (t-‖f w‖)]) (poisson_nn hp0 hw')
    simp only [Pi.sub_apply]
    linarith
  rw [poisson_avg hp0] at he
  rw [mul_comm 2 k, pow_mul]
  have ht : 0 ≤ t := by unfold t; positivity
  change t^2 ≤ expectation p (loss g k)
  change t ≤ _ at hnorm
  nlinarith

theorem avg_re {f : ℂ → ℂ} (hf : CI f) : Avg (fun w => (f w).re) = (Avg f).re :=
  reCLM.circleAverage_comp_comm hf

theorem lemma_10ii (h : Full P Q n) (hp : ‖p‖ < 1) {k : ℕ} (_hk : n ≤ k) :
    r₀ p * ((k:ℝ)+1-n) / (k+1/2:ℝ) ≤ expectation p (loss (rat P Q) k) := by
  let g := rat P Q
  let z := mode k g
  have hr : 0 ≤ r₀ p := div_nonneg (sub_nonneg.mpr hp.le) (by positivity)
  have hh := coeff_bound (show 0 < n by have := h.hn; omega) h.hp h.hd h.hq h.hg k
  rw [h.count, Nat.cast_sub (by have := h.hn; omega), Nat.cast_one] at hh
  have hc : ((k:ℝ)+1-n)/(k+1/2:ℝ) ≤ 1 - (coeff g k).re := by
    rw [div_le_iff₀ (by positivity)]
    have he := mul_le_mul_of_nonneg_right (re_le_norm (coeff g k)) (by positivity : (0:ℝ) ≤ k+1/2)
    change 2 * _ * ‖coeff g k‖ ≤ _ at hh
    linarith
  have hz := mode_cont k (h.hq.rat_cont P)
  have hi : CI (fun w => (z w).re) := (continuous_re.comp_continuousOn hz).circleIntegrable zero_le_one
  have h1 := circleIntegrable_const (1:ℝ) (0:ℂ) 1
  have hj : CI (fun w => poissonKernel 0 p w * loss g k w) :=
    ((poisson_cont hp).mul (loss_cont (h.hq.rat_cont P) k)).circleIntegrable zero_le_one
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left hc hr).trans ?_
  have he : 1 - (coeff g k).re = Avg (fun w => 1 - (z w).re) := by
    rw [Avg, circleAverage_fun_sub h1 hi, circleAverage_const]
    exact congrArg (fun t => 1-t) (avg_re (hz.circleIntegrable zero_le_one)).symm
  rw [he, ← avg_mul]
  apply circleAverage_mono ((h1.sub hi).const_smul (a := r₀ p)) hj
  intro w hw
  have hw' : ‖w‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hw
  have hz' : (z w).re ≤ 1 := (re_le_norm _).trans ((norm_mode k g hw').le.trans (h.hg w hw'))
  exact mul_le_mul (poisson_min hp hw') (le_max_right _ _) (sub_nonneg.mpr hz') (poisson_nn hp hw')
end Kreiss
