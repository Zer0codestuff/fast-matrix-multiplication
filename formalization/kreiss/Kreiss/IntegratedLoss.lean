import Kreiss.PoissonLoss

noncomputable section
namespace Kreiss
open Complex Polynomial Metric Real
variable {P Q : ℂ[X]} {n : ℕ}

theorem Full.mean (h : Full P Q n) : CI (μ P Q n) ∧ Avg (μ P Q n) = n - 1/2 := by
  obtain ⟨hi,ha,_⟩ := inside_mean P
  obtain ⟨hj,hb⟩ := h.hq.b_mean n
  have he : μ P Q n = fun w => (1/2:ℝ) * (mass (inside P) w + b Q n w) := by
    ext w
    unfold μ a
    ring
  rw [he]
  refine ⟨(hi.add hj).const_smul (a := (1/2:ℝ)), ?_⟩
  rw [avg_mul, Avg, circleAverage_fun_add hi hj]
  unfold Avg at ha hb
  rw [ha, hb, h.count, Nat.cast_sub (by have := h.hn; omega), Nat.cast_one]
  ring

theorem Full.positive (h : Full P Q n) {w : ℂ} (hw : ‖w‖ = 1) :
    0 ≤ μ P Q n w := div_nonneg
  (add_nonneg ((inside_mean P).2.2 w hw) (h.hq.b_pos (by have := h.hn; omega) h.hd hw).le)
  (by norm_num)

theorem Full.dominates (h : Full P Q n) (k : ℕ) {w : ℂ} (hw : ‖w‖ = 1) :
    (mode k (shifted (rat P Q) 1) w).re ≤ μ P Q n w := by
  have ha : 0 ≤ a P w := (inside_mean P).2.2 w hw
  have he := lemma_9 h hw (u := w⁻¹^k) (by simp [norm_pow,hw])
  exact sub_nonneg.mp ((mul_nonneg (by positivity) (le_max_of_le_left (sq_nonneg _))).trans he)

theorem mass_loss (s : Multiset ℂ) (hs : ∀ p ∈ s, ‖p‖ < 1)
    {f : ℂ → ℝ} (hf : ContinuousOn f T) :
    CI (fun w => mass s w * f w) ∧
    Avg (fun w => mass s w * f w) = (s.map (fun p => expectation p f)).sum := by
  induction s using Multiset.induction_on with
  | zero =>
    simp only [show mass 0 = fun _ => 0 by ext; simp [mass], zero_mul,
      Multiset.map_zero, Multiset.sum_zero]
    exact ⟨circleIntegrable_const _ _ _, circleAverage_const _ _ _⟩
  | cons p s ih =>
    obtain ⟨hi,ha⟩ := ih (fun q hq => hs q (Multiset.mem_cons_of_mem hq))
    have hp := hs p (Multiset.mem_cons_self _ _)
    have hj : CI (fun w => poissonKernel 0 p w * f w) :=
      ((poisson_cont hp).mul hf).circleIntegrable zero_le_one
    simp only [mass_cons, add_mul, Multiset.map_cons, Multiset.sum_cons]
    refine ⟨hj.add hi, ?_⟩
    rw [Avg, circleAverage_fun_add hj hi, ← ha]
    rfl

theorem loss_71 (h : Full P Q n) (k : ℕ) :
    (1/2:ℝ) * ((inside P).map (fun p => expectation p (loss (rat P Q) k))).sum ≤
      n - 1/2 - (k+1/2:ℝ) * (coeff (rat P Q) k).re := by
  obtain ⟨hi,ha⟩ := mass_loss (inside P) (fun _ hp => (Multiset.mem_filter.mp hp).2)
    (loss_cont (h.hq.rat_cont P) k)
  let Z := mode k (shifted (rat P Q) 1)
  have hc : ContinuousOn Z T := mode_cont k (h.hq.shift_cont P 1)
  have hj : CI (fun w => (Z w).re) := (continuous_re.comp_continuousOn hc).circleIntegrable zero_le_one
  have he : (k+1/2:ℝ) * (coeff (rat P Q) k).re = Avg (fun w => (Z w).re) := by
    rw [avg_re (hc.circleIntegrable zero_le_one)]
    change _ = (coeff (shifted (rat P Q) 1) k).re
    rw [coeff_shift h.hq]
    simp [mul_re]
  rw [← ha, ← avg_mul, he, ← h.mean.2, Avg, Avg, Avg, ← circleAverage_fun_sub h.mean.1 hj]
  apply circleAverage_mono (hi.const_smul (a := (1/2:ℝ))) (h.mean.1.sub hj)
  intro w hw
  have hw' : ‖w‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hw
  have he' := lemma_9 h hw' (u := w⁻¹^k) (by simp [norm_pow,hw'])
  change 1/2 * (a P w * V (w⁻¹^k * rat P Q w)) ≤ μ P Q n w - (w⁻¹^k * shifted (rat P Q) 1 w).re
  linarith
end Kreiss
