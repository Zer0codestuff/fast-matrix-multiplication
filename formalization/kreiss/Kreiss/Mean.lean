import Kreiss.Shift

noncomputable section
namespace Kreiss
open Complex Polynomial Metric Real
open scoped ComplexConjugate

abbrev Avg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) :=
  circleAverage f 0 1
abbrev CI {E : Type*} [NormedAddCommGroup E] (f : ℂ → E) :=
  CircleIntegrable f 0 1

theorem avg_mul (a : ℝ) (f : ℂ → ℝ) : Avg (fun w => a * f w) = a * Avg f :=
  circleAverage_fun_smul (a := a) (f := f)

theorem poisson_ci {p : ℂ} (hp : ‖p‖ < 1) : CI (poissonKernel 0 p) := by
  apply ContinuousOn.circleIntegrable'
  apply continuousOn_poissonKernel_sphere
  simp [hp.ne]

theorem poisson_avg {p : ℂ} (hp : ‖p‖ < 1) : Avg (poissonKernel 0 p) = 1 := by
  have hf : DiffContOnCl ℂ (fun _ : ℂ => (1:ℂ)) (ball 0 1) := diffContOnCl_const
  have h := hf.circleAverage_poissonKernel_smul (mem_ball_zero_iff.mpr hp)
  apply ofReal_injective
  change ofRealCLM (Avg (poissonKernel 0 p)) = _
  rw [← ofRealCLM.circleAverage_comp_comm (poisson_ci hp)]
  change circleAverage (fun z => poissonKernel 0 p z • (1:ℂ)) 0 1 = 1 at h
  simpa [Function.comp_def, Complex.real_smul] using h

theorem mass_mean (s : Multiset ℂ) (hs : ∀ p ∈ s, ‖p‖ < 1) :
    CI (mass s) ∧ Avg (mass s) = (s.card:ℝ) ∧ ∀ w : ℂ, ‖w‖ = 1 → 0 ≤ mass s w := by
  induction s using Multiset.induction_on with
  | zero =>
    simp only [show mass 0 = fun _ => 0 by ext; simp [mass], Multiset.card_zero, Nat.cast_zero]
    exact ⟨circleIntegrable_const _ _ _, circleAverage_const _ _ _, fun _ _ => le_rfl⟩
  | cons p s ih =>
    obtain ⟨hi,ha,hpos⟩ := ih (fun q hq => hs q (Multiset.mem_cons_of_mem hq))
    have hp := hs p (Multiset.mem_cons_self _ _)
    rw [show mass (p ::ₘ s) = fun w => poissonKernel 0 p w + mass s w by ext; rw [mass_cons]]
    refine ⟨(poisson_ci hp).add hi, ?_, ?_⟩
    · rw [Avg, circleAverage_fun_add (poisson_ci hp) hi]
      change Avg (poissonKernel 0 p) + Avg (mass s) = _
      rw [poisson_avg hp, ha]
      simp [add_comm]
    · intro w hw
      apply add_nonneg _ (hpos w hw)
      simp only [poissonKernel_def, sub_zero, hw]
      exact div_nonneg (by nlinarith [norm_nonneg p]) (sq_nonneg _)

theorem inside_mean (P : ℂ[X]) :
    CI (mass (inside P)) ∧ Avg (mass (inside P)) = ((inside P).card:ℝ) ∧
    ∀ w : ℂ, ‖w‖ = 1 → 0 ≤ mass (inside P) w :=
  mass_mean _ (fun _ h => (Multiset.mem_filter.mp h).2)

theorem Regular.b_mean {Q : ℂ[X]} (hq : Regular Q) (n : ℕ) :
    CI (b Q n) ∧ Avg (b Q n) = n := by
  have hf : DiffContOnCl ℂ (L Q) (ball 0 |(1:ℝ)|) := by
    rw [abs_one]
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0:ℂ) one_ne_zero]
    intro w hw
    exact (((hasDerivAt_id' w).mul ((derivative Q).hasDerivAt w)).div
      (Q.hasDerivAt w) (hq w (mem_closedBall_zero_iff.mp hw))).differentiableAt.differentiableWithinAt
  have hc : ContinuousOn (L Q) (sphere 0 |(1:ℝ)|) := by
    apply hf.continuousOn.mono
    rw [closure_ball (0:ℂ) (by norm_num : |(1:ℝ)| ≠ 0)]
    exact sphere_subset_closedBall
  have hi : CI (reCLM ∘ L Q) := (continuous_re.comp_continuousOn hc).circleIntegrable'
  have ha := reCLM.circleAverage_comp_comm (R := 1) hc.circleIntegrable'
  rw [hf.circleAverage, show L Q 0 = 0 by simp [L], map_zero] at ha
  have h2 : CI (fun w => 2 * (reCLM ∘ L Q) w) := hi.const_smul (a := (2:ℝ))
  have h1 := circleIntegrable_const (n:ℝ) (0:ℂ) 1
  refine ⟨h1.sub h2, ?_⟩
  change Avg (fun w => (n:ℝ) - 2 * (reCLM ∘ L Q) w) = _
  rw [Avg, circleAverage_fun_sub h1 h2, circleAverage_const]
  change (n:ℝ) - Avg (fun w => 2 * (reCLM ∘ L Q) w) = _
  rw [avg_mul, Avg, ha]
  ring

theorem Regular.shift_ci {Q : ℂ[X]} (hq : Regular Q) (P : ℂ[X]) (d : ℕ) :
    CI (fun w => ‖shifted (rat P Q) d w‖) := by
  apply ContinuousOn.circleIntegrable zero_le_one
  intro w hw
  have he := hq w (mem_sphere_zero_iff_norm.mp hw).le
  have hd : AnalyticAt ℂ (rat P Q) w := (P.differentiable.analyticAt w).div (Q.differentiable.analyticAt w) he
  exact ((continuousAt_id.mul hd.deriv.continuousAt).add
    (continuousAt_const.mul hd.continuousAt)).norm.continuousWithinAt

theorem proposition_8 {P Q : ℂ[X]} {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) (hp : P.natDegree ≤ m)
    (hd : Q.natDegree ≤ n) (hq : Regular Q)
    (hg : ∀ z : ℂ, ‖z‖ = 1 → ‖rat P Q z‖ ≤ 1) :
    2 * Avg (fun w => ‖shifted (rat P Q) (n-m) w‖) ≤ n + ((inside P).card:ℝ) := by
  obtain ⟨hi,ha,hpos⟩ := inside_mean P
  obtain ⟨hb,hba⟩ := hq.b_mean n
  rw [← ha, ← hba, ← avg_mul, ← circleAverage_fun_add hb hi]
  apply circleAverage_mono ((hq.shift_ci P (n-m)).const_smul (a := (2:ℝ))) (hb.add hi)
  intro w hw
  have hw' : ‖w‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hw
  have h := (ellipse_bounds (hq.b_pos hn hd hw') (lemma_7 hn hm hp hd hq hg hw')).1
  change 2 * ‖shifted (rat P Q) (n-m) w‖ ≤ b Q n w + mass (inside P) w
  have h0 := hpos w hw'
  by_cases he : P.eval w = 0
  · have hz : rat P Q w = 0 := by simp [rat, he]
    rw [hz, norm_zero, map_zero, mul_zero, zero_re] at h
    linarith
  rw [log_shift he (hq w hw'.le), Nat.cast_sub hm] at h
  have hl := numerator_bound P hw' he
  have hp' : (P.natDegree:ℝ) ≤ m := by exact_mod_cast hp
  have hh : 2 * (L P w).re ≤ m + mass (inside P) w := by linarith
  have hl' := mul_le_mul_of_nonneg_right hh (sq_nonneg ‖rat P Q w‖)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hg w hw') 2
  have hfin := mul_le_mul_of_nonneg_left hsq h0
  unfold b at *
  linarith only [h,hl',hfin]
end Kreiss
