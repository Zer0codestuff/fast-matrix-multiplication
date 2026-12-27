import Kreiss.PoissonTest

noncomputable section
namespace Kreiss
open Complex Polynomial Metric Real
open scoped ComplexConjugate

theorem kernel_comparison {p w : ℂ} (hp : ‖p‖ < 1) (hw : ‖w‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    r₀ p * poissonKernel 0 ((t:ℂ)*p) w ≤ r₀ ((t:ℂ)*p) * poissonKernel 0 p w := by
  let q := (t:ℂ)*p
  have he : ‖q‖ = t*‖p‖ := by rw [show q = _ from rfl, norm_mul, Complex.norm_of_nonneg ht]
  have hq : ‖q‖ < 1 := by rw [he]; exact (mul_le_of_le_one_left (norm_nonneg p) ht').trans_lt hp
  have hwp : 0 < ‖w-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by rintro rfl; linarith))
  have hwq : 0 < ‖w-q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => hq.ne (he ▸ hw)))
  have hh : (1+‖q‖)^2 * ‖w-p‖^2 ≤ (1+‖p‖)^2 * ‖w-q‖^2 := by
    have hr : -‖p‖ ≤ (w*conj p).re := by
      have hh := (abs_le.mp (abs_re_le_norm (w*conj p))).1
      simpa [hw] using hh
    have hr' : 0 ≤ 1-t*‖p‖^2 := by
      nlinarith [mul_le_of_le_one_left (sq_nonneg ‖p‖) ht',norm_nonneg p]
    have hn := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht') hr') (show 0 ≤ ‖p‖ + (w*conj p).re by linarith)
    have hq' : (w*conj q).re = t*(w*conj p).re := by
      unfold q
      rw [map_mul, conj_ofReal, mul_left_comm, mul_re (t:ℂ), ofReal_re, ofReal_im]
      ring
    rw [Complex.sq_norm (w-p), Complex.sq_norm (w-q), normSq_sub, normSq_sub,
      normSq_eq_norm_sq, normSq_eq_norm_sq, normSq_eq_norm_sq, hw, hq', he]
    linarith
  change _ * poissonKernel 0 q w ≤ r₀ q * _
  simp only [poissonKernel_def, hw, sub_zero, r₀]
  rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh
    (mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hq.le))]

theorem test_point {p : ℂ} (hp : ‖p‖ < 1) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (h : r₀ p ≤ s) :
    ∃ q : ℂ, ‖q‖ < 1 ∧ r₀ q = s ∧
      ∀ w : ℂ, ‖w‖ = 1 → r₀ p * poissonKernel 0 q w ≤ s * poissonKernel 0 p w := by
  by_cases hp0 : p = 0
  · have he : s = 1 := le_antisymm hs' (by simpa [r₀,hp0] using h)
    subst s
    exact ⟨p,hp,by simp [r₀,hp0],fun w _ => by simp [r₀,hp0]⟩
  let t := (1-s) / ((1+s)*‖p‖)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hs') (by positivity)
  have ht' : t ≤ 1 := by
    rw [r₀, div_le_iff₀ (by positivity)] at h
    rw [show t = _ from rfl, div_le_iff₀ (by positivity)]
    linarith
  have he : ‖(t:ℂ)*p‖ = t*‖p‖ := by rw [norm_mul, Complex.norm_of_nonneg ht]
  have hr : r₀ ((t:ℂ)*p) = s := by
    rw [r₀,he,div_eq_iff (by positivity)]
    unfold t
    field_simp
    ring
  refine ⟨_, ?_,hr,fun w hw => ?_⟩
  · rw [he]
    exact (mul_le_of_le_one_left (norm_nonneg p) ht').trans_lt hp
  · exact (kernel_comparison hp hw ht ht').trans_eq (by rw [hr])

theorem large_power_loss {P Q : ℂ[X]} {n k : ℕ} (h : Full P Q n) {p : ℂ} (hp : ‖p‖ < 1)
    (hk : 2*n ≤ k) (hr : 1 ≤ (2*(k:ℝ)-1) * r₀ p) :
    1/(8*(n:ℝ)) ≤ expectation p (loss (rat P Q) k) := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast h.hn
  have hn0 : (0:ℝ) < n := by linarith
  let ν := (k:ℝ)+1/2
  let s := 2*(n:ℝ)/ν
  have hν : 0 < ν := by unfold ν; positivity
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1 := (div_le_one hν).mpr (by
    have : 2*(n:ℝ) ≤ k := by exact_mod_cast hk
    unfold ν
    linarith)
  have hsν : s * ν = 2*n := div_mul_cancel₀ _ hν.ne'
  let f := loss (rat P Q) k
  have half (q : ℂ) (hq : ‖q‖ < 1) (hrq : s ≤ r₀ q) : 1/2 ≤ expectation q f := by
    have he := smooth_test h hq k
    change r₀ q * ν * (1-expectation q f) ≤ _ at he
    have h1 := mul_le_mul_of_nonneg_right hrq hν.le
    by_contra! hbad
    nlinarith
  rcases le_total s (r₀ p) with he|he
  · exact le_trans (by rw [div_le_iff₀ (by positivity)]; linarith) (half p hp he)
  obtain ⟨q,hq,hsq,hcomp⟩ := test_point hp hs hs' he
  have hc := loss_cont (h.hq.rat_cont P) k
  have hsum : r₀ p * expectation q f ≤ s * expectation p f := by
    unfold expectation
    rw [← avg_mul, ← avg_mul]
    have hi (z : ℂ) (hz : ‖z‖ < 1) : CI (fun w => poissonKernel 0 z w * f w) :=
      ((poisson_cont hz).mul hc).circleIntegrable zero_le_one
    apply circleAverage_mono ((hi q hq).const_smul (a := r₀ p)) ((hi p hp).const_smul (a := s))
    intro w hw
    have hw' : ‖w‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hw
    have hh := mul_le_mul_of_nonneg_right (hcomp w hw')
      (show 0 ≤ f w from le_max_of_le_left (sq_nonneg _))
    change r₀ p * (poissonKernel 0 q w * f w) ≤ s * (poissonKernel 0 p w * f w)
    simpa only [mul_assoc] using hh
  have hr0 : 0 ≤ r₀ p := div_nonneg (sub_nonneg.mpr hp.le) (by positivity)
  have hh := (mul_le_mul_of_nonneg_left (half q hq hsq.ge) hr0).trans hsum
  have hνr : 1 ≤ 2*ν*r₀ p := by unfold ν; linarith
  rw [div_le_iff₀ (by positivity)]
  change 1 ≤ expectation p f * _
  linarith only [mul_le_mul_of_nonneg_right hh hν.le, hνr,
    congrArg (fun x => x * expectation p f) hsν]
end Kreiss
