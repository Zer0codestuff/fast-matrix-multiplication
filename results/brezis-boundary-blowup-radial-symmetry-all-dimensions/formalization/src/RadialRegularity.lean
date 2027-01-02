import RadialKernel

open MeasureTheory Set intervalIntegral
open scoped Interval
namespace Brezis.RadialKernel

/-- The flux is integrable over any interval with strictly positive endpoints. -/
theorem flux_interval_integrable_pos (m : ℕ) (h : ℝ → ℝ) (hh : Continuous h)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable (flux m h) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  have ht' : 0 < t := by
    rcases le_total a b with hle | hge
    · rw [uIcc_of_le hle] at ht; exact ha.trans_le ht.1
    · rw [uIcc_comm, uIcc_of_le hge] at ht; exact hb.trans_le ht.1
  exact (flux_hasDerivAt m h hh t ht').continuousAt.continuousWithinAt

/-- At the center the flux is exactly zero in its integral definition. -/
theorem flux_zero (m : ℕ) (h : ℝ → ℝ) : flux m h 0 = 0 := by simp [flux, cumulative]

/-- On a genuine constant-profile interval the radial repair potential is
    an exact quadratic in radius, including the origin. Consequently the
    spatial function is smooth there, not a purported singular solution. -/
theorem profile_quadratic_near_center (m : ℕ) (h : ℝ → ℝ) (hh : Continuous h)
    (c δ R s : ℝ) (hδ : 0 < δ) (hR : 0 < R) (hs : 0 ≤ s) (hsδ : s ≤ δ)
    (hconst : ∀ t ∈ Icc (0:ℝ) δ, h t = c) :
    profile m h R s = profile m h R δ + c*(s^2-δ^2)/(2*(m+1:ℝ)) := by
  have hlin : ∀ t ∈ Icc (0:ℝ) δ, flux m h t = c*t/(m+1:ℝ) := by
    intro t ht
    by_cases hz : t = 0
    · simp [hz, flux_zero]
    · exact flux_constant_near_center m h c t (lt_of_le_of_ne ht.1 (Ne.symm hz))
        (fun z hz' => hconst z ⟨hz'.1, hz'.2.trans ht.2⟩)
  have heq : EqOn (flux m h) (fun t => (c/(m+1:ℝ))*t) (uIcc s δ) := by
    intro t ht
    rw [uIcc_of_le hsδ] at ht
    rw [hlin t ⟨hs.trans ht.1,ht.2⟩]
    ring
  have hi : IntervalIntegrable (flux m h) volume s δ := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.congr _ heq
    fun_prop
  have hj := flux_interval_integrable_pos m h hh δ R hδ hR
  have hadd := integral_add_adjacent_intervals hi hj
  have hint : (∫ t in s..δ, flux m h t) = c*(δ^2-s^2)/(2*(m+1:ℝ)) := by
    rw [integral_congr heq, intervalIntegral.integral_const_mul, integral_id]
    have hm : (m:ℝ)+1 ≠ 0 := by positivity
    field_simp [hm] <;> ring
  unfold profile
  rw [← hadd, hint]
  ring

/-- If the profile vanishes beyond R₀ and its total cumulative radial mass
    is exactly zero there, the cumulative integral remains identically zero. -/
theorem cumulative_zero_after_support (m : ℕ) (h : ℝ → ℝ) (hh : Continuous h)
    (R₀ s : ℝ) (hs : R₀ ≤ s)
    (hzero : cumulative m h R₀ = 0) (hsupp : ∀ t ≥ R₀, h t = 0) :
    cumulative m h s = 0 := by
  have hc : Continuous (fun t : ℝ => t^m*h t) := (continuous_id.pow m).mul hh
  have htail : (∫ t in R₀..s, t^m*h t) = 0 := by
    rw [show (∫ t in R₀..s, t^m*h t) = ∫ _ in R₀..s, (0:ℝ) by
        apply integral_congr
        intro t ht
        rw [uIcc_of_le hs] at ht
        change t^m*h t = 0
        rw [hsupp t ht.1,mul_zero], intervalIntegral.integral_zero]
  have hadd := integral_add_adjacent_intervals (μ := volume) (hc.intervalIntegrable 0 R₀) (hc.intervalIntegrable R₀ s)
  change cumulative m h R₀ + (∫ t in R₀..s, t^m*h t) = cumulative m h s at hadd
  linarith

/-- The actual repair profile is zero outside a zero-mass support interval.
    This gives compact support with no boundary derivative discontinuity,
    after choosing both smooth bump profiles to vanish near the outer radius. -/
theorem profile_zero_after_support (m : ℕ) (h : ℝ → ℝ) (hh : Continuous h)
    (R₀ R s : ℝ) (hR : R₀ ≤ R) (hs : R₀ ≤ s)
    (hzero : cumulative m h R₀ = 0) (hsupp : ∀ t ≥ R₀, h t = 0) :
    profile m h R s = 0 := by
  have heq : EqOn (flux m h) (fun _ => 0) (uIcc s R) := by
    intro t ht
    have ht' : R₀ ≤ t := by
      rcases le_total s R with hle | hge
      · rw [uIcc_of_le hle] at ht; exact hs.trans ht.1
      · rw [uIcc_comm, uIcc_of_le hge] at ht; exact hR.trans ht.1
    unfold flux
    rw [cumulative_zero_after_support m h hh R₀ t ht' hzero hsupp, zero_div]
  unfold profile
  rw [integral_congr heq, intervalIntegral.integral_zero, neg_zero]

end Brezis.RadialKernel
