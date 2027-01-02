import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open MeasureTheory Set intervalIntegral Filter
open scoped Interval Topology
namespace Brezis.RadialKernel

/-- The actual scalar radial cumulative integral, with exponent m=n−1. -/
noncomputable def cumulative (m : ℕ) (h : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..r, t^m*h t

/-- The radial derivative of the compact Laplace-repair profile; no singular
    fundamental solution is used. -/
noncomputable def flux (m : ℕ) (h : ℝ → ℝ) (r : ℝ) : ℝ :=
  cumulative m h r / r^m

/-- Actual FTC for the radial cumulative integral. -/
theorem cumulative_hasDerivAt (m : ℕ) (h : ℝ → ℝ) (hh : Continuous h) (r : ℝ) :
    HasDerivAt (cumulative m h) (r^m*h r) r := by
  have hc : Continuous (fun t : ℝ => t^m*h t) := (continuous_id.pow m).mul hh
  exact integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Exact ordinary differential identity v′ + (m/r) v = h, for r>0,
    derived from the actual integral and quotient, not a presumed ODE solution. -/
theorem flux_hasDerivAt (m : ℕ) (h : ℝ → ℝ) (hh : Continuous h) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (flux m h) (h r - (m:ℝ)/r*flux m h r) r := by
  have hJ := cumulative_hasDerivAt m h hh r
  have hp := (hasDerivAt_id r).fun_pow m
  have hd := hJ.div hp (pow_ne_zero _ hr.ne')
  convert hd using 1
  · funext t; rfl
  · cases m with
    | zero => simp [flux]
    | succ m =>
      simp only [flux, Nat.cast_succ, Nat.add_sub_cancel, pow_succ, id_eq, mul_one]
      field_simp [hr.ne', pow_ne_zero m hr.ne'] <;> ring

/-- The literal flux equation in the form needed by the radial Laplacian. -/
theorem flux_equation (m : ℕ) (h : ℝ → ℝ) (hh : Continuous h) (r : ℝ) (hr : 0 < r) :
    deriv (flux m h) r + (m:ℝ)/r*flux m h r = h r := by
  rw [(flux_hasDerivAt m h hh r hr).deriv]
  ring

/-- With a constant profile, the apparent radial divergence at zero is removable. -/
theorem cumulative_constant (m : ℕ) (c r : ℝ) :
    cumulative m (fun _ => c) r = c*r^(m+1)/(m+1:ℝ) := by
  unfold cumulative
  rw [intervalIntegral.integral_mul_const, integral_pow]
  simp <;> ring

/-- On an actual interval where the profile is constant, the flux is exactly linear,
    not merely asymptotically regular near the center. -/
theorem flux_constant_near_center (m : ℕ) (h : ℝ → ℝ) (c r : ℝ)
    (hr : 0 < r) (hc : ∀ t ∈ Icc (0:ℝ) r, h t = c) :
    flux m h r = c*r/(m+1:ℝ) := by
  have hJ : cumulative m h r = cumulative m (fun _ => c) r := by
    unfold cumulative
    apply integral_congr
    intro t ht
    rw [uIcc_of_le hr.le] at ht
    change t^m*h t = t^m*c
    rw [hc t ht]
  rw [flux, hJ, cumulative_constant, pow_succ]
  have hm : (m:ℝ)+1 ≠ 0 := by positivity
  field_simp [hr.ne', pow_ne_zero _ hr.ne', hm]

/-- Exact pointwise cumulative-mass control in polar integration.
    Applying it to two normalized bump profiles yields the uniform L¹
    bound on the spatial gradient of the smooth repair kernel. -/
theorem flux_weighted_abs (m : ℕ) (h : ℝ → ℝ) (r M : ℝ) (hr : 0 < r)
    (hM : |cumulative m h r| ≤ M) : |flux m h r| * r^m ≤ M := by
  unfold flux
  rw [abs_div, abs_of_nonneg (pow_nonneg hr.le _), div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
  exact hM

/-- The actual smooth radial profile defined by integrating its flux from
    the radius where it is set equal to zero. -/
noncomputable def profile (m : ℕ) (h : ℝ → ℝ) (R s : ℝ) : ℝ :=
  -(∫ t in s..R, flux m h t)

theorem profile_hasDerivAt (m : ℕ) (h : ℝ → ℝ) (hh : Continuous h) (R s : ℝ)
    (hR : 0 < R) (hs : 0 < s) : HasDerivAt (profile m h R) (flux m h s) s := by
  have hsub : uIcc s R ⊆ Ioi (0:ℝ) := by
    intro t ht
    rcases le_total s R with hle | hge
    · rw [uIcc_of_le hle] at ht
      exact hs.trans_le ht.1
    · rw [uIcc_comm, uIcc_of_le hge] at ht
      exact hR.trans_le ht.1
  have hcon : ContinuousOn (flux m h) (uIcc s R) := by
    intro t ht
    exact (flux_hasDerivAt m h hh t (hsub ht)).continuousAt.continuousWithinAt
  have hcum : Continuous (cumulative m h) := continuous_iff_continuousAt.mpr
    (fun t => (cumulative_hasDerivAt m h hh t).continuousAt)
  have hmeas : Measurable (flux m h) := hcum.measurable.div (measurable_id.pow_const _)
  have hd := integral_hasDerivAt_left hcon.intervalIntegrable
    hmeas.aestronglyMeasurable.stronglyMeasurableAtFilter (flux_hasDerivAt m h hh s hs).continuousAt
  convert hd.neg using 1
  · funext t; rfl
  · ring

/-- The exact scalar radial Laplace equation for the constructed compact-kernel
    profile, at each strictly positive radius. -/
theorem profile_radial_equation (m : ℕ) (h : ℝ → ℝ) (hh : Continuous h) (R s : ℝ)
    (hR : 0 < R) (hs : 0 < s) :
    deriv (deriv (profile m h R)) s + (m:ℝ)/s*deriv (profile m h R) s = h s := by
  have heq : deriv (profile m h R) =ᶠ[𝓝 s] flux m h := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact (profile_hasDerivAt m h hh R t hR ht).deriv
  rw [heq.deriv_eq, (profile_hasDerivAt m h hh R s hR hs).deriv]
  exact flux_equation m h hh s hs

end Brezis.RadialKernel
