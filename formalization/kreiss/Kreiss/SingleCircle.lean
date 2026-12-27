import Kreiss.Resolvent
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Complex.CauchyIntegral

noncomputable section
namespace Kreiss
open scoped NNReal ENNReal
open Metric
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

def circleMax (A : B) (R : ℝ) : ℝ :=
  sSup ((fun z : ℂ => ‖resolvent A z‖) '' sphere 0 R)

def outerRadius (k : ℕ) : ℝ := ((k:ℝ)+1)/k

def kappa (A : B) (k : ℕ) : ℝ := (1 / (k:ℝ)) * circleMax A (outerRadius k)

theorem outerRadius_gt {k : ℕ} (hk : 0 < k) : 1 < outerRadius k := by
  rw [outerRadius, one_lt_div (by positivity : 0 < (k:ℝ))]
  linarith

omit [CompleteSpace B] in
theorem FiniteK.radius_le {A : B} (h : FiniteK A) : spectralRadius ℂ A ≤ 1 := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun z hz => ?_
  have hle : ‖z‖ ≤ 1 := le_of_not_gt fun hgt => spectrum.notMem_iff.mpr (h.regular ⟨z,hgt⟩) hz
  simpa using ENNReal.ofReal_le_ofReal hle

omit [CompleteSpace B] in
theorem FiniteK.kappa_le {A : B} (h : FiniteK A) {k : ℕ} (hk : 0 < k) :
    kappa A k ≤ K A := by
  have hr := outerRadius_gt hk
  have hp : (0:ℝ) < k := by positivity
  rw [kappa, ← le_div_iff₀' (by positivity : 0 < 1 / (k:ℝ))]
  apply csSup_le ((NormedSpace.sphere_nonempty.mpr (by linarith : 0 ≤ outerRadius k)).image _)
  rintro _ ⟨z, hz, rfl⟩
  have he : ‖z‖ = outerRadius k := mem_sphere_zero_iff_norm.mp hz
  rw [le_div_iff₀' (by positivity : 0 < 1 / (k:ℝ))]
  have hh := h.le ⟨z, he.symm ▸ hr⟩
  change (‖z‖ - 1) * ‖resolvent A z‖ ≤ _ at hh
  rwa [show ‖z‖ - 1 = 1/(k:ℝ) by rw [he, outerRadius]; field_simp; ring] at hh

theorem circleMax_bound {A : B} {R : ℝ} (hs : spectralRadius ℂ A < ENNReal.ofReal R)
    {z : ℂ} (hz : ‖z‖ = R) : ‖resolvent A z‖ ≤ circleMax A R := by
  have hc : ContinuousOn (fun z : ℂ => ‖resolvent A z‖) (sphere 0 R) := by
    intro w hw
    have hh : spectralRadius ℂ A < ‖w‖ₑ := by
      rwa [← ofReal_norm, mem_sphere_zero_iff_norm.mp hw]
    exact (hasDerivAt_resolvent_const_left
      (spectrum.mem_resolventSet_of_spectralRadius_lt hh)).continuousAt.norm.continuousWithinAt
  exact le_csSup ((isCompact_sphere _ _).bddAbove_image hc) ⟨z, mem_sphere_zero_iff_norm.mpr hz, rfl⟩

omit [CompleteSpace B] in
theorem inverse_eq (A : B) {w : ℂ} (hw : w ≠ 0) :
    Ring.inverse (1 - w • A) = w⁻¹ • resolvent A w⁻¹ := by
  simpa [Units.smul_def, resolvent] using
    (spectrum.units_smul_resolvent_self (a := A) (r := Units.mk0 w⁻¹ (inv_ne_zero hw))).symm

theorem power_circle (A : B) (k : ℕ) {R : ℝ} (hr : 0 < R)
    (hs : spectralRadius ℂ A < ENNReal.ofReal R) :
    ‖A^k‖ ≤ R^(k+1) * circleMax A R := by
  let r : ℝ≥0 := ⟨R⁻¹, by positivity⟩
  have hr' : 0 < r := show (0:ℝ) < R⁻¹ by positivity
  have hl : (r:ℝ≥0∞) < (spectralRadius ℂ A)⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal R⁻¹ < _
    rwa [ENNReal.ofReal_inv_of_pos hr, ENNReal.inv_lt_inv]
  have he := (hasFPowerSeriesOnBall_inverse_one_sub_smul ℂ A).hasFPowerSeriesAt.eq_formalMultilinearSeries
    ((differentiableOn_inverse_one_sub_smul hl).hasFPowerSeriesOnBall hr').hasFPowerSeriesAt
  rw [← ContinuousMultilinearMap.norm_mkPiRing (𝕜 := ℂ) (ι := Fin k), congrFun he k]
  unfold cauchyPowerSeries
  rw [ContinuousMultilinearMap.norm_mkPiRing]
  apply le_trans (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (C := R^k * (R * (R * circleMax A R))) r.coe_nonneg ?_)
  · change R⁻¹ * _ ≤ _
    rw [pow_succ]
    field_simp
    exact le_rfl
  · intro w hw
    have h : ‖w‖ = R⁻¹ := mem_sphere_zero_iff_norm.mp hw
    have hn : w ≠ 0 := norm_pos_iff.mp (by rw [h]; positivity)
    have hi : ‖w⁻¹‖ = R := by rw [norm_inv, h, inv_inv]
    simp only [sub_zero, inverse_eq A hn, norm_smul, norm_pow, hi]
    gcongr
    exact circleMax_bound hs hi

/-- The first estimate of Theorem 2 holds for every power in a complex Banach algebra. -/
theorem theorem_2_short (A : B) {k : ℕ} (hk : 0 < k)
    (hs : spectralRadius ℂ A < ENNReal.ofReal (outerRadius k)) :
    ‖A^k‖ ≤ Cstar (k+1) * kappa A k := by
  have hp : (0:ℝ) < k := by positivity
  refine (power_circle A k (lt_trans zero_lt_one (outerRadius_gt hk)) hs).trans_eq ?_
  rw [kappa, ← mul_assoc, Cstar_succ, outerRadius, div_pow, pow_succ (k:ℝ)]
  field_simp

theorem FiniteK.power_le {A : B} (h : FiniteK A) {k : ℕ} (hk : 0 < k) :
    ‖A^k‖ ≤ Cstar (k+1) * K A := by
  have hR : 1 < ENNReal.ofReal (outerRadius k) := by
    simpa using ENNReal.ofReal_lt_ofReal_iff (by linarith [outerRadius_gt hk] : 0 < outerRadius k)
      |>.mpr (outerRadius_gt hk)
  exact (theorem_2_short A hk (h.radius_le.trans_lt hR)).trans
    (mul_le_mul_of_nonneg_left (h.kappa_le hk) (Cstar_pos _).le)
end Kreiss
