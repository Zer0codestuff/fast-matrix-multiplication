import Sp07.KernelDef
import Sp07.NormalSpectral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

open MeasureTheory Set Filter Topology Real Matrix
open scoped BigOperators ComplexOrder

namespace Sp07

/-- Nonnegativity of W(z) for all z : ℂ. -/
lemma W_nonneg (z : ℂ) : 0 ≤ W z := by
  unfold W
  split_ifs with h
  · have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    unfold aConst
    positivity
  · exact le_rfl

/-- Upper bound W(z) ≤ 1 for all z : ℂ. -/
lemma W_le_one (z : ℂ) : W z ≤ 1 := by
  unfold W
  split_ifs with h
  · have h0 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have h1 : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
    have hp1 : (1 - ‖z‖ ^ 2) ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one h0 h1 (by norm_num)
    have hp2 : (1 - ‖z‖ ^ 2) ^ ((5 : ℝ) / 2) ≤ 1 := Real.rpow_le_one h0 h1 (by norm_num)
    unfold aConst
    nlinarith
  · norm_num

/-- Continuity of W on ℂ. -/
@[fun_prop]
theorem continuous_W : Continuous W := by
  have hrew : W = fun z : ℂ =>
      (1 - aConst) * (max 0 (1 - ‖z‖ ^ 2)) ^ ((3 : ℝ) / 2) +
      aConst * (max 0 (1 - ‖z‖ ^ 2)) ^ ((5 : ℝ) / 2) := by
    ext z
    unfold W
    split_ifs with h
    · have h0 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      rw [max_eq_right h0]
    · push Not at h
      have h0 : 1 - ‖z‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg z]
      rw [max_eq_left h0]
      simp
  rw [hrew]
  have hc : Continuous (fun z : ℂ => max 0 (1 - ‖z‖ ^ 2)) :=
    continuous_const.max (continuous_const.sub (continuous_norm.pow 2))
  exact (continuous_const.mul (hc.rpow_const fun _ => Or.inr (by norm_num))).add
    (continuous_const.mul (hc.rpow_const fun _ => Or.inr (by norm_num)))

@[fun_prop]
private lemma continuous_mk_complex : Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous

/-- Cosine fourth-power integral ∫_{-π/2}^{π/2} cos⁴ θ dθ = 3π/8. -/
private lemma integral_cos_pow_four :
    ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ 4 = 3 * Real.pi / 8 := by
  let F : ℝ → ℝ := fun θ =>
    3 / 8 * θ + 3 / 8 * (Real.sin θ * Real.cos θ) + 1 / 4 * (Real.sin θ * Real.cos θ ^ 3)
  have hd : ∀ θ ∈ uIcc (-Real.pi / 2) (Real.pi / 2), HasDerivAt F (Real.cos θ ^ 4) θ := by
    intro θ _
    have h1 := (hasDerivAt_id θ).const_mul (3 / 8 : ℝ)
    have h2 := ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).const_mul (3 / 8 : ℝ)
    have h3 := ((Real.hasDerivAt_sin θ).mul ((Real.hasDerivAt_cos θ).pow 3)).const_mul (1 / 4 : ℝ)
    have htot := (h1.add h2).add h3
    rw [show Real.cos θ ^ 4 =
        3 / 8 * 1 + 3 / 8 * (Real.cos θ * Real.cos θ + Real.sin θ * -Real.sin θ) +
        1 / 4 * (Real.cos θ * Real.cos θ ^ 3 + Real.sin θ * ((3 : ℕ) * Real.cos θ ^ 2 * -Real.sin θ)) by
      have hsc := Real.sin_sq_add_cos_sq θ
      push_cast
      nlinarith [sq_nonneg (Real.cos θ)]]
    exact htot.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [F])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.pow 4).intervalIntegrable _ _)]
  simp only [F, neg_div, Real.cos_neg, Real.cos_pi_div_two, mul_zero, zero_pow (by omega : 3 ≠ 0),
    add_zero]
  ring

/-- Cosine sixth-power integral ∫_{-π/2}^{π/2} cos⁶ θ dθ = 5π/16. -/
private lemma integral_cos_pow_six :
    ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ 6 = 5 * Real.pi / 16 := by
  let F : ℝ → ℝ := fun θ =>
    5 / 16 * θ + 5 / 16 * (Real.sin θ * Real.cos θ) +
    5 / 24 * (Real.sin θ * Real.cos θ ^ 3) + 1 / 6 * (Real.sin θ * Real.cos θ ^ 5)
  have hd : ∀ θ ∈ uIcc (-Real.pi / 2) (Real.pi / 2), HasDerivAt F (Real.cos θ ^ 6) θ := by
    intro θ _
    have h1 := (hasDerivAt_id θ).const_mul (5 / 16 : ℝ)
    have h2 := ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).const_mul (5 / 16 : ℝ)
    have h3 := ((Real.hasDerivAt_sin θ).mul ((Real.hasDerivAt_cos θ).pow 3)).const_mul (5 / 24 : ℝ)
    have h4 := ((Real.hasDerivAt_sin θ).mul ((Real.hasDerivAt_cos θ).pow 5)).const_mul (1 / 6 : ℝ)
    have htot := ((h1.add h2).add h3).add h4
    rw [show Real.cos θ ^ 6 =
        5 / 16 * 1 + 5 / 16 * (Real.cos θ * Real.cos θ + Real.sin θ * -Real.sin θ) +
        5 / 24 * (Real.cos θ * Real.cos θ ^ 3 + Real.sin θ * ((3 : ℕ) * Real.cos θ ^ 2 * -Real.sin θ)) +
        1 / 6 * (Real.cos θ * Real.cos θ ^ 5 + Real.sin θ * ((5 : ℕ) * Real.cos θ ^ 4 * -Real.sin θ)) by
      have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      push_cast
      rw [show Real.sin θ * -Real.sin θ = -Real.sin θ ^ 2 by ring,
          show Real.sin θ * ((3 : ℝ) * Real.cos θ ^ 2 * -Real.sin θ) = -3 * Real.cos θ ^ 2 * Real.sin θ ^ 2 by ring,
          show Real.sin θ * ((5 : ℝ) * Real.cos θ ^ 4 * -Real.sin θ) = -5 * Real.cos θ ^ 4 * Real.sin θ ^ 2 by ring,
          hsc]
      ring]
    exact htot.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [F])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.pow 6).intervalIntegrable _ _)]
  simp only [F, neg_div, Real.cos_neg, Real.cos_pi_div_two, mul_zero,
    zero_pow (by omega : 3 ≠ 0), zero_pow (by omega : 5 ≠ 0), add_zero]
  ring

/-- Marginal of W along the second coordinate: ∫_ℝ W(x + i y) dy = 2π P(x) for |x| ≤ 1, else 0. -/
theorem marginal_W (x : ℝ) :
    ∫ y : ℝ, W ⟨x, y⟩ = if |x| ≤ 1 then 2 * Real.pi * P x else 0 := by
  have hnorm_sq : ∀ y : ℝ, ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := fun y => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  by_cases hx : |x| < 1
  · have hxle : |x| ≤ 1 := hx.le
    simp only [hxle, ↓reduceIte]
    have hx2 : 0 < 1 - x ^ 2 := by
      have : x ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
      linarith
    set s : ℝ := Real.sqrt (1 - x ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hx2
    have hs_sq : s ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hx2.le
    have hsupp : Function.support (fun y : ℝ => W ⟨x, y⟩) ⊆ Icc (-s) s := by
      intro y hy
      by_contra hnot
      apply hy
      simp only [mem_Icc, not_and_or, not_le] at hnot
      have hy2 : s ^ 2 < y ^ 2 := by rcases hnot with h1 | h2 <;> nlinarith
      have hge : 1 ≤ ‖(⟨x, y⟩ : ℂ)‖ := by
        have : 1 < ‖(⟨x, y⟩ : ℂ)‖ ^ 2 := by rw [hnorm_sq]; linarith
        nlinarith [norm_nonneg (⟨x, y⟩ : ℂ)]
      exact W_eq_zero_of_one_le hge
    have heq_Icc : ∫ y : ℝ, W ⟨x, y⟩ = ∫ y in (-s)..s, W ⟨x, y⟩ := by
      rw [intervalIntegral.integral_of_le (by linarith),
          ← setIntegral_eq_integral_of_forall_compl_eq_zero
            (s := Ioc (-s) s) (fun y hy => by
              by_cases hneg : y = -s
              · subst hneg
                have hge : 1 ≤ ‖(⟨x, -s⟩ : ℂ)‖ := by
                  have : ‖(⟨x, -s⟩ : ℂ)‖ ^ 2 = 1 := by rw [hnorm_sq]; linarith
                  nlinarith [norm_nonneg (⟨x, -s⟩ : ℂ)]
                exact W_eq_zero_of_one_le hge
              · by_contra hne
                have hm := hsupp hne
                exact hy ⟨lt_of_le_of_ne hm.1 (Ne.symm hneg), hm.2⟩)]
    rw [heq_Icc]
    have hc : Continuous (fun y : ℝ => W ⟨x, y⟩) :=
      continuous_W.comp (continuous_mk_complex.comp (continuous_const.prodMk continuous_id))
    have hsubst := intervalIntegral.integral_comp_mul_deriv
      (a := -Real.pi / 2) (b := Real.pi / 2)
      (f := fun θ => s * Real.sin θ) (f' := fun θ => s * Real.cos θ)
      (g := fun y => W ⟨x, y⟩)
      (fun θ _ => (Real.hasDerivAt_sin θ).const_mul s)
      ((continuous_const.mul Real.continuous_cos).continuousOn)
      hc
    have hbounds : s * Real.sin (-Real.pi / 2) = -s ∧ s * Real.sin (Real.pi / 2) = s := by
      rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]; constructor <;> ring
    rw [hbounds.1, hbounds.2] at hsubst
    rw [← hsubst]
    have hcongr : EqOn (fun θ => ((fun y => W ⟨x, y⟩) ∘ fun θ => s * Real.sin θ) θ * (s * Real.cos θ))
        (fun θ => (1 - aConst) * s ^ 4 * Real.cos θ ^ 4 + aConst * s ^ 6 * Real.cos θ ^ 6)
        (uIcc (-Real.pi / 2) (Real.pi / 2)) := by
      intro θ hθ
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hcos_nn : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
      have hsub : 1 - ‖(⟨x, s * Real.sin θ⟩ : ℂ)‖ ^ 2 = (s * Real.cos θ) ^ 2 := by
        rw [hnorm_sq]; have hsc := Real.sin_sq_add_cos_sq θ; nlinarith
      have hle1 : ‖(⟨x, s * Real.sin θ⟩ : ℂ)‖ ≤ 1 := by
        have : ‖(⟨x, s * Real.sin θ⟩ : ℂ)‖ ^ 2 ≤ 1 := by linarith [sq_nonneg (s * Real.cos θ)]
        nlinarith [norm_nonneg (⟨x, s * Real.sin θ⟩ : ℂ)]
      have hsc_nn : 0 ≤ s * Real.cos θ := mul_nonneg hs_pos.le hcos_nn
      have hp3 : ((s * Real.cos θ) ^ 2) ^ ((3 : ℝ) / 2) = (s * Real.cos θ) ^ 3 := by
        rw [← Real.rpow_natCast (s * Real.cos θ) 2, ← Real.rpow_mul hsc_nn]; norm_num
      have hp5 : ((s * Real.cos θ) ^ 2) ^ ((5 : ℝ) / 2) = (s * Real.cos θ) ^ 5 := by
        rw [← Real.rpow_natCast (s * Real.cos θ) 2, ← Real.rpow_mul hsc_nn]; norm_num
      simp only [Function.comp_apply, W, hle1, ↓reduceIte, hsub, hp3, hp5]
      ring
    rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_pow_four, integral_cos_pow_six]
    have hs4 : s ^ 4 = (1 - x ^ 2) ^ 2 := by nlinarith
    have hs6 : s ^ 6 = (1 - x ^ 2) ^ 3 := by nlinarith
    rw [hs4, hs6]
    unfold P
    ring
  · push Not at hx
    have hzero : ∀ y : ℝ, W ⟨x, y⟩ = 0 := fun y => by
      apply W_eq_zero_of_one_le
      have hx2 : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
      have : 1 ≤ ‖(⟨x, y⟩ : ℂ)‖ ^ 2 := by rw [hnorm_sq]; linarith [sq_nonneg y]
      nlinarith [norm_nonneg (⟨x, y⟩ : ℂ)]
    simp_rw [hzero, integral_zero]
    split_ifs with hle
    · have habs1 : |x| = 1 := le_antisymm hle hx
      have hx2 : x ^ 2 = 1 := by rw [← sq_abs, habs1]; norm_num
      unfold P; rw [hx2]; ring
    · rfl

/-- Integrability of W on ℂ (continuous and compactly supported on closedBall 0 1). -/
lemma integrable_W : Integrable W := by
  refine continuous_W.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 1) ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  push Not at h
  exact hz (W_eq_zero_of_one_le h.le)

/-- Integrability of W on ℝ × ℝ. -/
lemma integrable_W_prod : Integrable (fun p : ℝ × ℝ => W ⟨p.1, p.2⟩) := by
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  exact (hmp.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr integrable_W

/-- Unitary rotation on ℂ preserves Lebesgue integral. -/
private lemma integral_comp_mul_unit_complex {ζ : ℂ} (hζ : ‖ζ‖ = 1) (g : ℂ → ℂ) :
    ∫ z : ℂ, g (ζ * z) = ∫ z : ℂ, g z := by
  have hζ_ne : ζ ≠ 0 := by intro h; rw [h, norm_zero] at hζ; norm_num at hζ
  let R : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun z => ζ * z
      invFun := fun z => ζ⁻¹ * z
      left_inv := fun z => by simp [← mul_assoc, inv_mul_cancel₀ hζ_ne]
      right_inv := fun z => by simp [← mul_assoc, mul_inv_cancel₀ hζ_ne]
      map_add' := fun x y => mul_add ζ x y
      map_smul' := fun r x => by simp [Complex.real_smul]; ring
      norm_map' := fun z => by change ‖ζ * z‖ = ‖z‖; rw [norm_mul, hζ, one_mul] }
  let Re : ℂ ≃ᵐ ℂ := R.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving Re volume volume := R.measurePreserving
  exact hmp.integral_comp' g

/-- 2D Fourier transform of W evaluated at (u₁, u₂) equals 2π ∫_{-1}^1 P(z) cos(|u| z) dz. -/
theorem fourier_W (u₁ u₂ : ℝ) :
    ∫ p : ℝ × ℝ, (W ⟨p.1, p.2⟩ : ℂ) * Complex.exp (-Complex.I * (u₁ * p.1 + u₂ * p.2)) =
      (2 * Real.pi * ∫ z in (-1 : ℝ)..1, P z * Real.cos (Real.sqrt (u₁ ^ 2 + u₂ ^ 2) * z) : ℂ) := by
  set t : ℝ := Real.sqrt (u₁ ^ 2 + u₂ ^ 2)
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have hrot : ∫ p : ℝ × ℝ, (W ⟨p.1, p.2⟩ : ℂ) * Complex.exp (-Complex.I * (u₁ * p.1 + u₂ * p.2)) =
      ∫ p : ℝ × ℝ, (W ⟨p.1, p.2⟩ : ℂ) * Complex.exp (-Complex.I * (t * p.1)) := by
    by_cases ht0 : t = 0
    · have hu : u₁ = 0 ∧ u₂ = 0 := by
        have hsq : u₁ ^ 2 + u₂ ^ 2 = 0 := by
          have h1 := Real.sq_sqrt (by positivity : 0 ≤ u₁ ^ 2 + u₂ ^ 2)
          dsimp only [t] at ht0
          rw [ht0] at h1; linarith
        exact ⟨by nlinarith, by nlinarith⟩
      simp [ht0, hu.1, hu.2]
    · have htpos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
      let ζ : ℂ := ⟨u₁ / t, u₂ / t⟩
      have hζ_norm : ‖ζ‖ = 1 := by
        have hsq : ‖ζ‖ ^ 2 = 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          have ht2 : t ^ 2 = u₁ ^ 2 + u₂ ^ 2 := Real.sq_sqrt (by positivity)
          dsimp only [ζ]; field_simp [htpos.ne']; linarith
        nlinarith [norm_nonneg ζ]
      have hL : ∫ p : ℝ × ℝ, (W ⟨p.1, p.2⟩ : ℂ) * Complex.exp (-Complex.I * (u₁ * p.1 + u₂ * p.2)) =
          ∫ z : ℂ, (W z : ℂ) * Complex.exp (-Complex.I * (u₁ * z.re + u₂ * z.im)) :=
        (Complex.volume_preserving_equiv_real_prod.integral_comp'
          (fun p : ℝ × ℝ => (W ⟨p.1, p.2⟩ : ℂ) * Complex.exp (-Complex.I * (u₁ * p.1 + u₂ * p.2)))).symm
      have hR : ∫ p : ℝ × ℝ, (W ⟨p.1, p.2⟩ : ℂ) * Complex.exp (-Complex.I * (t * p.1)) =
          ∫ z : ℂ, (W z : ℂ) * Complex.exp (-Complex.I * (t * z.re)) :=
        (Complex.volume_preserving_equiv_real_prod.integral_comp'
          (fun p : ℝ × ℝ => (W ⟨p.1, p.2⟩ : ℂ) * Complex.exp (-Complex.I * (t * p.1)))).symm
      rw [hL, hR, ← integral_comp_mul_unit_complex hζ_norm]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun z => ?_)
      have hW_eq : W (ζ * z) = W z := by
        unfold W; rw [norm_mul, hζ_norm, one_mul]
      have hreal : u₁ * (ζ * z).re + u₂ * (ζ * z).im = t * z.re := by
        have hre : (ζ * z).re = (u₁ / t) * z.re - (u₂ / t) * z.im := by simp [ζ]
        have him : (ζ * z).im = (u₁ / t) * z.im + (u₂ / t) * z.re := by simp [ζ]
        rw [hre, him]
        have ht2 : t ^ 2 = u₁ ^ 2 + u₂ ^ 2 := by dsimp only [t]; exact Real.sq_sqrt (by positivity)
        have hcalc : u₁ * (u₁ / t * z.re - u₂ / t * z.im) + u₂ * (u₁ / t * z.im + u₂ / t * z.re) =
            ((u₁ ^ 2 + u₂ ^ 2) / t) * z.re := by ring
        rw [hcalc, ← ht2]; field_simp [htpos.ne']
      dsimp only
      rw [hW_eq]
      congr 1; congr 1; congr 1
      exact_mod_cast hreal
  rw [hrot]
  have hint_prod : Integrable (fun p : ℝ × ℝ => (W ⟨p.1, p.2⟩ : ℂ) * Complex.exp (-Complex.I * (t * p.1))) := by
    have hc : Continuous (fun p : ℝ × ℝ => (W ⟨p.1, p.2⟩ : ℂ) * Complex.exp (-Complex.I * (t * p.1))) :=
      (Complex.continuous_ofReal.comp (continuous_W.comp continuous_mk_complex)).mul (by fun_prop)
    refine integrable_W_prod.mono' hc.aestronglyMeasurable ?_
    filter_upwards with p
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (W_nonneg _),
        show -Complex.I * ((t : ℂ) * (p.1 : ℂ)) = ((-(t * p.1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  change ∫ p : ℝ × ℝ, (W ⟨p.1, p.2⟩ : ℂ) * Complex.exp (-Complex.I * (t * p.1)) ∂(volume.prod volume) = _
  rw [MeasureTheory.integral_prod _ hint_prod]
  have hinner : ∀ x : ℝ, ∫ y : ℝ, (W ⟨x, y⟩ : ℂ) * Complex.exp (-Complex.I * (t * x)) =
      ((if |x| ≤ 1 then 2 * Real.pi * P x else 0 : ℝ) : ℂ) * Complex.exp (-Complex.I * (t * x)) := by
    intro x
    rw [MeasureTheory.integral_mul_const]
    have hof : ∫ y : ℝ, (W ⟨x, y⟩ : ℂ) = ((∫ y : ℝ, W ⟨x, y⟩ : ℝ) : ℂ) := integral_ofReal
    rw [hof, marginal_W]
  simp_rw [hinner]
  have hsupp : ∫ x : ℝ, ((if |x| ≤ 1 then 2 * Real.pi * P x else 0 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (t * x)) =
      ∫ x in (-1 : ℝ)..1, (2 * Real.pi * P x : ℂ) * Complex.exp (-Complex.I * (t * x)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-1 : ℝ) 1) (fun x hx => by
      by_cases hle : |x| ≤ 1
      · have hxneg : x = -1 := by
          have := abs_le.mp hle
          by_contra hne
          exact hx ⟨lt_of_le_of_ne this.1 (Ne.symm hne), this.2⟩
        subst hxneg; simp [P]
      · simp [hle])]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have hle : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2⟩
    simp [hle]
  rw [hsupp]
  have hexp : ∀ x : ℝ, (2 * Real.pi * P x : ℂ) * Complex.exp (-Complex.I * (t * x)) =
      ((2 * Real.pi * (P x * Real.cos (t * x)) : ℝ) : ℂ) -
      Complex.I * ((2 * Real.pi * (P x * Real.sin (t * x)) : ℝ) : ℂ) := by
    intro x
    rw [show -Complex.I * ((t : ℂ) * (x : ℂ)) = ((-(t * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
        (Continuous.intervalIntegrable (by fun_prop) (-1) 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hodd : ∫ x in (-1 : ℝ)..1, P x * Real.sin (t * x) = 0 := by
    have hneg := intervalIntegral.integral_comp_neg (f := fun x => P x * Real.sin (t * x)) (a := -1) (b := 1)
    have heq : ∫ x in (-1 : ℝ)..1, P (-x) * Real.sin (t * (-x)) =
        -(∫ x in (-1 : ℝ)..1, P x * Real.sin (t * x)) := by
      have hpt : ∀ x, P (-x) * Real.sin (t * (-x)) = -(P x * Real.sin (t * x)) := fun x => by
        unfold P; rw [neg_sq, mul_neg, Real.sin_neg]; ring
      simp_rw [hpt, intervalIntegral.integral_neg]
    simp only [neg_neg] at hneg
    linarith
  rw [hodd]; push_cast; ring

/-- Helper: 1D affine shift-scale change of variables for ℂ-valued Lebesgue integrals. -/
private lemma integral_affine_scale_complex (a : ℝ) {s : ℝ} (hs : 0 < s) (g : ℝ → ℂ) :
    ∫ x : ℝ, g x = (s : ℂ) * ∫ z : ℝ, g (a + s * z) := by
  rw [← integral_add_left_eq_self g a]
  have hm := Measure.integral_comp_mul_left (fun t : ℝ => g (a + t)) s
  rw [abs_inv, abs_of_pos hs, Complex.real_smul] at hm
  rw [hm]
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  push_cast; field_simp [hs0]

/-- Helper: Gaussian-regularized 2D Fourier identity for ε > 0. -/
private lemma gaussian_reg_identity (ω : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∫ z : ℝ × ℝ, (W ⟨ω.re + 2 * Real.sqrt ε * z.1, ω.im + 2 * Real.sqrt ε * z.2⟩ : ℂ) *
      ((Real.pi⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) : ℝ) : ℂ) =
    ∫ t in Ioi (0 : ℝ), (k t : ℂ) * ((Real.exp (-(ε * t ^ 2)) : ℝ) : ℂ) *
      ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (ω.re * (t * Real.cos θ) + ω.im * (t * Real.sin θ)))) := by
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun ⟨p, u⟩ =>
    ((2 * Real.pi) ^ 2 : ℂ)⁻¹ * (W ⟨p.1, p.2⟩ : ℂ) *
    Complex.exp (-(ε : ℂ) * ((u.1 : ℂ) ^ 2 + (u.2 : ℂ) ^ 2)) *
    Complex.exp (Complex.I * ((u.1 : ℂ) * (ω.re - p.1) + (u.2 : ℂ) * (ω.im - p.2)))
  have hF_int : Integrable F := by
    have hg1 : Integrable (fun x : ℝ => Real.exp (-ε * x ^ 2)) := integrable_exp_neg_mul_sq hε
    have hgu : Integrable (fun u : ℝ × ℝ => Real.exp (-ε * u.1 ^ 2) * Real.exp (-ε * u.2 ^ 2)) :=
      hg1.mul_prod hg1
    have hdom : Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        ((2 * Real.pi) ^ 2)⁻¹ * W ⟨q.1.1, q.1.2⟩ *
          (Real.exp (-ε * q.2.1 ^ 2) * Real.exp (-ε * q.2.2 ^ 2))) :=
      (integrable_W_prod.const_mul ((2 * Real.pi) ^ 2)⁻¹).mul_prod hgu
    have hFc : Continuous F := by
      unfold F
      have hW : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => (W ⟨q.1.1, q.1.2⟩ : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_W.comp (continuous_mk_complex.comp continuous_fst))
      exact ((continuous_const.mul hW).mul (by fun_prop)).mul (by fun_prop)
    refine hdom.mono' hFc.aestronglyMeasurable ?_
    filter_upwards with ⟨p, u⟩
    dsimp only [F]
    have hnorm_e1 : ‖Complex.exp (-(ε : ℂ) * ((u.1 : ℂ) ^ 2 + (u.2 : ℂ) ^ 2))‖ =
        Real.exp (-ε * u.1 ^ 2) * Real.exp (-ε * u.2 ^ 2) := by
      rw [show -(ε : ℂ) * ((u.1 : ℂ) ^ 2 + (u.2 : ℂ) ^ 2) =
          (((-ε * u.1 ^ 2 + (-ε * u.2 ^ 2) : ℝ) : ℂ)) by push_cast; ring,
          Complex.norm_exp_ofReal, Real.exp_add]
    have hnorm_e2 : ‖Complex.exp (Complex.I * ((u.1 : ℂ) * (ω.re - p.1) + (u.2 : ℂ) * (ω.im - p.2)))‖ = 1 := by
      rw [show Complex.I * ((u.1 : ℂ) * (ω.re - p.1) + (u.2 : ℂ) * (ω.im - p.2)) =
          (((u.1 * (ω.re - p.1) + u.2 * (ω.im - p.2) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
    have hnorm_c : ‖(((2 * Real.pi) ^ 2 : ℂ)⁻¹)‖ = ((2 * Real.pi) ^ 2)⁻¹ := by
      rw [norm_inv, show ((2 * Real.pi) ^ 2 : ℂ) = (((2 * Real.pi) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, norm_mul, norm_mul, hnorm_c, Complex.norm_real, Real.norm_of_nonneg (W_nonneg _),
        hnorm_e1, hnorm_e2, mul_one]
  -- Order 1: integrate u first
  have hOrder1 : ∫ p : ℝ × ℝ, ∫ u : ℝ × ℝ, F (p, u) =
      ∫ z : ℝ × ℝ, (W ⟨ω.re + 2 * Real.sqrt ε * z.1, ω.im + 2 * Real.sqrt ε * z.2⟩ : ℂ) *
        ((Real.pi⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) : ℝ) : ℂ) := by
    have hinner_u : ∀ p : ℝ × ℝ, ∫ u : ℝ × ℝ, F (p, u) =
        (W ⟨p.1, p.2⟩ : ℂ) *
          (((4 * Real.pi * ε)⁻¹ * Real.exp (-((ω.re - p.1) ^ 2 + (ω.im - p.2) ^ 2) / (4 * ε)) : ℝ) : ℂ) := by
      intro p
      have hfac : ∀ u : ℝ × ℝ, F (p, u) =
          (((2 * Real.pi) ^ 2 : ℂ)⁻¹ * (W ⟨p.1, p.2⟩ : ℂ)) *
          ((Complex.exp (Complex.I * ((ω.re - p.1 : ℝ) : ℂ) * (u.1 : ℂ)) *
            Complex.exp (-(ε : ℂ) * (u.1 : ℂ) ^ 2)) *
           (Complex.exp (Complex.I * ((ω.im - p.2 : ℝ) : ℂ) * (u.2 : ℂ)) *
            Complex.exp (-(ε : ℂ) * (u.2 : ℂ) ^ 2))) := by
        intro u; dsimp only [F]
        simp only [← Complex.exp_add]
        rw [mul_assoc]; congr 1; rw [mul_assoc, ← Complex.exp_add]; congr 1; push_cast; ring
      simp_rw [hfac, MeasureTheory.integral_const_mul]
      have hprod : ∫ u : ℝ × ℝ,
          (Complex.exp (Complex.I * ((ω.re - p.1 : ℝ) : ℂ) * (u.1 : ℂ)) *
            Complex.exp (-(ε : ℂ) * (u.1 : ℂ) ^ 2)) *
          (Complex.exp (Complex.I * ((ω.im - p.2 : ℝ) : ℂ) * (u.2 : ℂ)) *
            Complex.exp (-(ε : ℂ) * (u.2 : ℂ) ^ 2)) =
          (∫ u₁ : ℝ, Complex.exp (Complex.I * ((ω.re - p.1 : ℝ) : ℂ) * (u₁ : ℂ)) *
            Complex.exp (-(ε : ℂ) * (u₁ : ℂ) ^ 2)) *
          (∫ u₂ : ℝ, Complex.exp (Complex.I * ((ω.im - p.2 : ℝ) : ℂ) * (u₂ : ℂ)) *
            Complex.exp (-(ε : ℂ) * (u₂ : ℂ) ^ 2)) := by
        change ∫ u : ℝ × ℝ, _ ∂(volume.prod volume) = _
        exact MeasureTheory.integral_prod_mul
          (fun u₁ : ℝ => Complex.exp (Complex.I * ((ω.re - p.1 : ℝ) : ℂ) * (u₁ : ℂ)) *
            Complex.exp (-(ε : ℂ) * (u₁ : ℂ) ^ 2))
          (fun u₂ : ℝ => Complex.exp (Complex.I * ((ω.im - p.2 : ℝ) : ℂ) * (u₂ : ℂ)) *
            Complex.exp (-(ε : ℂ) * (u₂ : ℂ) ^ 2))
      rw [hprod]
      have hε_re : 0 < (ε : ℂ).re := by simpa using hε
      rw [fourierIntegral_gaussian hε_re ((ω.re - p.1 : ℝ) : ℂ),
          fourierIntegral_gaussian hε_re ((ω.im - p.2 : ℝ) : ℂ)]
      have hsqrt : ((Real.pi : ℂ) / (ε : ℂ)) ^ (1 / 2 : ℂ) * ((Real.pi : ℂ) / (ε : ℂ)) ^ (1 / 2 : ℂ) =
          (Real.pi : ℂ) / (ε : ℂ) := by
        rw [← Complex.cpow_add _ _ (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
          (Complex.ofReal_ne_zero.mpr hε.ne'))]
        norm_num
      have hexp_mul :
          Complex.exp (-((ω.re - p.1 : ℝ) : ℂ) ^ 2 / (4 * (ε : ℂ))) *
          Complex.exp (-((ω.im - p.2 : ℝ) : ℂ) ^ 2 / (4 * (ε : ℂ))) =
          ((Real.exp (-((ω.re - p.1) ^ 2 + (ω.im - p.2) ^ 2) / (4 * ε)) : ℝ) : ℂ) := by
        rw [← Complex.exp_add, Complex.ofReal_exp]; congr 1; push_cast; ring
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have he0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
      calc (((2 * Real.pi) ^ 2 : ℂ)⁻¹ * (W ⟨p.1, p.2⟩ : ℂ)) *
            (((Real.pi : ℂ) / (ε : ℂ)) ^ (1 / 2 : ℂ) *
              Complex.exp (-((ω.re - p.1 : ℝ) : ℂ) ^ 2 / (4 * (ε : ℂ))) *
             (((Real.pi : ℂ) / (ε : ℂ)) ^ (1 / 2 : ℂ) *
              Complex.exp (-((ω.im - p.2 : ℝ) : ℂ) ^ 2 / (4 * (ε : ℂ)))))
          = (W ⟨p.1, p.2⟩ : ℂ) *
            (((2 * Real.pi) ^ 2 : ℂ)⁻¹ *
              (((Real.pi : ℂ) / (ε : ℂ)) ^ (1 / 2 : ℂ) * ((Real.pi : ℂ) / (ε : ℂ)) ^ (1 / 2 : ℂ)) *
              (Complex.exp (-((ω.re - p.1 : ℝ) : ℂ) ^ 2 / (4 * (ε : ℂ))) *
               Complex.exp (-((ω.im - p.2 : ℝ) : ℂ) ^ 2 / (4 * (ε : ℂ))))) := by ring
        _ = (W ⟨p.1, p.2⟩ : ℂ) *
            (((4 * Real.pi * ε)⁻¹ * Real.exp (-((ω.re - p.1) ^ 2 + (ω.im - p.2) ^ 2) / (4 * ε)) : ℝ) : ℂ) := by
            rw [hsqrt, hexp_mul]; push_cast; field_simp [hpi, he0]; ring
    simp_rw [hinner_u]
    have hint_p : Integrable (fun p : ℝ × ℝ => (W ⟨p.1, p.2⟩ : ℂ) *
        (((4 * Real.pi * ε)⁻¹ * Real.exp (-((ω.re - p.1) ^ 2 + (ω.im - p.2) ^ 2) / (4 * ε)) : ℝ) : ℂ)) := by
      have h := hF_int.integral_prod_left; simpa only [hinner_u] using h
    have hint_L : Integrable (fun z : ℝ × ℝ =>
        (W ⟨ω.re + 2 * Real.sqrt ε * z.1, ω.im + 2 * Real.sqrt ε * z.2⟩ : ℂ) *
          ((Real.pi⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) : ℝ) : ℂ)) := by
      have hg1 : Integrable (fun x : ℝ => Real.exp (-1 * x ^ 2)) := integrable_exp_neg_mul_sq zero_lt_one
      have hdom : Integrable (fun z : ℝ × ℝ =>
          Real.pi⁻¹ * (Real.exp (-1 * z.1 ^ 2) * Real.exp (-1 * z.2 ^ 2))) :=
        (hg1.mul_prod hg1).const_mul Real.pi⁻¹
      have hLc : Continuous (fun z : ℝ × ℝ =>
          (W ⟨ω.re + 2 * Real.sqrt ε * z.1, ω.im + 2 * Real.sqrt ε * z.2⟩ : ℂ) *
            ((Real.pi⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.comp (continuous_W.comp
          (continuous_mk_complex.comp
            ((continuous_const.add (continuous_const.mul continuous_fst)).prodMk
             (continuous_const.add (continuous_const.mul continuous_snd)))))).mul (by fun_prop)
      refine hdom.mono' hLc.aestronglyMeasurable ?_
      filter_upwards with z
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (W_nonneg _),
          Real.norm_of_nonneg (by positivity)]
      have hex : Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) = Real.exp (-1 * z.1 ^ 2) * Real.exp (-1 * z.2 ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hex]
      have hW1 := W_le_one ⟨ω.re + 2 * Real.sqrt ε * z.1, ω.im + 2 * Real.sqrt ε * z.2⟩
      calc W _ * (Real.pi⁻¹ * (Real.exp (-1 * z.1 ^ 2) * Real.exp (-1 * z.2 ^ 2)))
          ≤ 1 * (Real.pi⁻¹ * (Real.exp (-1 * z.1 ^ 2) * Real.exp (-1 * z.2 ^ 2))) :=
            mul_le_mul_of_nonneg_right hW1 (by positivity)
        _ = Real.pi⁻¹ * (Real.exp (-1 * z.1 ^ 2) * Real.exp (-1 * z.2 ^ 2)) := one_mul _
    change ∫ p : ℝ × ℝ, _ ∂(volume.prod volume) = ∫ z : ℝ × ℝ, _ ∂(volume.prod volume)
    rw [MeasureTheory.integral_prod _ hint_p, MeasureTheory.integral_prod _ hint_L]
    set s : ℝ := 2 * Real.sqrt ε
    have hs_pos : 0 < s := by positivity
    have hs_sq : s ^ 2 = 4 * ε := by dsimp only [s]; nlinarith [Real.sq_sqrt hε.le]
    rw [integral_affine_scale_complex ω.re hs_pos]
    have hinner_s : ∀ z₁ : ℝ,
        ∫ y : ℝ, (W ⟨ω.re + s * z₁, y⟩ : ℂ) *
          (((4 * Real.pi * ε)⁻¹ * Real.exp (-((ω.re - (ω.re + s * z₁)) ^ 2 + (ω.im - y) ^ 2) / (4 * ε)) : ℝ) : ℂ) =
        (s : ℂ) * ∫ z₂ : ℝ, (W ⟨ω.re + s * z₁, ω.im + s * z₂⟩ : ℂ) *
          (((4 * Real.pi * ε)⁻¹ * Real.exp (-((ω.re - (ω.re + s * z₁)) ^ 2 + (ω.im - (ω.im + s * z₂)) ^ 2) / (4 * ε)) : ℝ) : ℂ) :=
      fun z₁ => integral_affine_scale_complex ω.im hs_pos _
    simp_rw [hinner_s, MeasureTheory.integral_const_mul, ← mul_assoc]
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun z₁ => ?_)
    dsimp only
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun z₂ => ?_)
    dsimp only
    have harg : -((ω.re - (ω.re + s * z₁)) ^ 2 + (ω.im - (ω.im + s * z₂)) ^ 2) / (4 * ε) =
        -(z₁ ^ 2 + z₂ ^ 2) := by rw [← hs_sq]; field_simp [hs_pos.ne']; ring
    rw [harg]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have he0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    have hs2c : (s : ℂ) * (s : ℂ) = 4 * (ε : ℂ) := by
      have : s * s = 4 * ε := by linarith [sq s]
      exact_mod_cast this
    calc (s : ℂ) * (s : ℂ) * ((W ⟨ω.re + s * z₁, ω.im + s * z₂⟩ : ℂ) *
          ((4 * (Real.pi : ℂ) * (ε : ℂ))⁻¹ * Complex.exp (-(z₁ ^ 2 + z₂ ^ 2))))
        = (W ⟨ω.re + s * z₁, ω.im + s * z₂⟩ : ℂ) *
          (((s : ℂ) * (s : ℂ)) * (4 * (Real.pi : ℂ) * (ε : ℂ))⁻¹ *
            Complex.exp (-(z₁ ^ 2 + z₂ ^ 2))) := by ring
      _ = (W ⟨ω.re + s * z₁, ω.im + s * z₂⟩ : ℂ) *
          ((Real.pi : ℂ)⁻¹ * Complex.exp (-(z₁ ^ 2 + z₂ ^ 2))) := by
          rw [hs2c]; field_simp [hpi, he0]
  -- Order 2: integrate p first -> fourier_W -> polarCoord
  have hOrder2 : ∫ u : ℝ × ℝ, ∫ p : ℝ × ℝ, F (p, u) =
      ∫ t in Ioi (0 : ℝ), (k t : ℂ) * ((Real.exp (-(ε * t ^ 2)) : ℝ) : ℂ) *
        ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * (ω.re * (t * Real.cos θ) + ω.im * (t * Real.sin θ)))) := by
    have hinner_p : ∀ u : ℝ × ℝ, ∫ p : ℝ × ℝ, F (p, u) =
        (((2 * Real.pi) ^ 2 : ℂ)⁻¹ *
          Complex.exp (-(ε : ℂ) * ((u.1 : ℂ) ^ 2 + (u.2 : ℂ) ^ 2)) *
          Complex.exp (Complex.I * ((u.1 : ℂ) * ω.re + (u.2 : ℂ) * ω.im))) *
        (2 * Real.pi * ∫ z in (-1 : ℝ)..1, P z * Real.cos (Real.sqrt (u.1 ^ 2 + u.2 ^ 2) * z) : ℂ) := by
      intro u
      have hfac : ∀ p : ℝ × ℝ, F (p, u) =
          (((2 * Real.pi) ^ 2 : ℂ)⁻¹ *
            Complex.exp (-(ε : ℂ) * ((u.1 : ℂ) ^ 2 + (u.2 : ℂ) ^ 2)) *
            Complex.exp (Complex.I * ((u.1 : ℂ) * ω.re + (u.2 : ℂ) * ω.im))) *
          ((W ⟨p.1, p.2⟩ : ℂ) * Complex.exp (-Complex.I * (u.1 * p.1 + u.2 * p.2))) := by
        intro p; dsimp only [F]
        have hex : Complex.exp (Complex.I * ((u.1 : ℂ) * (ω.re - p.1) + (u.2 : ℂ) * (ω.im - p.2))) =
            Complex.exp (Complex.I * ((u.1 : ℂ) * ω.re + (u.2 : ℂ) * ω.im)) *
            Complex.exp (-Complex.I * ((u.1 : ℂ) * p.1 + (u.2 : ℂ) * p.2)) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [hex]; ring
      simp_rw [hfac, MeasureTheory.integral_const_mul, fourier_W]
    simp_rw [hinner_p]
    rw [← integral_comp_polarCoord_symm, polarCoord_target]
    let gpol : ℝ × ℝ → ℂ := fun p => p.1 •
      ((((2 * Real.pi) ^ 2 : ℂ)⁻¹ *
        Complex.exp (-(ε : ℂ) * (((polarCoord.symm p).1 : ℂ) ^ 2 + ((polarCoord.symm p).2 : ℂ) ^ 2)) *
        Complex.exp (Complex.I * (((polarCoord.symm p).1 : ℂ) * ω.re + ((polarCoord.symm p).2 : ℂ) * ω.im))) *
      (2 * Real.pi * ∫ z in (-1 : ℝ)..1, P z * Real.cos (Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) * z) : ℂ))
    have hpol_int : IntegrableOn gpol (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
      have hdom_pol : IntegrableOn (fun q : ℝ × ℝ => |k q.1|)
          (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
        unfold IntegrableOn
        rw [← Measure.prod_restrict]
        have h1 : Integrable (fun t : ℝ => |k t|) (volume.restrict (Ioi (0 : ℝ))) := integrableOn_k.norm
        have h2 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioo (-Real.pi) Real.pi)) :=
          integrableOn_const (hs := measure_Ioo_lt_top.ne)
        exact (h1.mul_prod h2).congr (Eventually.of_forall fun q => by simp)
      have h1 : Continuous (fun q : ℝ × ℝ =>
          ∫ z in (-1 : ℝ)..1, P z * Real.cos (Real.sqrt ((q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2) * z)) := by
        have hc : Continuous (fun p : (ℝ × ℝ) × ℝ =>
            P p.2 * Real.cos (Real.sqrt ((p.1.1 * Real.cos p.1.2) ^ 2 + (p.1.1 * Real.sin p.1.2) ^ 2) * p.2)) := by
          fun_prop
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc (-1) 1
      have hcont : Continuous gpol := by
        unfold gpol
        simp only [polarCoord_symm_apply]
        refine continuous_fst.smul ?_
        refine (((continuous_const.mul (by fun_prop)).mul (by fun_prop)).mul ?_)
        exact continuous_const.mul (Complex.continuous_ofReal.comp h1)
      refine hdom_pol.mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with q hq
      have hq1 : 0 < q.1 := hq.1
      have hsq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
        have := Real.sin_sq_add_cos_sq q.2; nlinarith
      have hrt : Real.sqrt ((q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2) = q.1 := by
        rw [hsq, Real.sqrt_sq hq1.le]
      dsimp only [gpol]
      rw [polarCoord_symm_apply]
      dsimp only
      rw [hrt, Complex.real_smul, norm_mul, norm_mul, norm_mul, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hq1.le]
      have hne1 : ‖Complex.exp (-(ε : ℂ) * (((q.1 * Real.cos q.2 : ℝ) : ℂ) ^ 2 + ((q.1 * Real.sin q.2 : ℝ) : ℂ) ^ 2))‖ ≤ 1 := by
        have hsqc : ((q.1 * Real.cos q.2 : ℝ) : ℂ) ^ 2 + ((q.1 * Real.sin q.2 : ℝ) : ℂ) ^ 2 = ((q.1 ^ 2 : ℝ) : ℂ) := by
          exact_mod_cast hsq
        rw [hsqc, show -(ε : ℂ) * ((q.1 ^ 2 : ℝ) : ℂ) = ((-(ε * q.1 ^ 2) : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_exp_ofReal]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg q.1])
      have hne2 : ‖Complex.exp (Complex.I * (((q.1 * Real.cos q.2 : ℝ) : ℂ) * ω.re + ((q.1 * Real.sin q.2 : ℝ) : ℂ) * ω.im))‖ = 1 := by
        rw [show Complex.I * (((q.1 * Real.cos q.2 : ℝ) : ℂ) * ω.re + ((q.1 * Real.sin q.2 : ℝ) : ℂ) * ω.im) =
            (((q.1 * Real.cos q.2 * ω.re + q.1 * Real.sin q.2 * ω.im : ℝ) : ℂ)) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
      have hnc : ‖(((2 * Real.pi) ^ 2 : ℂ)⁻¹)‖ = ((2 * Real.pi) ^ 2)⁻¹ := by
        rw [norm_inv, show ((2 * Real.pi) ^ 2 : ℂ) = (((2 * Real.pi) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h2pi_ge1 : (2 * Real.pi)⁻¹ ≤ 1 := by
        have := Real.pi_gt_three; rw [inv_le_one_iff₀]; right; linarith
      have hn_int : ‖(2 * (Real.pi : ℂ) * ((∫ z in (-1 : ℝ)..1, P z * Real.cos (q.1 * z) : ℝ) : ℂ))‖ =
          2 * Real.pi * |∫ z in (-1 : ℝ)..1, P z * Real.cos (q.1 * z)| := by
        rw [show (2 * (Real.pi : ℂ) * ((∫ z in (-1 : ℝ)..1, P z * Real.cos (q.1 * z) : ℝ) : ℂ)) =
            (((2 * Real.pi * ∫ z in (-1 : ℝ)..1, P z * Real.cos (q.1 * z) : ℝ) : ℂ)) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      rw [hnc, hne2, mul_one, hn_int]
      have hk_eq : |k q.1| = q.1 * |∫ z in (-1 : ℝ)..1, P z * Real.cos (q.1 * z)| := by
        unfold k; rw [abs_mul, abs_of_pos hq1]
      rw [hk_eq]
      have hstep : q.1 * (((2 * Real.pi) ^ 2)⁻¹ *
          ‖Complex.exp (-(ε : ℂ) * (((q.1 * Real.cos q.2 : ℝ) : ℂ) ^ 2 + ((q.1 * Real.sin q.2 : ℝ) : ℂ) ^ 2))‖ *
          (2 * Real.pi * |∫ z in (-1 : ℝ)..1, P z * Real.cos (q.1 * z)|))
          ≤ q.1 * (((2 * Real.pi) ^ 2)⁻¹ * 1 *
          (2 * Real.pi * |∫ z in (-1 : ℝ)..1, P z * Real.cos (q.1 * z)|)) := by gcongr
      have hsimp : q.1 * (((2 * Real.pi) ^ 2)⁻¹ * 1 *
          (2 * Real.pi * |∫ z in (-1 : ℝ)..1, P z * Real.cos (q.1 * z)|)) =
          (2 * Real.pi)⁻¹ * (q.1 * |∫ z in (-1 : ℝ)..1, P z * Real.cos (q.1 * z)|) := by
        field_simp [Real.pi_pos.ne']
      have hstep2 : (2 * Real.pi)⁻¹ * (q.1 * |∫ z in (-1 : ℝ)..1, P z * Real.cos (q.1 * z)|) ≤
          1 * (q.1 * |∫ z in (-1 : ℝ)..1, P z * Real.cos (q.1 * z)|) :=
        mul_le_mul_of_nonneg_right h2pi_ge1 (by positivity)
      linarith
    change ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, gpol p ∂(volume.prod volume) = _
    rw [setIntegral_prod gpol hpol_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have htpos : 0 < t := ht
    have hpt : ∀ θ : ℝ, gpol (t, θ) =
        ((k t : ℂ) * ((Real.exp (-(ε * t ^ 2)) : ℝ) : ℂ) * (2 * Real.pi : ℂ)⁻¹) *
          Complex.exp (Complex.I * (ω.re * (t * Real.cos θ) + ω.im * (t * Real.sin θ))) := by
      intro θ
      dsimp only [gpol]
      rw [polarCoord_symm_apply]
      dsimp only
      have hsq : (t * Real.cos θ) ^ 2 + (t * Real.sin θ) ^ 2 = t ^ 2 := by
        have := Real.sin_sq_add_cos_sq θ; nlinarith
      have hrt : Real.sqrt ((t * Real.cos θ) ^ 2 + (t * Real.sin θ) ^ 2) = t := by
        rw [hsq, Real.sqrt_sq htpos.le]
      rw [hrt, Complex.real_smul]
      have hex1 : Complex.exp (-(ε : ℂ) * (((t * Real.cos θ : ℝ) : ℂ) ^ 2 + ((t * Real.sin θ : ℝ) : ℂ) ^ 2)) =
          ((Real.exp (-(ε * t ^ 2)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1
        have : ((t * Real.cos θ : ℝ) : ℂ) ^ 2 + ((t * Real.sin θ : ℝ) : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) := by
          exact_mod_cast hsq
        rw [this]; push_cast; ring
      have hex2 : Complex.exp (Complex.I * (((t * Real.cos θ : ℝ) : ℂ) * ω.re + ((t * Real.sin θ : ℝ) : ℂ) * ω.im)) =
          Complex.exp (Complex.I * (ω.re * (t * Real.cos θ) + ω.im * (t * Real.sin θ))) := by
        congr 1; push_cast; ring
      rw [hex1, hex2]; unfold k; push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      field_simp [hpi]
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul,
        ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    ring
  have hFub : ∫ p : ℝ × ℝ, ∫ u : ℝ × ℝ, F (p, u) = ∫ u : ℝ × ℝ, ∫ p : ℝ × ℝ, F (p, u) :=
    MeasureTheory.integral_integral_swap (f := fun p u => F (p, u)) hF_int
  rw [← hOrder1, ← hOrder2, hFub]

/-- Core 2D Fourier inversion identity for W:
    ∫_0^∞ k(t) * ((2π)⁻¹ ∫_0^{2π} e^{i (ω.re t cos θ + ω.im t sin θ)} dθ) dt = W(ω). -/
theorem fourier_inversion_W (ω : ℂ) :
    ∫ t in Ioi (0 : ℝ), (k t : ℂ) *
      ((2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (ω.re * (t * Real.cos θ) + ω.im * (t * Real.sin θ)))) =
      (W ω : ℂ) := by
  let mean (t : ℝ) : ℂ :=
    (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (ω.re * (t * Real.cos θ) + ω.im * (t * Real.sin θ)))
  have hmean_cont : Continuous mean := by
    unfold mean
    refine continuous_const.mul ?_
    have h2 : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (Complex.I * (ω.re * (p.1 * Real.cos p.2) + ω.im * (p.1 * Real.sin p.2)))) := by
      fun_prop
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 0 (2 * Real.pi)
  have hmean_norm : ∀ t : ℝ, ‖mean t‖ ≤ 1 := by
    intro t
    unfold mean
    rw [norm_mul, norm_inv, show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
    have h1 : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (ω.re * (t * Real.cos θ) + ω.im * (t * Real.sin θ)))‖ ≤
        ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) := by
      calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * (ω.re * (t * Real.cos θ) + ω.im * (t * Real.sin θ)))‖
          ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖Complex.exp (Complex.I * (ω.re * (t * Real.cos θ) + ω.im * (t * Real.sin θ)))‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by positivity)
        _ = ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) := by
            congr 1; ext θ
            rw [show Complex.I * ((ω.re : ℂ) * ((t : ℂ) * Real.cos θ) + (ω.im : ℂ) * ((t : ℂ) * Real.sin θ)) =
                (((ω.re * (t * Real.cos θ) + ω.im * (t * Real.sin θ) : ℝ) : ℂ)) * Complex.I by
                  push_cast; ring,
                Complex.norm_exp_ofReal_mul_I]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h1
    calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (ω.re * (t * Real.cos θ) + ω.im * (t * Real.sin θ)))‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hmean_sym : ∀ t : ℝ,
      mean t = (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * (ω.re * (t * Real.cos θ) + ω.im * (t * Real.sin θ))) := by
    intro t
    unfold mean; congr 1
    have hper : Function.Periodic (fun θ : ℝ =>
        Complex.exp (Complex.I * (ω.re * (t * Real.cos θ) + ω.im * (t * Real.sin θ)))) (2 * Real.pi) := fun θ => by
      simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
    have h := hper.intervalIntegral_add_eq 0 (-Real.pi)
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
    exact h
  let LHS (ε : ℝ) : ℂ :=
    ∫ z : ℝ × ℝ, (W ⟨ω.re + 2 * Real.sqrt ε * z.1, ω.im + 2 * Real.sqrt ε * z.2⟩ : ℂ) *
      ((Real.pi⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) : ℝ) : ℂ)
  let RHS (ε : ℝ) : ℂ :=
    ∫ t in Ioi (0 : ℝ), (k t : ℂ) * ((Real.exp (-(ε * t ^ 2)) : ℝ) : ℂ) * mean t
  have hLHS_eq_RHS : LHS =ᶠ[𝓝[>] (0 : ℝ)] RHS := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    dsimp only [LHS, RHS]
    simp_rw [hmean_sym]
    exact gaussian_reg_identity ω hε
  have hLim_LHS : Tendsto LHS (𝓝[>] (0 : ℝ)) (𝓝 (W ω : ℂ)) := by
    have hdom : Integrable (fun z : ℝ × ℝ => Real.pi⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2))) := by
      have hg1 : Integrable (fun x : ℝ => Real.exp (-1 * x ^ 2)) := integrable_exp_neg_mul_sq zero_lt_one
      refine ((hg1.mul_prod hg1).const_mul Real.pi⁻¹).congr (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [← Real.exp_add]; congr 2; ring
    have hlim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun z : ℝ × ℝ => Real.pi⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2)))
      (F := fun ε (z : ℝ × ℝ) =>
        (W ⟨ω.re + 2 * Real.sqrt ε * z.1, ω.im + 2 * Real.sqrt ε * z.2⟩ : ℂ) *
          ((Real.pi⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) : ℝ) : ℂ))
      (f := fun z : ℝ × ℝ => (W ω : ℂ) * ((Real.pi⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) : ℝ) : ℂ))
      (l := 𝓝[>] (0 : ℝ))
      (Eventually.of_forall fun ε =>
        ((Complex.continuous_ofReal.comp (continuous_W.comp
          (continuous_mk_complex.comp
            ((continuous_const.add (continuous_const.mul continuous_fst)).prodMk
             (continuous_const.add (continuous_const.mul continuous_snd)))))).mul (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun ε => Eventually.of_forall fun z => by
        rw [norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (W_nonneg _), Real.norm_of_nonneg (by positivity)]
        have hW1 := W_le_one ⟨ω.re + 2 * Real.sqrt ε * z.1, ω.im + 2 * Real.sqrt ε * z.2⟩
        calc W _ * (Real.pi⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2)))
            ≤ 1 * (Real.pi⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2))) :=
              mul_le_mul_of_nonneg_right hW1 (by positivity)
          _ = Real.pi⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) := one_mul _)
      hdom
      (Eventually.of_forall fun z => by
        have hc : Continuous (fun ε : ℝ =>
            (W ⟨ω.re + 2 * Real.sqrt ε * z.1, ω.im + 2 * Real.sqrt ε * z.2⟩ : ℂ) *
              ((Real.pi⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.comp (continuous_W.comp
            (continuous_mk_complex.comp
              ((continuous_const.add ((continuous_const.mul Real.continuous_sqrt).mul continuous_const)).prodMk
               (continuous_const.add ((continuous_const.mul Real.continuous_sqrt).mul continuous_const)))))).mul continuous_const
        have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa [Real.sqrt_zero, Complex.eta] using h0)
    have hmass : ∫ z : ℝ × ℝ, (W ω : ℂ) * ((Real.pi⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) : ℝ) : ℂ) =
        (W ω : ℂ) := by
      rw [MeasureTheory.integral_const_mul]
      have hof : ∫ z : ℝ × ℝ, ((Real.pi⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) : ℝ) : ℂ) =
          ((∫ z : ℝ × ℝ, Real.pi⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) : ℝ) : ℂ) :=
        integral_ofReal
      rw [hof]
      have h1 : ∫ z : ℝ × ℝ, Real.pi⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) = 1 := by
        have hfac : ∀ z : ℝ × ℝ, Real.pi⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) =
            Real.pi⁻¹ * (Real.exp (-1 * z.1 ^ 2) * Real.exp (-1 * z.2 ^ 2)) := fun z => by
          rw [← Real.exp_add]; congr 2; ring
        simp_rw [hfac, MeasureTheory.integral_const_mul]
        have hp : ∫ z : ℝ × ℝ, Real.exp (-1 * z.1 ^ 2) * Real.exp (-1 * z.2 ^ 2) =
            (∫ z₁ : ℝ, Real.exp (-1 * z₁ ^ 2)) * (∫ z₂ : ℝ, Real.exp (-1 * z₂ ^ 2)) := by
          change ∫ z : ℝ × ℝ, _ ∂(volume.prod volume) = _
          exact MeasureTheory.integral_prod_mul (fun z₁ : ℝ => Real.exp (-1 * z₁ ^ 2))
            (fun z₂ : ℝ => Real.exp (-1 * z₂ ^ 2))
        rw [hp, integral_gaussian (1 : ℝ), div_one, Real.mul_self_sqrt Real.pi_pos.le,
            inv_mul_cancel₀ Real.pi_pos.ne']
      rw [h1, Complex.ofReal_one, mul_one]
    rwa [hmass] at hlim
  have hLim_RHS : Tendsto RHS (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in Ioi (0 : ℝ), (k t : ℂ) * mean t)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ => |k t|)
      (F := fun ε t => (k t : ℂ) * ((Real.exp (-(ε * t ^ 2)) : ℝ) : ℂ) * mean t)
      (f := fun t => (k t : ℂ) * mean t)
      (l := 𝓝[>] (0 : ℝ))
      (Eventually.of_forall fun ε =>
        (((Complex.continuous_ofReal.comp continuous_k).mul
          (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            ((continuous_const.mul (continuous_pow 2)).neg)))).mul hmean_cont).aestronglyMeasurable)
      (by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_of_nonneg (Real.exp_pos _).le]
        have hex : Real.exp (-(ε * t ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
        calc |k t| * Real.exp (-(ε * t ^ 2)) * ‖mean t‖
            ≤ |k t| * 1 * 1 := by
              have h1 := mul_le_mul_of_nonneg_left hex (abs_nonneg (k t))
              have h2 := mul_le_mul_of_nonneg_left (hmean_norm t) (by positivity : 0 ≤ |k t| * Real.exp (-(ε * t ^ 2)))
              linarith
          _ = |k t| := by ring)
      integrableOn_k.norm
      (Eventually.of_forall fun t => by
        have hc : Continuous (fun ε : ℝ => (k t : ℂ) * ((Real.exp (-(ε * t ^ 2)) : ℝ) : ℂ) * mean t) :=
          (continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            ((continuous_id.mul continuous_const).neg)))).mul continuous_const
        have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using h0)
  exact tendsto_nhds_unique hLim_RHS (hLim_LHS.congr' hLHS_eq_RHS)

/-! ### Unitary Flow for Normal Matrices (Section 1) -/

/-- Unitary flow y(u₁, u₂) = e^{i H_B(u)} e^{-i H_A(u)} x defined directly in eigenbases F, G. -/
noncomputable def unitaryFlow {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (u₁ u₂ : ℝ) : EuclideanSpace ℂ (Fin n) :=
  let Dβ : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun j => Complex.exp (Complex.I * ((u₁ * (β j).re + u₂ * (β j).im : ℝ) : ℂ)))
  let Dα : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i => Complex.exp (-Complex.I * ((u₁ * (α i).re + u₂ * (α i).im : ℝ) : ℂ)))
  Matrix.toEuclideanLin (G.1 * Dβ * G.1ᴴ * (F.1 * Dα * F.1ᴴ)) x

/-- Any unitary matrix preserves the Euclidean norm on EuclideanSpace ℂ (Fin n). -/
lemma norm_toEuclideanLin_of_conjTranspose_mul_self {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1) (v : EuclideanSpace ℂ (Fin n)) :
    ‖toEuclideanLin U v‖ = ‖v‖ := by
  have hinner : @inner ℂ _ _ (toEuclideanLin U v) (toEuclideanLin U v) = @inner ℂ _ _ v v := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, star_mulVec]
    rw [dotProduct_comm (U *ᵥ v.ofLp), dotProduct_mulVec, vecMul_vecMul, hU,
        Matrix.vecMul_one, dotProduct_comm]
  have hsq : ‖toEuclideanLin U v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h1 := congrArg Complex.re hinner
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have h2 : (↑‖toEuclideanLin U v‖ ^ 2 : ℂ).re = ‖toEuclideanLin U v‖ ^ 2 := by norm_cast
    have h3 : (↑‖v‖ ^ 2 : ℂ).re = ‖v‖ ^ 2 := by norm_cast
    rw [← h2, ← h3]; exact h1
  nlinarith [norm_nonneg (toEuclideanLin U v), norm_nonneg v]

/-- Diagonal phase matrix with real phases is unitary. -/
private lemma diag_exp_conjTranspose_mul_self {n : ℕ} (φ : Fin n → ℝ) :
    (Matrix.diagonal (fun i => Complex.exp (Complex.I * (φ i : ℂ))))ᴴ *
      Matrix.diagonal (fun i => Complex.exp (Complex.I * (φ i : ℂ))) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, ← Complex.exp_add]
      have : -Complex.I * (φ i : ℂ) + Complex.I * (φ i : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    · simp [hij]
  · intro k _ hki; simp [hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- U * D * Uᴴ is unitary whenever U is unitary and D is unitary. -/
private lemma conj_unitary_conjTranspose_mul_self {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) {D : Matrix (Fin n) (Fin n) ℂ} (hD : Dᴴ * D = 1) :
    (U.1 * D * U.1ᴴ)ᴴ * (U.1 * D * U.1ᴴ) = 1 := by
  have hUU : U.1ᴴ * U.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have hUU' : U.1 * U.1ᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc U.1 * (Dᴴ * U.1ᴴ) * (U.1 * D * U.1ᴴ)
      = U.1 * Dᴴ * (U.1ᴴ * U.1) * D * U.1ᴴ := by simp only [Matrix.mul_assoc]
    _ = U.1 * (Dᴴ * D) * U.1ᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U.1 * U.1ᴴ := by rw [hD, Matrix.mul_one]
    _ = 1 := hUU'

/-- The unitary flow preserves norms identically: ‖y(u₁, u₂)‖ = ‖x‖. -/
theorem norm_unitaryFlow {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (u₁ u₂ : ℝ) :
    ‖unitaryFlow F G α β x u₁ u₂‖ = ‖x‖ := by
  unfold unitaryFlow
  set Dβ : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun j => Complex.exp (Complex.I * ((u₁ * (β j).re + u₂ * (β j).im : ℝ) : ℂ)))
  set Dα : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i => Complex.exp (Complex.I * ((-(u₁ * (α i).re + u₂ * (α i).im) : ℝ) : ℂ)))
  have hDα_eq : Matrix.diagonal (fun i => Complex.exp (-Complex.I * ((u₁ * (α i).re + u₂ * (α i).im : ℝ) : ℂ))) = Dα := by
    ext i j; simp only [Dα, Matrix.diagonal_apply]; split_ifs <;> [congr 1; rfl]; push_cast; ring
  rw [hDα_eq]
  have hU1 := conj_unitary_conjTranspose_mul_self G (diag_exp_conjTranspose_mul_self (fun j => u₁ * (β j).re + u₂ * (β j).im))
  have hU2 := conj_unitary_conjTranspose_mul_self F (diag_exp_conjTranspose_mul_self (fun i => -(u₁ * (α i).re + u₂ * (α i).im)))
  have hmul : (G.1 * Dβ * G.1ᴴ * (F.1 * Dα * F.1ᴴ))ᴴ * (G.1 * Dβ * G.1ᴴ * (F.1 * Dα * F.1ᴴ)) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (G.1 * Dβ * G.1ᴴ)ᴴ, hU1,
        Matrix.one_mul, hU2]
  exact norm_toEuclideanLin_of_conjTranspose_mul_self hmul x

/-- Explicit partial derivative ∂₁ of unitaryFlow. -/
noncomputable def unitaryFlowDeriv1 {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (u₁ u₂ : ℝ) : EuclideanSpace ℂ (Fin n) :=
  let Dβ := Matrix.diagonal (fun j => Complex.exp (Complex.I * ((u₁ * (β j).re + u₂ * (β j).im : ℝ) : ℂ)))
  let Dα := Matrix.diagonal (fun i => Complex.exp (-Complex.I * ((u₁ * (α i).re + u₂ * (α i).im : ℝ) : ℂ)))
  let ReB := G.1 * Matrix.diagonal (fun j => ((β j).re : ℂ)) * G.1ᴴ
  let ReA := F.1 * Matrix.diagonal (fun i => ((α i).re : ℂ)) * F.1ᴴ
  Complex.I • Matrix.toEuclideanLin (G.1 * Dβ * G.1ᴴ * (ReB - ReA) * (F.1 * Dα * F.1ᴴ)) x

/-- Explicit partial derivative ∂₂ of unitaryFlow. -/
noncomputable def unitaryFlowDeriv2 {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (u₁ u₂ : ℝ) : EuclideanSpace ℂ (Fin n) :=
  let Dβ := Matrix.diagonal (fun j => Complex.exp (Complex.I * ((u₁ * (β j).re + u₂ * (β j).im : ℝ) : ℂ)))
  let Dα := Matrix.diagonal (fun i => Complex.exp (-Complex.I * ((u₁ * (α i).re + u₂ * (α i).im : ℝ) : ℂ)))
  let ImB := G.1 * Matrix.diagonal (fun j => ((β j).im : ℂ)) * G.1ᴴ
  let ImA := F.1 * Matrix.diagonal (fun i => ((α i).im : ℂ)) * F.1ᴴ
  Complex.I • Matrix.toEuclideanLin (G.1 * Dβ * G.1ᴴ * (ImB - ImA) * (F.1 * Dα * F.1ᴴ)) x

/-- Fast 3-line expansion of (G * diag c1 * (Gᴴ * F) * diag c2 * Fᴴ) *ᵥ x using mulVec_mulVec! -/
private lemma five_mat_mulVec {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (c1 c2 : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (r : Fin n) :
    ((G.1 * Matrix.diagonal c1 * (G.1ᴴ * F.1) * Matrix.diagonal c2 * F.1ᴴ) *ᵥ x.ofLp) r =
      ∑ j : Fin n, ∑ i : Fin n,
        G.1 r j * (G.1ᴴ * F.1) j i * (toEuclideanLin F.1ᴴ x i) * (c1 j * c2 i) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change ∑ j : Fin n, G.1 r j *
    (Matrix.diagonal c1 *ᵥ ((G.1ᴴ * F.1) *ᵥ (Matrix.diagonal c2 *ᵥ (F.1ᴴ *ᵥ x.ofLp)))) j = _
  simp_rw [Matrix.mulVec_diagonal]
  change ∑ j : Fin n, G.1 r j *
    (c1 j * ∑ i : Fin n, (G.1ᴴ * F.1) j i * (Matrix.diagonal c2 *ᵥ (F.1ᴴ *ᵥ x.ofLp)) i) = _
  simp_rw [Matrix.mulVec_diagonal]
  congr 1; ext j
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1; ext i
  simp only [toLpLin_apply, PiLp.toLp_apply]
  ring

/-- Abstract algebraic identity for unitary-conjugated diagonal difference products. -/
private lemma mat_conj_sub_mul_ring {R : Type*} [Ring R]
    {F F' G G' Dβ Dα dB dA : R}
    (hGG : G' * G = 1) (hFF : F' * F = 1) :
    G * Dβ * G' * (G * dB * G' - F * dA * F') * (F * Dα * F') =
      G * (Dβ * dB) * (G' * F) * Dα * F' - G * Dβ * (G' * F) * (dA * Dα) * F' := by
  rw [mul_sub, sub_mul]
  congr 1
  · have h1 : G * Dβ * G' * (G * dB * G') = G * (Dβ * dB) * G' := by
      calc G * Dβ * G' * (G * dB * G')
          = G * Dβ * (G' * G) * dB * G' := by simp only [mul_assoc]
        _ = G * Dβ * 1 * dB * G' := by rw [hGG]
        _ = G * (Dβ * dB) * G' := by simp only [mul_one, mul_assoc]
    rw [h1]
    simp only [mul_assoc]
  · have h2 : F * dA * F' * (F * Dα * F') = F * (dA * Dα) * F' := by
      calc F * dA * F' * (F * Dα * F')
          = F * dA * (F' * F) * Dα * F' := by simp only [mul_assoc]
        _ = F * dA * 1 * Dα * F' := by rw [hFF]
        _ = F * (dA * Dα) * F' := by simp only [mul_one, mul_assoc]
    calc G * Dβ * G' * (F * dA * F') * (F * Dα * F')
        = G * Dβ * G' * (F * dA * F' * (F * Dα * F')) := by simp only [mul_assoc]
      _ = G * Dβ * G' * (F * (dA * Dα) * F') := by rw [h2]
      _ = G * Dβ * (G' * F) * (dA * Dα) * F' := by simp only [mul_assoc]

private lemma mat_conj_sub_mul {n : ℕ}
    {F G Dβ Dα dB dA : Matrix (Fin n) (Fin n) ℂ}
    (hGG : Gᴴ * G = 1) (hFF : Fᴴ * F = 1) :
    G * Dβ * Gᴴ * (G * dB * Gᴴ - F * dA * Fᴴ) * (F * Dα * Fᴴ) =
      G * (Dβ * dB) * (Gᴴ * F) * Dα * Fᴴ - G * Dβ * (Gᴴ * F) * (dA * Dα) * Fᴴ :=
  mat_conj_sub_mul_ring hGG hFF

/-- Coordinatewise derivative helper for EuclideanSpace ℂ (Fin n). -/
private lemma hasDerivAt_euclideanSpace_iff {n : ℕ} {g : ℝ → EuclideanSpace ℂ (Fin n)}
    {g' : EuclideanSpace ℂ (Fin n)} {t : ℝ} :
    HasDerivAt g g' t ↔ ∀ r : Fin n, HasDerivAt (fun s => g s r) (g' r) t := by
  let e : EuclideanSpace ℂ (Fin n) ≃L[ℝ] (Fin n → ℂ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℂ)
  constructor
  · intro h r
    have hpi : HasDerivAt (fun s => e (g s)) (e g') t := e.hasFDerivAt.comp_hasDerivAt t h
    exact (hasDerivAt_pi.mp hpi) r
  · intro h
    have hpi : HasDerivAt (fun s => e (g s)) (e g') t := hasDerivAt_pi.mpr h
    have hback : HasDerivAt (fun s => e.symm (e (g s))) (e.symm (e g')) t :=
      e.symm.hasFDerivAt.comp_hasDerivAt t hpi
    rw [e.symm_apply_apply] at hback
    exact hback.congr_of_eventuallyEq (Eventually.of_forall fun s => (e.symm_apply_apply (g s)).symm)

/-- Coordinate expansion of unitaryFlow in terms of the matrix entries. -/
private lemma unitaryFlow_apply {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (u₁ u₂ : ℝ) (r : Fin n) :
    unitaryFlow F G α β x u₁ u₂ r =
      ∑ j : Fin n, ∑ i : Fin n,
        G.1 r j * (G.1ᴴ * F.1) j i * (toEuclideanLin F.1ᴴ x i) *
        Complex.exp (Complex.I * ((u₁ * ((β j).re - (α i).re) + u₂ * ((β j).im - (α i).im) : ℝ) : ℂ)) := by
  unfold unitaryFlow
  dsimp only
  have hassoc :
      G.1 * Matrix.diagonal (fun j => Complex.exp (Complex.I * ((u₁ * (β j).re + u₂ * (β j).im : ℝ) : ℂ))) * G.1ᴴ *
      (F.1 * Matrix.diagonal (fun i => Complex.exp (-Complex.I * ((u₁ * (α i).re + u₂ * (α i).im : ℝ) : ℂ))) * F.1ᴴ) =
      G.1 * Matrix.diagonal (fun j => Complex.exp (Complex.I * ((u₁ * (β j).re + u₂ * (β j).im : ℝ) : ℂ))) *
      (G.1ᴴ * F.1) * Matrix.diagonal (fun i => Complex.exp (-Complex.I * ((u₁ * (α i).re + u₂ * (α i).im : ℝ) : ℂ))) * F.1ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, toLpLin_apply, PiLp.toLp_apply, five_mat_mulVec]
  congr 1; ext j; congr 1; ext i
  rw [← Complex.exp_add]; congr 2; push_cast; ring

/-- Coordinate expansion of unitaryFlowDeriv1. -/
private lemma unitaryFlowDeriv1_apply {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (u₁ u₂ : ℝ) (r : Fin n) :
    unitaryFlowDeriv1 F G α β x u₁ u₂ r =
      ∑ j : Fin n, ∑ i : Fin n,
        G.1 r j * (G.1ᴴ * F.1) j i * (toEuclideanLin F.1ᴴ x i) *
        (Complex.I * (((β j).re - (α i).re : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((u₁ * ((β j).re - (α i).re) + u₂ * ((β j).im - (α i).im) : ℝ) : ℂ))) := by
  unfold unitaryFlowDeriv1
  dsimp only
  have hGG : G.1ᴴ * G.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self G
  have hFF : F.1ᴴ * F.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self F
  rw [mat_conj_sub_mul hGG hFF, PiLp.smul_apply, smul_eq_mul, toLpLin_apply, PiLp.toLp_apply,
      Matrix.sub_mulVec, Pi.sub_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      five_mat_mulVec, five_mat_mulVec, ← Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1; ext j
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1; ext i
  have hex : Complex.exp (Complex.I * ((u₁ * (β j).re + u₂ * (β j).im : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((u₁ * (α i).re + u₂ * (α i).im : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((u₁ * ((β j).re - (α i).re) + u₂ * ((β j).im - (α i).im) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← hex]; push_cast; ring

/-- Coordinate expansion of unitaryFlowDeriv2. -/
private lemma unitaryFlowDeriv2_apply {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (u₁ u₂ : ℝ) (r : Fin n) :
    unitaryFlowDeriv2 F G α β x u₁ u₂ r =
      ∑ j : Fin n, ∑ i : Fin n,
        G.1 r j * (G.1ᴴ * F.1) j i * (toEuclideanLin F.1ᴴ x i) *
        (Complex.I * (((β j).im - (α i).im : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((u₁ * ((β j).re - (α i).re) + u₂ * ((β j).im - (α i).im) : ℝ) : ℂ))) := by
  unfold unitaryFlowDeriv2
  dsimp only
  have hGG : G.1ᴴ * G.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self G
  have hFF : F.1ᴴ * F.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self F
  rw [mat_conj_sub_mul hGG hFF, PiLp.smul_apply, smul_eq_mul, toLpLin_apply, PiLp.toLp_apply,
      Matrix.sub_mulVec, Pi.sub_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      five_mat_mulVec, five_mat_mulVec, ← Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1; ext j
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1; ext i
  have hex : Complex.exp (Complex.I * ((u₁ * (β j).re + u₂ * (β j).im : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((u₁ * (α i).re + u₂ * (α i).im : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((u₁ * ((β j).re - (α i).re) + u₂ * ((β j).im - (α i).im) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← hex]; push_cast; ring

/-- Differentiability of unitaryFlow in u₁ (partial derivative ∂₁ y). -/
theorem hasDerivAt_unitaryFlow_u1 {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (u₁ u₂ : ℝ) :
    HasDerivAt (fun s => unitaryFlow F G α β x s u₂)
      (unitaryFlowDeriv1 F G α β x u₁ u₂) u₁ := by
  rw [hasDerivAt_euclideanSpace_iff]
  intro r
  simp_rw [unitaryFlow_apply, unitaryFlowDeriv1_apply]
  refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun i _ => ?_
  have harg : HasDerivAt (fun s : ℝ =>
      Complex.I * ((s * ((β j).re - (α i).re) + u₂ * ((β j).im - (α i).im) : ℝ) : ℂ))
      (Complex.I * (((β j).re - (α i).re : ℝ) : ℂ)) u₁ := by
    have h1 : HasDerivAt (fun s : ℝ => s * ((β j).re - (α i).re) + u₂ * ((β j).im - (α i).im))
        ((β j).re - (α i).re) u₁ := by
      have := ((hasDerivAt_id u₁).mul_const ((β j).re - (α i).re)).add_const (u₂ * ((β j).im - (α i).im))
      simpa using this
    exact h1.ofReal_comp.const_mul Complex.I
  have hexp : HasDerivAt (fun s : ℝ =>
      Complex.exp (Complex.I * ((s * ((β j).re - (α i).re) + u₂ * ((β j).im - (α i).im) : ℝ) : ℂ)))
      (Complex.I * (((β j).re - (α i).re : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((u₁ * ((β j).re - (α i).re) + u₂ * ((β j).im - (α i).im) : ℝ) : ℂ))) u₁ := by
    simpa [mul_comm] using harg.cexp
  exact hexp.const_mul _

/-- Differentiability of unitaryFlow in u₂ (partial derivative ∂₂ y). -/
theorem hasDerivAt_unitaryFlow_u2 {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (u₁ u₂ : ℝ) :
    HasDerivAt (fun s => unitaryFlow F G α β x u₁ s)
      (unitaryFlowDeriv2 F G α β x u₁ u₂) u₂ := by
  rw [hasDerivAt_euclideanSpace_iff]
  intro r
  simp_rw [unitaryFlow_apply, unitaryFlowDeriv2_apply]
  refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun i _ => ?_
  have harg : HasDerivAt (fun s : ℝ =>
      Complex.I * ((u₁ * ((β j).re - (α i).re) + s * ((β j).im - (α i).im) : ℝ) : ℂ))
      (Complex.I * (((β j).im - (α i).im : ℝ) : ℂ)) u₂ := by
    have h1 : HasDerivAt (fun s : ℝ => u₁ * ((β j).re - (α i).re) + s * ((β j).im - (α i).im))
        ((β j).im - (α i).im) u₂ := by
      have := ((hasDerivAt_id u₂).mul_const ((β j).im - (α i).im)).const_add (u₁ * ((β j).re - (α i).re))
      simpa using this
    exact h1.ofReal_comp.const_mul Complex.I
  have hexp : HasDerivAt (fun s : ℝ =>
      Complex.exp (Complex.I * ((u₁ * ((β j).re - (α i).re) + s * ((β j).im - (α i).im) : ℝ) : ℂ)))
      (Complex.I * (((β j).im - (α i).im : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((u₁ * ((β j).re - (α i).re) + u₂ * ((β j).im - (α i).im) : ℝ) : ℂ))) u₂ := by
    simpa [mul_comm] using harg.cexp
  exact hexp.const_mul _

/-- Joint continuity of unitaryFlow and its two partial derivatives on ℝ × ℝ. -/
theorem continuous_unitaryFlow {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    Continuous (fun p : ℝ × ℝ => unitaryFlow F G α β x p.1 p.2) ∧
    Continuous (fun p : ℝ × ℝ => unitaryFlowDeriv1 F G α β x p.1 p.2) ∧
    Continuous (fun p : ℝ × ℝ => unitaryFlowDeriv2 F G α β x p.1 p.2) := by
  let e : EuclideanSpace ℂ (Fin n) ≃L[ℝ] (Fin n → ℂ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℂ)
  refine ⟨?_, ?_, ?_⟩
  · have hpi : Continuous (fun p : ℝ × ℝ => e (unitaryFlow F G α β x p.1 p.2)) := by
      rw [continuous_pi_iff]; intro r
      change Continuous (fun p : ℝ × ℝ => unitaryFlow F G α β x p.1 p.2 r)
      simp_rw [unitaryFlow_apply]; fun_prop
    exact (e.symm.continuous.comp hpi).congr fun p => e.symm_apply_apply _
  · have hpi : Continuous (fun p : ℝ × ℝ => e (unitaryFlowDeriv1 F G α β x p.1 p.2)) := by
      rw [continuous_pi_iff]; intro r
      change Continuous (fun p : ℝ × ℝ => unitaryFlowDeriv1 F G α β x p.1 p.2 r)
      simp_rw [unitaryFlowDeriv1_apply]; fun_prop
    exact (e.symm.continuous.comp hpi).congr fun p => e.symm_apply_apply _
  · have hpi : Continuous (fun p : ℝ × ℝ => e (unitaryFlowDeriv2 F G α β x p.1 p.2)) := by
      rw [continuous_pi_iff]; intro r
      change Continuous (fun p : ℝ × ℝ => unitaryFlowDeriv2 F G α β x p.1 p.2 r)
      simp_rw [unitaryFlowDeriv2_apply]; fun_prop
    exact (e.symm.continuous.comp hpi).congr fun p => e.symm_apply_apply _

/-- Polar derivatives of y(t cos θ, t sin θ) via chain rule. -/
theorem hasDerivAt_unitaryFlow_polar {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (t θ : ℝ) :
    HasDerivAt (fun s => unitaryFlow F G α β x (s * Real.cos θ) (s * Real.sin θ))
      (Real.cos θ • unitaryFlowDeriv1 F G α β x (t * Real.cos θ) (t * Real.sin θ) +
       Real.sin θ • unitaryFlowDeriv2 F G α β x (t * Real.cos θ) (t * Real.sin θ)) t ∧
    HasDerivAt (fun φ => unitaryFlow F G α β x (t * Real.cos φ) (t * Real.sin φ))
      ((-t * Real.sin θ) • unitaryFlowDeriv1 F G α β x (t * Real.cos θ) (t * Real.sin θ) +
       (t * Real.cos θ) • unitaryFlowDeriv2 F G α β x (t * Real.cos θ) (t * Real.sin θ)) θ := by
  constructor
  · rw [hasDerivAt_euclideanSpace_iff]
    intro r
    simp_rw [unitaryFlow_apply, PiLp.add_apply, PiLp.smul_apply, unitaryFlowDeriv1_apply,
      unitaryFlowDeriv2_apply, Complex.real_smul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun i _ => ?_
    have harg : HasDerivAt (fun s : ℝ =>
        Complex.I * ((s * Real.cos θ * ((β j).re - (α i).re) + s * Real.sin θ * ((β j).im - (α i).im) : ℝ) : ℂ))
        (Complex.I * ((Real.cos θ * ((β j).re - (α i).re) + Real.sin θ * ((β j).im - (α i).im) : ℝ) : ℂ)) t := by
      have h1 : HasDerivAt (fun s : ℝ => s * Real.cos θ * ((β j).re - (α i).re) + s * Real.sin θ * ((β j).im - (α i).im))
          (Real.cos θ * ((β j).re - (α i).re) + Real.sin θ * ((β j).im - (α i).im)) t := by
        have ha := ((hasDerivAt_id t).mul_const (Real.cos θ)).mul_const ((β j).re - (α i).re)
        have hb := ((hasDerivAt_id t).mul_const (Real.sin θ)).mul_const ((β j).im - (α i).im)
        have hab := ha.add hb
        rw [show Real.cos θ * ((β j).re - (α i).re) + Real.sin θ * ((β j).im - (α i).im) =
            1 * Real.cos θ * ((β j).re - (α i).re) + 1 * Real.sin θ * ((β j).im - (α i).im) by ring]
        exact hab.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp)
      exact h1.ofReal_comp.const_mul Complex.I
    have htot := (harg.cexp).const_mul (G.1 r j * (G.1ᴴ * F.1) j i * toEuclideanLin F.1ᴴ x i)
    convert htot using 1
    push_cast; ring
  · rw [hasDerivAt_euclideanSpace_iff]
    intro r
    simp_rw [unitaryFlow_apply, PiLp.add_apply, PiLp.smul_apply, unitaryFlowDeriv1_apply,
      unitaryFlowDeriv2_apply, Complex.real_smul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun i _ => ?_
    have harg : HasDerivAt (fun φ : ℝ =>
        Complex.I * ((t * Real.cos φ * ((β j).re - (α i).re) + t * Real.sin φ * ((β j).im - (α i).im) : ℝ) : ℂ))
        (Complex.I * (((-t * Real.sin θ) * ((β j).re - (α i).re) + (t * Real.cos θ) * ((β j).im - (α i).im) : ℝ) : ℂ)) θ := by
      have h1 : HasDerivAt (fun φ : ℝ => t * Real.cos φ * ((β j).re - (α i).re) + t * Real.sin φ * ((β j).im - (α i).im))
          ((-t * Real.sin θ) * ((β j).re - (α i).re) + (t * Real.cos θ) * ((β j).im - (α i).im)) θ := by
        have ha := ((Real.hasDerivAt_cos θ).const_mul t).mul_const ((β j).re - (α i).re)
        have hb := ((Real.hasDerivAt_sin θ).const_mul t).mul_const ((β j).im - (α i).im)
        have hab := ha.add hb
        rw [show (-t * Real.sin θ) * ((β j).re - (α i).re) + (t * Real.cos θ) * ((β j).im - (α i).im) =
            t * -Real.sin θ * ((β j).re - (α i).re) + t * Real.cos θ * ((β j).im - (α i).im) by ring]
        exact hab.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp)
      exact h1.ofReal_comp.const_mul Complex.I
    have htot := (harg.cexp).const_mul (G.1 r j * (G.1ᴴ * F.1) j i * toEuclideanLin F.1ᴴ x i)
    convert htot using 1
    push_cast; ring

/-- Derivative energy bound: ‖∂₁ y‖² + ‖∂₂ y‖² ≤ D² whenever J(A - B) ≤ D and ‖x‖ = 1. -/
theorem deriv_energy_unitaryFlow {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (hA : A = F.1 * Matrix.diagonal α * F.1ᴴ)
    (hB : B = G.1 * Matrix.diagonal β * G.1ᴴ)
    {D : ℝ} (hJ : ∀ v : EuclideanSpace ℂ (Fin n),
      ‖toEuclideanLin (A - B) v‖ ^ 2 + ‖toEuclideanLin (A - B)ᴴ v‖ ^ 2 ≤ 2 * D ^ 2 * ‖v‖ ^ 2)
    {x : EuclideanSpace ℂ (Fin n)} (hx : ‖x‖ = 1) (u₁ u₂ : ℝ) :
    ‖unitaryFlowDeriv1 F G α β x u₁ u₂‖ ^ 2 + ‖unitaryFlowDeriv2 F G α β x u₁ u₂‖ ^ 2 ≤ D ^ 2 := by
  let E : Matrix (Fin n) (Fin n) ℂ := A - B
  let X : Matrix (Fin n) (Fin n) ℂ := ((1 / 2 : ℂ)) • (E + Eᴴ)
  let Y : Matrix (Fin n) (Fin n) ℂ := ((1 / (2 * Complex.I) : ℂ)) • (E - Eᴴ)
  have hReA : ((1 / 2 : ℂ)) • (A + Aᴴ) = F.1 * Matrix.diagonal (fun i => ((α i).re : ℂ)) * F.1ᴴ := by
    rw [hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc F.1, Matrix.mul_assoc F.1,
        ← Matrix.mul_add, ← Matrix.add_mul, ← Matrix.mul_smul, ← Matrix.smul_mul]
    congr 2; ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, Pi.star_apply,
      RCLike.star_def, smul_eq_mul]
    split_ifs <;> [rw [Complex.add_conj]; skip] <;> (push_cast; ring)
  have hReB : ((1 / 2 : ℂ)) • (B + Bᴴ) = G.1 * Matrix.diagonal (fun j => ((β j).re : ℂ)) * G.1ᴴ := by
    rw [hB, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc G.1, Matrix.mul_assoc G.1,
        ← Matrix.mul_add, ← Matrix.add_mul, ← Matrix.mul_smul, ← Matrix.smul_mul]
    congr 2; ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, Pi.star_apply,
      RCLike.star_def, smul_eq_mul]
    split_ifs <;> [rw [Complex.add_conj]; skip] <;> (push_cast; ring)
  have hImA : ((1 / (2 * Complex.I) : ℂ)) • (A - Aᴴ) =
      F.1 * Matrix.diagonal (fun i => ((α i).im : ℂ)) * F.1ᴴ := by
    rw [hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc F.1, Matrix.mul_assoc F.1,
        ← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.mul_smul, ← Matrix.smul_mul]
    congr 2; ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Pi.star_apply,
      RCLike.star_def, smul_eq_mul]
    split_ifs
    · rw [Complex.sub_conj]; push_cast; have hI := Complex.I_ne_zero; field_simp [hI]
    · ring
  have hImB : ((1 / (2 * Complex.I) : ℂ)) • (B - Bᴴ) =
      G.1 * Matrix.diagonal (fun j => ((β j).im : ℂ)) * G.1ᴴ := by
    rw [hB, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc G.1, Matrix.mul_assoc G.1,
        ← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.mul_smul, ← Matrix.smul_mul]
    congr 2; ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Pi.star_apply,
      RCLike.star_def, smul_eq_mul]
    split_ifs
    · rw [Complex.sub_conj]; push_cast; have hI := Complex.I_ne_zero; field_simp [hI]
    · ring
  have hX : G.1 * Matrix.diagonal (fun j => ((β j).re : ℂ)) * G.1ᴴ -
      F.1 * Matrix.diagonal (fun i => ((α i).re : ℂ)) * F.1ᴴ = -X := by
    rw [← hReB, ← hReA]; simp only [X, E, Matrix.conjTranspose_sub]; module
  have hY : G.1 * Matrix.diagonal (fun j => ((β j).im : ℂ)) * G.1ᴴ -
      F.1 * Matrix.diagonal (fun i => ((α i).im : ℂ)) * F.1ᴴ = -Y := by
    rw [← hImB, ← hImA]; simp only [Y, E, Matrix.conjTranspose_sub]; module
  set Dβ := Matrix.diagonal (fun j => Complex.exp (Complex.I * ((u₁ * (β j).re + u₂ * (β j).im : ℝ) : ℂ)))
  set Dα := Matrix.diagonal (fun i => Complex.exp (-Complex.I * ((u₁ * (α i).re + u₂ * (α i).im : ℝ) : ℂ)))
  have hDα_eq : Dα = Matrix.diagonal (fun i => Complex.exp (Complex.I * ((-(u₁ * (α i).re + u₂ * (α i).im) : ℝ) : ℂ))) := by
    ext i j; simp only [Dα, Matrix.diagonal_apply]; split_ifs <;> [congr 1; rfl]; push_cast; ring
  have hUB := conj_unitary_conjTranspose_mul_self G (diag_exp_conjTranspose_mul_self (fun j => u₁ * (β j).re + u₂ * (β j).im))
  have hUA : (F.1 * Dα * F.1ᴴ)ᴴ * (F.1 * Dα * F.1ᴴ) = 1 := by
    rw [hDα_eq]; exact conj_unitary_conjTranspose_mul_self F (diag_exp_conjTranspose_mul_self (fun i => -(u₁ * (α i).re + u₂ * (α i).im)))
  let w : EuclideanSpace ℂ (Fin n) := toEuclideanLin (F.1 * Dα * F.1ᴴ) x
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_toEuclideanLin_of_conjTranspose_mul_self hUA x, hx]
  have hnorm1 : ‖unitaryFlowDeriv1 F G α β x u₁ u₂‖ = ‖toEuclideanLin X w‖ := by
    unfold unitaryFlowDeriv1
    dsimp only
    rw [hX, norm_smul, Complex.norm_I, one_mul]
    have hcomp : toEuclideanLin (G.1 * Dβ * G.1ᴴ * (-X) * (F.1 * Dα * F.1ᴴ)) x =
        toEuclideanLin (G.1 * Dβ * G.1ᴴ) (-(toEuclideanLin X w)) := by
      apply PiLp.ext; intro r
      simp only [w, toLpLin_apply, PiLp.toLp_apply, WithLp.ofLp_neg, Matrix.neg_mulVec,
        Matrix.mulVec_neg, Matrix.mul_neg, Matrix.neg_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hcomp, norm_toEuclideanLin_of_conjTranspose_mul_self hUB, norm_neg]
  have hnorm2 : ‖unitaryFlowDeriv2 F G α β x u₁ u₂‖ = ‖toEuclideanLin Y w‖ := by
    unfold unitaryFlowDeriv2
    dsimp only
    rw [hY, norm_smul, Complex.norm_I, one_mul]
    have hcomp : toEuclideanLin (G.1 * Dβ * G.1ᴴ * (-Y) * (F.1 * Dα * F.1ᴴ)) x =
        toEuclideanLin (G.1 * Dβ * G.1ᴴ) (-(toEuclideanLin Y w)) := by
      apply PiLp.ext; intro r
      simp only [w, toLpLin_apply, PiLp.toLp_apply, WithLp.ofLp_neg, Matrix.neg_mulVec,
        Matrix.mulVec_neg, Matrix.mul_neg, Matrix.neg_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hcomp, norm_toEuclideanLin_of_conjTranspose_mul_self hUB, norm_neg]
  rw [hnorm1, hnorm2]
  have hpar := norm_sq_add_conjTranspose_eq_two_mul_hermitian_parts E w
  have hJw := hJ w
  rw [hw_norm, one_pow, mul_one] at hJw
  dsimp only [E, X, Y] at hpar hJw ⊢
  linarith

/-- Integrability helper for each spectral term in `integral_k_mean_unitaryFlow`. -/
private lemma integrableOn_k_exp_avg (ω c : ℂ) :
    IntegrableOn (fun t : ℝ =>
      c * ((k t : ℂ) * ((2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((ω.re * (t * Real.cos θ) +
            ω.im * (t * Real.sin θ) : ℝ) : ℂ))))) (Ioi (0 : ℝ)) := by
  refine (integrableOn_k.norm.const_mul ‖c‖).mono' (by
    have h2 : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (Complex.I * ((ω.re * (p.1 * Real.cos p.2) +
          ω.im * (p.1 * Real.sin p.2) : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul (continuous_fst.mul (Real.continuous_cos.comp continuous_snd))).add
          (continuous_const.mul (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))))))
    have hc : Continuous (fun t : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((ω.re * (t * Real.cos θ) +
          ω.im * (t * Real.sin θ) : ℝ) : ℂ))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 0 (2 * Real.pi)
    exact (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_k).mul
      (continuous_const.mul hc))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hm1 : ‖(2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((ω.re * (t * Real.cos θ) +
        ω.im * (t * Real.sin θ) : ℝ) : ℂ))‖ ≤ 1 := by
    rw [norm_mul, norm_inv, show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
    have hle : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((ω.re * (t * Real.cos θ) +
          ω.im * (t * Real.sin θ) : ℝ) : ℂ))‖ ≤ 2 * Real.pi := by
      calc _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖Complex.exp (Complex.I * ((ω.re * (t * Real.cos θ) +
              ω.im * (t * Real.sin θ) : ℝ) : ℂ))‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by positivity)
        _ = ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) := by
            congr 1; ext θ
            rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        _ = 2 * Real.pi := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  calc ‖c‖ * (|k t| * _) ≤ ‖c‖ * (|k t| * 1) := by gcongr
    _ = ‖c‖ * |k t| := by ring

/-- Generic finite-sum reassociation for `G * M * Fᴴ * x`. -/
private lemma sum_triple_reassoc {n : ℕ}
    (g : Fin n → ℂ) (u w : Fin n → Fin n → ℂ) (f : Fin n → Fin n → ℂ) (x : Fin n → ℂ) :
    ∑ m : Fin n, (∑ i : Fin n, (∑ j : Fin n, g j * (w j i * u j i)) * f i m) * x m =
      ∑ j : Fin n, ∑ i : Fin n, g j * u j i * (∑ m : Fin n, f i m * x m) * w j i := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => by ring

/-- Coordinate expansion of the circle mean of `unitaryFlow`. -/
private lemma mean_unitaryFlow_coord {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (r : Fin n) (t : ℝ) :
    ((2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi),
      unitaryFlow F G α β x (t * Real.cos θ) (t * Real.sin θ)) r =
      ∑ j : Fin n, ∑ i : Fin n,
        G.1 r j * (G.1ᴴ * F.1) j i * (toEuclideanLin F.1ᴴ x i) *
        ((2 * Real.pi : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * (((β j - α i).re * (t * Real.cos θ) +
              (β j - α i).im * (t * Real.sin θ) : ℝ) : ℂ))) := by
  let eval_r : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ :=
    { toLinearMap :=
        { toFun := fun v => v r
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      cont := (EuclideanSpace.proj r).continuous }
  have heval_apply : ∀ v : EuclideanSpace ℂ (Fin n), eval_r v = v r := fun _ => rfl
  simp only [PiLp.smul_apply, Complex.real_smul]
  have hθ_int : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      unitaryFlow F G α β x (t * Real.cos θ) (t * Real.sin θ)) r =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        unitaryFlow F G α β x (t * Real.cos θ) (t * Real.sin θ) r := by
    have hc : Continuous (fun θ : ℝ => unitaryFlow F G α β x (t * Real.cos θ) (t * Real.sin θ)) :=
      Continuous.comp (g := fun q : ℝ × ℝ => unitaryFlow F G α β x q.1 q.2)
        (f := fun θ : ℝ => (t * Real.cos θ, t * Real.sin θ))
        (continuous_unitaryFlow F G α β x).1
        ((continuous_const.mul Real.continuous_cos).prodMk (continuous_const.mul Real.continuous_sin))
    rw [← heval_apply]
    exact (eval_r.intervalIntegral_comp_comm (hc.intervalIntegrable 0 (2 * Real.pi))).symm
  rw [hθ_int]
  simp_rw [unitaryFlow_apply]
  have hcont_ji : ∀ j i : Fin n, Continuous (fun θ : ℝ =>
      G.1 r j * (G.1ᴴ * F.1) j i * (toEuclideanLin F.1ᴴ x i) *
        Complex.exp (Complex.I * ((t * Real.cos θ * ((β j).re - (α i).re) +
          t * Real.sin θ * ((β j).im - (α i).im) : ℝ) : ℂ))) := fun j i =>
    continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp
        (((continuous_const.mul Real.continuous_cos).mul continuous_const).add
          ((continuous_const.mul Real.continuous_sin).mul continuous_const)))))
  have hcont_sum : ∀ (s : Finset (Fin n)) (j : Fin n), Continuous (fun θ : ℝ =>
      ∑ i ∈ s, G.1 r j * (G.1ᴴ * F.1) j i * (toEuclideanLin F.1ᴴ x i) *
        Complex.exp (Complex.I * ((t * Real.cos θ * ((β j).re - (α i).re) +
          t * Real.sin θ * ((β j).im - (α i).im) : ℝ) : ℂ))) := fun s j => by
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s ha ih =>
      simp_rw [Finset.sum_cons]
      exact (hcont_ji j a).add ih
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    (hcont_sum Finset.univ j).intervalIntegrable 0 (2 * Real.pi))]
  have hsum_j : ∀ j : Fin n,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∑ i : Fin n,
          G.1 r j * (G.1ᴴ * F.1) j i * (toEuclideanLin F.1ᴴ x i) *
            Complex.exp (Complex.I * ((t * Real.cos θ * ((β j).re - (α i).re) +
              t * Real.sin θ * ((β j).im - (α i).im) : ℝ) : ℂ)) =
      ∑ i : Fin n,
        G.1 r j * (G.1ᴴ * F.1) j i * (toEuclideanLin F.1ᴴ x i) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * ((t * Real.cos θ * ((β j).re - (α i).re) +
              t * Real.sin θ * ((β j).im - (α i).im) : ℝ) : ℂ)) := fun j => by
    rw [intervalIntegral.integral_finsetSum (fun i _ => (hcont_ji j i).intervalIntegrable 0 (2 * Real.pi))]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact intervalIntegral.integral_const_mul _ _
  simp_rw [hsum_j]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have harg : ∀ θ : ℝ,
      ((t * Real.cos θ * ((β j).re - (α i).re) + t * Real.sin θ * ((β j).im - (α i).im) : ℝ) : ℂ) =
      (((β j - α i).re * (t * Real.cos θ) + (β j - α i).im * (t * Real.sin θ) : ℝ) : ℂ) := by
    intro θ; simp only [Complex.sub_re, Complex.sub_im]; push_cast; ring
  simp_rw [harg]
  push_cast; ring

/-- Reordered polar argument form of `fourier_inversion_W`. -/
private lemma fourier_inversion_W_reordered (ω : ℂ) :
    ∫ t in Ioi (0 : ℝ), (k t : ℂ) * ((2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((ω.re * (t * Real.cos θ) +
          ω.im * (t * Real.sin θ) : ℝ) : ℂ))) = (W ω : ℂ) := by
  have hcast : ∀ t θ : ℝ,
      ((ω.re * (t * Real.cos θ) + ω.im * (t * Real.sin θ) : ℝ) : ℂ) =
      (ω.re : ℂ) * ((t : ℂ) * (Real.cos θ : ℂ)) + (ω.im : ℂ) * ((t : ℂ) * (Real.sin θ : ℂ)) := by
    intro t θ; push_cast; rfl
  simp_rw [hcast]
  exact fourier_inversion_W ω

/-- Filtered radial integral of the circle mean of unitaryFlow equals G * M * Fᴴ x. -/
theorem integral_k_mean_unitaryFlow {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    let M : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun j i => (W (β j - α i) : ℂ) * (G.1ᴴ * F.1) j i
    ∫ t in Ioi (0 : ℝ), k t •
      ((2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi),
        unitaryFlow F G α β x (t * Real.cos θ) (t * Real.sin θ)) =
      toEuclideanLin (G.1 * M * F.1ᴴ) x := by
  intro M
  let m : ℝ → EuclideanSpace ℂ (Fin n) := fun t =>
    (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi),
      unitaryFlow F G α β x (t * Real.cos θ) (t * Real.sin θ)
  have hm_cont : Continuous m := by
    unfold m
    refine (continuous_const : Continuous fun _ : ℝ => (2 * Real.pi)⁻¹).smul ?_
    have hpair : Continuous (fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) :=
      (continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
        (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))
    have h2 : Continuous (fun p : ℝ × ℝ => unitaryFlow F G α β x (p.1 * Real.cos p.2) (p.1 * Real.sin p.2)) :=
      Continuous.comp (g := fun q : ℝ × ℝ => unitaryFlow F G α β x q.1 q.2)
        (f := fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
        (continuous_unitaryFlow F G α β x).1 hpair
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 0 (2 * Real.pi)
  have hm_norm : ∀ t : ℝ, ‖m t‖ ≤ ‖x‖ := by
    intro t
    unfold m
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        unitaryFlow F G α β x (t * Real.cos θ) (t * Real.sin θ)‖ ≤
        ∫ _ in (0 : ℝ)..(2 * Real.pi), ‖x‖ := by
      calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            unitaryFlow F G α β x (t * Real.cos θ) (t * Real.sin θ)‖
          ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖unitaryFlow F G α β x (t * Real.cos θ) (t * Real.sin θ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by positivity)
        _ = ∫ _ in (0 : ℝ)..(2 * Real.pi), ‖x‖ := by
            congr 1; ext θ; exact norm_unitaryFlow F G α β x _ _
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          unitaryFlow F G α β x (t * Real.cos θ) (t * Real.sin θ)‖
        ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * ‖x‖) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ‖x‖ := by field_simp [Real.pi_pos.ne']
  have hint_km : IntegrableOn (fun t => k t • m t) (Ioi (0 : ℝ)) := by
    refine (integrableOn_k.norm.mul_const ‖x‖).mono' (continuous_k.smul hm_cont).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hm_norm t) (abs_nonneg _)
  apply PiLp.ext; intro r
  let eval_r : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ :=
    { toLinearMap :=
        { toFun := fun v => v r
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      cont := (EuclideanSpace.proj r).continuous }
  have heval_apply : ∀ v : EuclideanSpace ℂ (Fin n), eval_r v = v r := fun _ => rfl
  have heval_int : (∫ t in Ioi (0 : ℝ), k t • m t) r = ∫ t in Ioi (0 : ℝ), eval_r (k t • m t) := by
    rw [← heval_apply]
    exact (eval_r.integral_comp_comm hint_km).symm
  rw [heval_int]
  have hcoord : ∀ t : ℝ, eval_r (k t • m t) =
      ∑ j : Fin n, ∑ i : Fin n,
        G.1 r j * (G.1ᴴ * F.1) j i * (toEuclideanLin F.1ᴴ x i) *
        ((k t : ℂ) * ((2 * Real.pi : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * (((β j - α i).re * (t * Real.cos θ) +
              (β j - α i).im * (t * Real.sin θ) : ℝ) : ℂ)))) := by
    intro t
    rw [heval_apply, PiLp.smul_apply, Complex.real_smul, mean_unitaryFlow_coord]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hcoord]
  have hint_ji : ∀ j i : Fin n,
      IntegrableOn (fun t : ℝ =>
        G.1 r j * (G.1ᴴ * F.1) j i * (toEuclideanLin F.1ᴴ x i) *
        ((k t : ℂ) * ((2 * Real.pi : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * (((β j - α i).re * (t * Real.cos θ) +
              (β j - α i).im * (t * Real.sin θ) : ℝ) : ℂ))))) (Ioi (0 : ℝ)) := fun j i =>
    integrableOn_k_exp_avg (β j - α i) (G.1 r j * (G.1ᴴ * F.1) j i * toEuclideanLin F.1ᴴ x i)
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun j _ =>
        integrable_finsetSum Finset.univ fun i _ => hint_ji j i)]
  have hsum_int_j : ∀ j : Fin n,
      ∫ t in Ioi (0 : ℝ), ∑ i : Fin n,
        G.1 r j * (G.1ᴴ * F.1) j i * (toEuclideanLin F.1ᴴ x i) *
        ((k t : ℂ) * ((2 * Real.pi : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * (((β j - α i).re * (t * Real.cos θ) +
              (β j - α i).im * (t * Real.sin θ) : ℝ) : ℂ)))) =
      ∑ i : Fin n, G.1 r j * (G.1ᴴ * F.1) j i * (toEuclideanLin F.1ᴴ x i) *
        (W (β j - α i) : ℂ) := fun j => by
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hint_ji j i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_const_mul, fourier_inversion_W_reordered]
  simp_rw [hsum_int_j]
  have hR_rhs : toEuclideanLin (G.1 * M * F.1ᴴ) x r =
      ∑ m : Fin n, (∑ i : Fin n, (∑ j : Fin n, G.1 r j * ((W (β j - α i) : ℂ) * (G.1ᴴ * F.1) j i)) *
        F.1ᴴ i m) * x.ofLp m := by
    rw [toLpLin_apply, PiLp.toLp_apply]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.mul_apply]
    congr 1
  have hFx : ∀ i : Fin n, toEuclideanLin F.1ᴴ x i = ∑ m : Fin n, F.1ᴴ i m * x.ofLp m := fun i => by
    rw [toLpLin_apply, PiLp.toLp_apply]; rfl
  simp_rw [hFx]
  rw [hR_rhs]
  exact (sum_triple_reassoc (fun j => G.1 r j) (fun j i => (G.1ᴴ * F.1) j i)
    (fun j i => (W (β j - α i) : ℂ)) (fun i m => F.1ᴴ i m) (fun m => x.ofLp m)).symm

end Sp07
