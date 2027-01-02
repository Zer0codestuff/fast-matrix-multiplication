import ShiftedKODensity

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

theorem inverseSqrt_translate (s B : ℝ) (hB : 0≤B) :
    IntegrableOn (fun z : ℝ => (Real.sqrt (s-z))⁻¹) (Icc (s-B) s) volume ∧
      (∫ z in Icc (s-B) s,(Real.sqrt (s-z))⁻¹)=2*Real.sqrt B := by
  obtain ⟨hi,hJ⟩ := inverseSqrt_integrableIntegral B hB
  have ha : s-B≤s := by linarith
  have hi' := (intervalIntegrable_iff_integrableOn_Icc_of_le hB).mpr hi
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mp
    simpa using (hi'.comp_sub_left s).symm
  · rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ha,
      intervalIntegral.integral_comp_sub_left (f:=fun t=>(Real.sqrt t)⁻¹) s]
    simp only [sub_self,sub_sub_cancel]
    rw [intervalIntegral.integral_of_le hB,←integral_Icc_eq_integral_Ioc,hJ]

theorem inverseSqrt_average_bound (s A : ℝ) (hs : 0<s) (hA : 0<A) :
    (∫⁻ z in Icc A (2*A),ENNReal.ofReal ((Real.sqrt (s-z))⁻¹)) ≤
      ENNReal.ofReal (8*A*(Real.sqrt s)⁻¹) := by
  have hAA : A≤2*A := by linarith
  have hM : Measurable (fun z : ℝ=>ENNReal.ofReal ((Real.sqrt (s-z))⁻¹)) := by fun_prop
  by_cases h : s≤4*A
  · have hB : 0≤4*A := by positivity
    obtain ⟨hi,hJ⟩ := inverseSqrt_translate s (4*A) hB
    let j : ℝ→ENNReal := fun z=>ENNReal.ofReal ((Real.sqrt (s-z))⁻¹)
    have hbound : ∀ z∈Icc A (2*A),j z≤(Icc (s-4*A) s).indicator j z := by
      intro z hz
      by_cases hz' : z≤s
      · rw [Set.indicator_of_mem (show z∈Icc (s-4*A) s from ⟨by linarith [hz.1],hz'⟩)]
      · have : j z=0 := by
          dsimp [j]
          rw [Real.sqrt_eq_zero_of_nonpos (by linarith),inv_zero,ENNReal.ofReal_zero]
        rw [this]
        exact zero_le
    change (∫⁻ z in Icc A (2*A),j z)≤_
    calc
      _ ≤ ∫⁻ z in Icc A (2*A),(Icc (s-4*A) s).indicator j z :=
        setLIntegral_mono' measurableSet_Icc hbound
      _ ≤ ∫⁻ z,(Icc (s-4*A) s).indicator j z :=
        lintegral_mono' Measure.restrict_le_self (le_refl _)
      _ = ENNReal.ofReal (2*Real.sqrt (4*A)) := by
        rw [lintegral_indicator measurableSet_Icc]
        dsimp [j]
        rw [← ofReal_integral_eq_lintegral_ofReal hi
          (ae_of_all _ (fun z=>inverseSqrt_nonneg (s-z))),hJ]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hx := Real.sqrt_le_sqrt h
        have hb : Real.sqrt (4*A)=2*Real.sqrt A := by
          rw [Real.sqrt_mul (by norm_num : 0≤(4:ℝ)),show Real.sqrt 4=2 by norm_num]
        have hs' := Real.sqrt_pos.mpr hs
        rw [←div_eq_mul_inv,le_div_iff₀ hs']
        rw [hb] at hx ⊢
        nlinarith [Real.sq_sqrt hA.le,mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg A)]
  · have h4 : 4*A<s := lt_of_not_ge h
    have hval : ∀ z∈Icc A (2*A), (Real.sqrt (s-z))⁻¹≤2*(Real.sqrt s)⁻¹ := by
      intro z hz
      have hzv : 0<s-z := by linarith [hz.2]
      have hzs : Real.sqrt s≤2*Real.sqrt (s-z) := by
        nlinarith [Real.sq_sqrt hs.le,Real.sq_sqrt hzv.le,Real.sqrt_nonneg s,
          Real.sqrt_nonneg (s-z),hz.2]
      rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (Real.sqrt_pos.mpr hzv) (Real.sqrt_pos.mpr hs)]
      simpa using hzs
    calc
      _ ≤ ∫⁻ z in Icc A (2*A),ENNReal.ofReal (2*(Real.sqrt s)⁻¹) :=
        setLIntegral_mono' measurableSet_Icc (fun z hz=>ENNReal.ofReal_le_ofReal (hval z hz))
      _ = ENNReal.ofReal (2*(Real.sqrt s)⁻¹*A) := by
        rw [setLIntegral_const,Real.volume_Icc,show 2*A-A=A by ring,
          ←ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by apply ENNReal.ofReal_le_ofReal; nlinarith [mul_nonneg hA.le (inverseSqrt_nonneg s)]

end Brezis.RadialEnergy
