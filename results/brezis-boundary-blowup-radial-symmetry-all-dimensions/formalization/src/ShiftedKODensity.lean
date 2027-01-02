import KellerOssermanTail
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Prod

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

noncomputable def shiftedKODensity (F : ℝ→ℝ) (z t : ℝ) : ℝ :=
  (Real.sqrt (F t-z))⁻¹

theorem inverseSqrt_nonneg (t : ℝ) : 0≤(Real.sqrt t)⁻¹ :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem inverseSqrt_integrableIntegral (B : ℝ) (hB : 0≤B) :
    IntegrableOn (fun t : ℝ => (Real.sqrt t)⁻¹) (Icc 0 B) volume ∧
      (∫ t in Icc (0:ℝ) B,(Real.sqrt t)⁻¹)=2*Real.sqrt B := by
  have he : ∀ t∈Icc (0:ℝ) B, (Real.sqrt t)⁻¹=t^(-(1/2:ℝ)) := by
    intro t ht
    rw [Real.sqrt_eq_rpow,Real.rpow_neg ht.1]
  have hi : IntervalIntegrable (fun t : ℝ => t^(-(1/2:ℝ))) volume 0 B :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hi' := (intervalIntegrable_iff_integrableOn_Icc_of_le hB).mp hi
  constructor
  · exact hi'.congr ((ae_restrict_mem measurableSet_Icc).mono fun t ht => (he t ht).symm)
  · have hs : (∫ t in Icc (0:ℝ) B,(Real.sqrt t)⁻¹) =
        ∫ t in Icc (0:ℝ) B,t^(-(1/2:ℝ)) :=
      setIntegral_congr_fun measurableSet_Icc he
    rw [hs,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hB]
    rw [integral_rpow (Or.inl (by norm_num : -1 < -(1/2:ℝ)))]
    norm_num
    rw [←Real.sqrt_eq_rpow]
    ring

end Brezis.RadialEnergy
