import ShiftedKOInverse
import Mathlib.Analysis.Calculus.FDeriv.Extend

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators
namespace Brezis.RadialEnergy

/-- Both one-sided derivative limits on a finite open interval give the
    actual derivative at its middle point. -/
theorem local_removable_derivative (u v : ℝ→ℝ) (J : ℝ) (hJ : 0<J)
    (hu : ContinuousAt u 0) (hv : ContinuousAt v 0)
    (hd : ∀ t,0 < |t| → |t| < J→HasDerivAt u (v t) t) :
    HasDerivAt u (v 0) 0 := by
  have hp : (Ioo (0:ℝ) J)∈𝓝[>] (0:ℝ) := by
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hJ))
  have hm : (Ioo (-J) (0:ℝ))∈𝓝[<] (0:ℝ) := by
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (neg_neg_of_pos hJ))) self_mem_nhdsWithin
  have hpos : HasDerivWithinAt u (v 0) (Ici 0) 0 := by
    apply hasDerivWithinAt_Ici_of_tendsto_deriv
      (s:=Ioo (0:ℝ) J) (fun t ht=>(hd t (by rw [abs_of_pos ht.1]; exact ht.1)
        (by rw [abs_of_pos ht.1]; exact ht.2)).differentiableAt.differentiableWithinAt)
      hu.continuousWithinAt hp
    apply (tendsto_nhdsWithin_mono_left (subset_univ (Ioi (0:ℝ))) (show Tendsto v (𝓝[univ] 0) (𝓝 (v 0)) from by simpa using hv.tendsto)).congr'
    filter_upwards [hp] with t ht
    exact (hd t (by rw [abs_of_pos ht.1]; exact ht.1)
      (by rw [abs_of_pos ht.1]; exact ht.2)).deriv.symm
  have hneg : HasDerivWithinAt u (v 0) (Iic 0) 0 := by
    apply hasDerivWithinAt_Iic_of_tendsto_deriv
      (s:=Ioo (-J) (0:ℝ)) (fun t ht=>(hd t (by rw [abs_of_neg ht.2]; linarith [ht.2])
        (by rw [abs_of_neg ht.2]; linarith [ht.1])).differentiableAt.differentiableWithinAt)
      hu.continuousWithinAt hm
    apply (tendsto_nhdsWithin_mono_left (subset_univ (Iio (0:ℝ))) (show Tendsto v (𝓝[univ] 0) (𝓝 (v 0)) from by simpa using hv.tendsto)).congr'
    filter_upwards [hm] with t ht
    exact (hd t (by rw [abs_of_neg ht.2]; linarith [ht.2])
      (by rw [abs_of_neg ht.2]; linarith [ht.1])).deriv.symm
  simpa using hneg.union hpos

end Brezis.RadialEnergy
