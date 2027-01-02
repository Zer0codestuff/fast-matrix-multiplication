import CompactIntegralApprox
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution ENNReal
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

abbrev UnitSphere (V : Type*) [NormedAddCommGroup V] :=
  ↥(sphere (0:V) 1)

noncomputable def angularDirection (y₀ : UnitSphere V) (x : V) : UnitSphere V := by
  classical
  exact ⟨if x=0 then (y₀:V) else ‖x‖⁻¹ • x,by
    by_cases hx : x=0
    · simpa only [if_pos hx] using y₀.property
    · rw [if_neg hx,mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']⟩

theorem angularDirection_measurable (y₀ : UnitSphere V) :
    Measurable (angularDirection y₀) := by
  classical
  apply Measurable.subtype_mk
  exact Measurable.ite (isClosed_singleton (X:=V) (x:=0)).measurableSet
      measurable_const (measurable_norm.inv.smul measurable_id)

theorem angularDirection_nonzero (y₀ : UnitSphere V) {x : V} (hx : x≠0) :
    (angularDirection y₀ x:V)=‖x‖⁻¹ • x := by simp [angularDirection,hx]

noncomputable def unitBallProbability (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] : Measure V :=
  (volume (ball (0:V) 1))⁻¹ • volume.restrict (ball (0:V) 1)

theorem unitBallProbability_isProbability : IsProbabilityMeasure (unitBallProbability V) := by
  refine ⟨?_⟩
  unfold unitBallProbability
  rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (measure_ball_pos volume (0:V) zero_lt_one).ne'
    (measure_ball_lt_top).ne

noncomputable def angularProbability (y₀ : UnitSphere V) : Measure (UnitSphere V) :=
  Measure.map (angularDirection y₀) (unitBallProbability V)

theorem angularProbability_isProbability (y₀ : UnitSphere V) : IsProbabilityMeasure (angularProbability y₀) := by
  letI : IsProbabilityMeasure (unitBallProbability V) := unitBallProbability_isProbability
  refine ⟨?_⟩
  unfold angularProbability
  rw [Measure.map_apply (angularDirection_measurable y₀) MeasurableSet.univ,Set.preimage_univ,measure_univ]

/-- Ordinary normalized volume on the centered unit ball is invariant
    under every actual orthogonal linear isometry. -/
theorem unitBallProbability_isometry (T : V ≃ₗᵢ[ℝ] V) :
    MeasurePreserving T (unitBallProbability V) (unitBallProbability V) := by
  refine ⟨T.continuous.measurable,?_⟩
  have hB : T ⁻¹' ball (0:V) 1=ball 0 1 := by
    ext x
    simp [mem_ball,dist_zero_right,T.norm_map]
  unfold unitBallProbability
  ext s hs
  rw [Measure.map_apply T.continuous.measurable hs,
    Measure.smul_apply,Measure.smul_apply,
    Measure.restrict_apply (T.continuous.measurable hs),Measure.restrict_apply hs]
  congr 1
  rw [←hB,←Set.preimage_inter,←Measure.map_apply T.continuous.measurable (hs.inter measurableSet_ball),
    T.measurePreserving.map_eq,hB]

end Brezis
