import AngularMeasure

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution ENNReal
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

theorem unitBallProbability_ae_nonzero : ∀ᵐ x ∂(unitBallProbability V),x≠0 := by
  rw [ae_iff]
  have h : {x : V | ¬ x≠0}={0} := by ext x; simp
  rw [h]
  unfold unitBallProbability
  rw [Measure.smul_apply,Measure.restrict_apply (measurableSet_singleton (0:V))]
  have hz : volume ({0}∩ball (0:V) 1)=0 := measure_mono_null inter_subset_left (measure_singleton 0)
  rw [hz,smul_eq_mul,mul_zero]

noncomputable def poissonMass (y₀ : UnitSphere V) (R : ℝ) (x : V) : ℝ :=
  ∫ y,poissonKernel R (R • (y:V)) x ∂(angularProbability y₀)

theorem poissonKernel_isometry (T : V ≃ₗᵢ[ℝ] V) (R : ℝ) (x y : V) :
    poissonKernel R (T y) (T x)=poissonKernel R y x := by
  unfold poissonKernel inverseRadiusPower
  rw [←T.map_sub,T.norm_map,ballCutoff_value,ballCutoff_value,sub_zero,sub_zero,T.norm_map]

theorem poissonKernel_joint_measurable (R : ℝ) (x : V) :
    Measurable (fun y : UnitSphere V=>poissonKernel R (R • (y:V)) x) := by
  unfold poissonKernel inverseRadiusPower
  simp only [zpow_neg,zpow_natCast]
  have h : Measurable (fun y : UnitSphere V=>‖x-R • (y:V)‖) :=
    (measurable_const.sub (measurable_const.smul measurable_subtypeVal)).norm
  change Measurable (fun y : UnitSphere V=>R^((Module.finrank ℝ V:ℤ)-2)*(ballCutoff (0:V) R x * (‖x-R • (y:V)‖^(Module.finrank ℝ V))⁻¹))
  exact measurable_const.mul (measurable_const.mul (h.pow_const (Module.finrank ℝ V)).inv)

theorem poissonMass_isometry (y₀ : UnitSphere V) (T : V ≃ₗᵢ[ℝ] V) (R : ℝ) (x : V) :
    poissonMass y₀ R (T x)=poissonMass y₀ R x := by
  unfold poissonMass angularProbability
  rw [integral_map (angularDirection_measurable y₀).aemeasurable
      (poissonKernel_joint_measurable R (T x)).aestronglyMeasurable,
    integral_map (angularDirection_measurable y₀).aemeasurable
      (poissonKernel_joint_measurable R x).aestronglyMeasurable]
  let G := fun z : V=>poissonKernel R (R • (angularDirection y₀ z:V)) (T x)
  have he : (∫ z,G (T z) ∂(unitBallProbability V))=∫ z,G z ∂(unitBallProbability V) :=
    (unitBallProbability_isometry T).integral_comp T.toHomeomorph.measurableEmbedding G
  change (∫ z,G z ∂(unitBallProbability V))=_
  rw [←he]
  apply integral_congr_ae
  filter_upwards [unitBallProbability_ae_nonzero (V:=V)] with z hz
  have htz : T z≠0 := by intro hf; exact hz (T.injective (by simpa using hf))
  unfold G
  rw [angularDirection_nonzero y₀ htz,angularDirection_nonzero y₀ hz,T.norm_map]
  rw [←T.map_smul,←T.map_smul,poissonKernel_isometry]

end Brezis
