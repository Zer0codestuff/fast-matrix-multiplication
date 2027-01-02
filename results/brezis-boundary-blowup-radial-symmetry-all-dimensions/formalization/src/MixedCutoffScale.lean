import MixedActualEnergy

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ballTrim_fderiv (r : ℝ) (x₀ x a : V) :
    fderiv ℝ (ballTrim r x₀) x a=
      r⁻¹*fderiv ℝ RadialKernel.spatialBaseBump (r⁻¹ • (x-x₀)) a := by
  let L : V→L[ℝ] V := r⁻¹ • ContinuousLinearMap.id ℝ V
  have hL : HasFDerivAt (fun z=>r⁻¹ • (z-x₀)) L x := by
    have hh := ((hasFDerivAt_id (𝕜:=ℝ) x).sub_const x₀).const_smul r⁻¹
    exact hh
  have hh := ((RadialKernel.spatialBaseBump_contDiff.differentiable (by norm_num)
    (r⁻¹ • (x-x₀))).hasFDerivAt).comp x hL
  have he : fderiv ℝ (ballTrim r x₀) x=
      (fderiv ℝ RadialKernel.spatialBaseBump (r⁻¹ • (x-x₀))).comp L := hh.fderiv
  rw [he]
  change fderiv ℝ RadialKernel.spatialBaseBump (r⁻¹ • (x-x₀)) (r⁻¹ • a)=_
  rw [map_smul,smul_eq_mul]

theorem ballTrim_fderiv_zero_outside (r : ℝ) (hr : 0<r) (x₀ x a : V)
    (hx : x∉closedBall x₀ r) : fderiv ℝ (ballTrim r x₀) x a=0 := by
  have hd : r<dist x x₀ := lt_of_not_ge hx
  have he : ballTrim r x₀=ᶠ[𝓝 x] fun _=>0 := by
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually (Ioi_mem_nhds hd)] with y hy
    exact ballTrim_zero r hr x₀ y (by simpa [dist_eq_norm] using hy.le)
  rw [he.fderiv_eq]
  simp

/-- Literal cutoff derivative scaling with a constant depending only on
    the fixed smooth bump and the finite orthonormal directions. -/
theorem ballTrim_cutoff_scale (v : ι→V) :
    ∃ K : ℝ,0<K ∧ ∀ (r : ℝ),0<r→∀ (x₀ x : V),
      cutoffDerivativeSum (ballTrim r x₀) v x≤K/r := by
  let H := cutoffDerivativeSum (RadialKernel.spatialBaseBump (V:=V)) v
  have hH : Continuous H := cutoffDerivativeSum_continuous _ v
    (RadialKernel.spatialBaseBump_contDiff.of_le (by norm_num))
  have hs : HasCompactSupport H := cutoffDerivativeSum_compact _ v RadialKernel.spatialBaseBump_compact
  obtain ⟨B,hB⟩ := hs.isCompact.bddAbove_image hH.continuousOn
  let K := max B 1
  have hK : 0<K := lt_of_lt_of_le one_pos (le_max_right B 1)
  have hbound : ∀ x,H x≤K := by
    intro x
    by_cases hx : x∈tsupport H
    · exact (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · have hzero : H x=0:= Function.notMem_support.mp (fun h=>hx (subset_tsupport _ h))
      rw [hzero]
      exact hK.le
  refine ⟨K,hK,?_⟩
  intro r hr x₀ x
  unfold cutoffDerivativeSum
  simp_rw [ballTrim_fderiv,abs_mul,abs_of_nonneg (inv_nonneg.mpr hr.le),←Finset.mul_sum]
  change r⁻¹*H (r⁻¹ • (x-x₀))≤K/r
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hbound _) (inv_nonneg.mpr hr.le)

theorem ballTrim_mul_C1 (r R : ℝ) (hr : 0<r) (hrR : r<R) (x₀ : V) (f : V→ℝ)
    (hf : ∀ x∈closedBall x₀ R,ContDiffAt ℝ 1 f x) :
    ContDiff ℝ 1 (fun x=>ballTrim r x₀ x*f x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x∈ball x₀ R
  · exact ((ballTrim_C2 r x₀).of_le (by norm_num)).contDiffAt.mul (hf x (ball_subset_closedBall hx))
  · have hh : r<dist x x₀ := hrR.trans_le (le_of_not_gt (show ¬dist x x₀<R from hx))
    have he : (fun y=>ballTrim r x₀ y*f y)=ᶠ[𝓝 x] fun _=>0 := by
      filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually (Ioi_mem_nhds hh)] with y hy
      simp [ballTrim_zero r hr x₀ y (by simpa [dist_eq_norm] using hy.le)]
    exact contDiffAt_const.congr_of_eventuallyEq he

end Brezis
