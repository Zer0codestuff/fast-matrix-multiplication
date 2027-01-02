import WeakViscosity

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Every actual locally C² scalar function admits a globally C² compact
    extension agreeing on a neighborhood of the point; no domain
    regularity is presumed. -/
theorem local_C2_compact_extension (f : V→ℝ) (x₀ : V) (hf : ContDiffAt ℝ 2 f x₀) :
    ∃ g : V→ℝ,ContDiff ℝ 2 g ∧ HasCompactSupport g ∧ g =ᶠ[𝓝 x₀] f := by
  obtain ⟨r,hr,hfball⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (by norm_num))
  let R := r/2
  have hR : 0<R := by dsimp [R]; positivity
  let k := fun x : V=>RadialKernel.spatialBaseBump (R⁻¹ • (x-x₀))
  let g := fun x=>k x*f x
  have hk : ContDiff ℝ 2 k := RadialKernel.spatialBaseBump_contDiff.comp
    (contDiff_const.smul (contDiff_id.sub contDiff_const))
  have hkzero : ∀ x,R≤‖x-x₀‖→k x=0 := by
    intro x hx
    unfold k RadialKernel.spatialBaseBump
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),←div_eq_inv_mul]
    exact RadialKernel.baseBump_zero _ ((le_div_iff₀ hR).mpr (by simpa using hx))
  have hkone : ∀ x,‖x-x₀‖≤R/2→k x=1 := by
    intro x hx
    unfold k RadialKernel.spatialBaseBump
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),←div_eq_inv_mul]
    exact RadialKernel.baseBump_one _ ((div_le_iff₀ hR).mpr (by linarith))
  refine ⟨g,?_,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : dist x x₀<r
    · exact hk.contDiffAt.mul (hfball hx)
    · have hRdist : R<dist x x₀ := (by dsimp [R]; linarith : R<r).trans_le (le_of_not_gt hx)
      have he : g =ᶠ[𝓝 x] fun _=>0 := by
        filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually (Ioi_mem_nhds hRdist)] with y hy
        have hh : R≤‖y-x₀‖ := by simpa [dist_eq_norm] using hy.le
        simp [g,hkzero y hh]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ R)
    intro x hx
    rw [mem_closedBall,dist_eq_norm]
    by_contra hn
    exact hx (by simp [g,hkzero x (le_of_not_ge hn)])
  · filter_upwards [Metric.ball_mem_nhds x₀ (show 0<R/2 by positivity)] with y hy
    have hh : ‖y-x₀‖≤R/2 := by simpa [dist_eq_norm] using (mem_ball.mp hy).le
    simp [g,hkone y hh]

/-- Same genuine compact extension at C¹ regularity, used to localize
    continuous first derivatives and the pseudo-gradient. -/
theorem local_C1_compact_extension (f : V→ℝ) (x₀ : V) (hf : ContDiffAt ℝ 1 f x₀) :
    ∃ g : V→ℝ,ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ g =ᶠ[𝓝 x₀] f := by
  obtain ⟨r,hr,hfball⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (by norm_num))
  let R := r/2
  have hR : 0<R := by dsimp [R]; positivity
  let k := fun x : V=>RadialKernel.spatialBaseBump (R⁻¹ • (x-x₀))
  let g := fun x=>k x*f x
  have hk : ContDiff ℝ 1 k := (RadialKernel.spatialBaseBump_contDiff.of_le (by norm_num)).comp
    (contDiff_const.smul (contDiff_id.sub contDiff_const))
  have hkzero : ∀ x,R≤‖x-x₀‖→k x=0 := by
    intro x hx
    unfold k RadialKernel.spatialBaseBump
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),←div_eq_inv_mul]
    exact RadialKernel.baseBump_zero _ ((le_div_iff₀ hR).mpr (by simpa using hx))
  have hkone : ∀ x,‖x-x₀‖≤R/2→k x=1 := by
    intro x hx
    unfold k RadialKernel.spatialBaseBump
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),←div_eq_inv_mul]
    exact RadialKernel.baseBump_one _ ((div_le_iff₀ hR).mpr (by linarith))
  refine ⟨g,?_,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : dist x x₀<r
    · exact hk.contDiffAt.mul (hfball hx)
    · have hRdist : R<dist x x₀ := (by dsimp [R]; linarith : R<r).trans_le (le_of_not_gt hx)
      have he : g =ᶠ[𝓝 x] fun _=>0 := by
        filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually (Ioi_mem_nhds hRdist)] with y hy
        have hh : R≤‖y-x₀‖ := by simpa [dist_eq_norm] using hy.le
        simp [g,hkzero y hh]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ R)
    intro x hx
    rw [mem_closedBall,dist_eq_norm]
    by_contra hn
    exact hx (by simp [g,hkzero x (le_of_not_ge hn)])
  · filter_upwards [Metric.ball_mem_nhds x₀ (show 0<R/2 by positivity)] with y hy
    have hh : ‖y-x₀‖≤R/2 := by simpa [dist_eq_norm] using (mem_ball.mp hy).le
    simp [g,hkone y hh]

end Brezis
