import ViscosityHarmonicApprox
import MollifierDerivative

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

noncomputable def ballTrim (r : ℝ) (x₀ : V) (x : V) : ℝ :=
  RadialKernel.spatialBaseBump (r⁻¹ • (x-x₀))

theorem ballTrim_C2 (r : ℝ) (x₀ : V) : ContDiff ℝ 2 (ballTrim r x₀) :=
  RadialKernel.spatialBaseBump_contDiff.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))

theorem ballTrim_zero (r : ℝ) (hr : 0<r) (x₀ x : V) (hx : r≤‖x-x₀‖) :
    ballTrim r x₀ x=0 := by
  unfold ballTrim RadialKernel.spatialBaseBump
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),←div_eq_inv_mul]
  exact RadialKernel.baseBump_zero _ ((le_div_iff₀ hr).mpr (by simpa using hx))

theorem ballTrim_one (r : ℝ) (hr : 0<r) (x₀ x : V) (hx : ‖x-x₀‖≤r/2) :
    ballTrim r x₀ x=1 := by
  unfold ballTrim RadialKernel.spatialBaseBump
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),←div_eq_inv_mul]
  exact RadialKernel.baseBump_one _ ((div_le_iff₀ hr).mpr (by linarith))

theorem ballTrim_bounds (r : ℝ) (x₀ x : V) : 0≤ballTrim r x₀ x ∧ ballTrim r x₀ x≤1 := by
  unfold ballTrim RadialKernel.spatialBaseBump RadialKernel.baseBump
  have h := targetSwitch_range (1/2) 1 ‖r⁻¹ • (x-x₀)‖
  constructor <;> linarith [h.1,h.2]

theorem ballTrim_mul_compact (r : ℝ) (hr : 0<r) (x₀ : V) (f : V→ℝ) :
    HasCompactSupport (fun x=>ballTrim r x₀ x*f x) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r)
  intro x hx
  rw [mem_closedBall,dist_eq_norm]
  by_contra hn
  exact hx (by simp [ballTrim_zero r hr x₀ x (le_of_not_ge hn)])

theorem ballTrim_mul_continuous (r R : ℝ) (hr : 0<r) (hrR : r<R) (x₀ : V) (f : V→ℝ)
    (hf : ContinuousOn f (closedBall x₀ R)) :
    Continuous (fun x=>ballTrim r x₀ x*f x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x∈ball x₀ R
  · exact (ballTrim_C2 r x₀).continuous.continuousAt.mul
      ((hf x (ball_subset_closedBall hx)).continuousAt (closedBall_mem_nhds_of_mem hx))
  · have hh : r<dist x x₀ := hrR.trans_le (le_of_not_gt (show ¬dist x x₀<R from hx))
    have he : (fun y=>ballTrim r x₀ y*f y)=ᶠ[𝓝 x] fun _=>0 := by
      filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually (Ioi_mem_nhds hh)] with y hy
      simp [ballTrim_zero r hr x₀ y (by simpa [dist_eq_norm] using hy.le)]
    exact continuousAt_const.congr_of_eventuallyEq he

theorem ballTrim_mul_C2 (r R : ℝ) (hr : 0<r) (hrR : r<R) (x₀ : V) (f : V→ℝ)
    (hf : ∀ x∈closedBall x₀ R,ContDiffAt ℝ 2 f x) :
    ContDiff ℝ 2 (fun x=>ballTrim r x₀ x*f x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x∈ball x₀ R
  · exact (ballTrim_C2 r x₀).contDiffAt.mul (hf x (ball_subset_closedBall hx))
  · have hh : r<dist x x₀ := hrR.trans_le (le_of_not_gt (show ¬dist x x₀<R from hx))
    have he : (fun y=>ballTrim r x₀ y*f y)=ᶠ[𝓝 x] fun _=>0 := by
      filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually (Ioi_mem_nhds hh)] with y hy
      simp [ballTrim_zero r hr x₀ y (by simpa [dist_eq_norm] using hy.le)]
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem ballTrim_mul_eq_near (r : ℝ) (hr : 0<r) (x₀ x : V) (f : V→ℝ)
    (hx : ‖x-x₀‖<r/2) : (fun y=>ballTrim r x₀ y*f y)=ᶠ[𝓝 x] f := by
  have hh : dist x x₀<r/2 := by simpa [dist_eq_norm] using hx
  filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually (Iio_mem_nhds hh)] with y hy
  rw [ballTrim_one r hr x₀ y (by simpa [dist_eq_norm] using hy.le),one_mul]

/-- Difference of two genuinely continuous fields bounded by ε on the
    mollifier support: their scalar normalized mollifications differ
    by at most ε. -/
theorem mollifier_difference_two (F G : V→ℝ) (hF : Continuous F) (hG : Continuous G)
    (r : ℝ) (hr : 0<r) (x : V) (ε : ℝ) (hε : 0≤ε)
    (hclose : ∀ y,‖x-y‖≤r→|F y-G y|≤ε) :
    |scalarConvolution (μ:=volume) F (mollifier (Module.finrank ℝ V) (RadialKernel.spatialBumpMass (volume : Measure V)) r) x-
      scalarConvolution (μ:=volume) G (mollifier (Module.finrank ℝ V) (RadialKernel.spatialBumpMass (volume : Measure V)) r) x|≤ε := by
  let K := mollifier (V:=V) (Module.finrank ℝ V) (RadialKernel.spatialBumpMass (volume : Measure V)) r
  let k := fun y : V=>K (x-y)
  have hc : Continuous k := (mollifier_continuous _ _ _).comp (continuous_const.sub continuous_id)
  have hs : HasCompactSupport k := by
    let H : V ≃ₜ V := (Homeomorph.neg V).trans (Homeomorph.addLeft x)
    have he : k=K ∘ H := by funext y; simp [k,H,sub_eq_add_neg]
    rw [he]
    exact (mollifier_compact _ _ _ hr).comp_homeomorph H
  have hki : Integrable k volume := hc.integrable_of_hasCompactSupport hs
  have hm : (∫ y,k y)=1 := mollifier_translate_mass r hr x
  have hkn : ∀ y,0≤k y := fun y=>RadialKernel.scaledBump_nonneg _ _ _ _ RadialKernel.spatialBumpMass_pos hr
  have hfi : Integrable (fun y=>F y*k y) volume := (hF.mul hc).integrable_of_hasCompactSupport hs.mul_left
  have hgi : Integrable (fun y=>G y*k y) volume := (hG.mul hc).integrable_of_hasCompactSupport hs.mul_left
  have he : scalarConvolution (μ:=volume) F K x-scalarConvolution (μ:=volume) G K x=∫ y,(F y-G y)*k y := by
    unfold scalarConvolution
    simp_rw [sub_mul]
    rw [integral_sub hfi hgi]
  change |scalarConvolution (μ:=volume) F K x-scalarConvolution (μ:=volume) G K x|≤ε
  rw [he]
  have hh := norm_integral_le_integral_norm (μ:=volume) (fun y=>(F y-G y)*k y)
  simp_rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hkn _)] at hh
  apply hh.trans
  have hi : Integrable (fun y=>|F y-G y| * k y) volume := ((hF.sub hG).abs.mul hc).integrable_of_hasCompactSupport hs.mul_left
  calc
    _ ≤ ∫ y,ε*k y := integral_mono hi (hki.const_mul ε) (fun y=>by
      by_cases hy : ‖x-y‖≤r
      · exact mul_le_mul_of_nonneg_right (hclose y hy) (hkn y)
      · have hk : k y=0 := RadialKernel.scaledBump_zero _ _ _ _ hr (le_of_not_ge hy)
        rw [hk,mul_zero,mul_zero])
    _ = _ := by rw [integral_const_mul,hm,mul_one]

end Brezis
