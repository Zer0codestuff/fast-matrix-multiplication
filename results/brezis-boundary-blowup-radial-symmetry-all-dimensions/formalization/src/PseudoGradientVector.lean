import EuclideanCubeMeasure
import PseudoCompensated

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

noncomputable def radialPseudoVector (q : V) (f : ℝ) : V :=
  (Real.sqrt (‖q‖^2-2*f)/‖q‖) • q

noncomputable def pseudoVector (u : V→ℝ) (F : ℝ→ℝ) (x : V) : V :=
  radialPseudoVector (gradient u x) (F (u x))

theorem radialPseudoVector_norm (q : V) (f : ℝ) (hf : 0≤f) :
    ‖radialPseudoVector q f‖=Real.sqrt (‖q‖^2-2*f) := by
  by_cases hq : q=0
  · have hh : ‖q‖^2-2*f≤0 := by simp [hq,hf]
    rw [Real.sqrt_eq_zero_of_nonpos hh]
    simp [radialPseudoVector,hq]
  · have hp : 0<‖q‖ := norm_pos_iff.mpr hq
    unfold radialPseudoVector
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hp.le)]
    field_simp [hp.ne']

theorem radialPseudoVector_error (q : V) (f : ℝ) (hf : 0≤f) :
    ‖radialPseudoVector q f-q‖^2≤2*f := by
  let a := Real.sqrt (‖q‖^2-2*f)
  have han : 0≤a := Real.sqrt_nonneg _
  have haq : a≤‖q‖ := by
    have hh := Real.sqrt_le_sqrt (show ‖q‖^2-2*f≤‖q‖^2 by linarith)
    rwa [Real.sqrt_sq (norm_nonneg q)] at hh
  by_cases hz : q=0
  · simp [radialPseudoVector,hz,hf]
  have hq : 0<‖q‖ := norm_pos_iff.mpr hz
  have he : ‖radialPseudoVector q f-q‖=‖q‖-a := by
    change ‖(a/‖q‖) • q-q‖=_
    rw [show (a/‖q‖) • q-q=(a/‖q‖-1) • q by module,norm_smul,Real.norm_eq_abs,abs_of_nonpos (by
      have hh : a/‖q‖≤1 := (div_le_iff₀ hq).mpr (by simpa using haq)
      linarith : a/‖q‖-1≤0)]
    field_simp [hq.ne']
    ring
  rw [he]
  by_cases hpos : 0≤‖q‖^2-2*f
  · have hsq : a^2=‖q‖^2-2*f := Real.sq_sqrt hpos
    nlinarith [mul_nonneg han (sub_nonneg.mpr haq)]
  · have ha : a=0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hpos)
    rw [ha,sub_zero]
    linarith

theorem radialPseudoVector_bound (q : V) (f : ℝ) (hf : 0≤f) :
    ‖radialPseudoVector q f‖≤‖q‖ := by
  rw [radialPseudoVector_norm q f hf]
  have hh := Real.sqrt_le_sqrt (show ‖q‖^2-2*f≤‖q‖^2 by linarith)
  rwa [Real.sqrt_sq (norm_nonneg q)] at hh

theorem pseudoVector_continuousAt (u : V→ℝ) (F : ℝ→ℝ) (x : V)
    (hu : ContDiffAt ℝ 2 u x) (hF : ContinuousAt F (u x))
    (hFn : ∀ᶠ y in 𝓝 x,0≤F (u y)) :
    ContinuousAt (pseudoVector u F) x := by
  have hq : ContinuousAt (gradient u) x := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ V).symm.continuous.continuousAt.comp (hu.fderiv_right (m:=1) (by norm_num)).continuousAt
  have hf : ContinuousAt (F ∘ u) x := hF.comp hu.continuousAt
  by_cases hn : gradient u x=0
  · apply Metric.continuousAt_iff.mpr
    intro e he
    have hf' : 0≤F (u x) := hFn.self_of_nhds
    have hzero : pseudoVector u F x=0 := by simp [pseudoVector,radialPseudoVector,hn]
    have hev : ∀ᶠ y in 𝓝 x,dist (pseudoVector u F y) (pseudoVector u F x)<e := by
      filter_upwards [hFn,hq.eventually (Metric.ball_mem_nhds (gradient u x) he)] with y hy hgy
      rw [hzero,dist_zero_right]
      have h := radialPseudoVector_bound (gradient u y) (F (u y)) hy
      have hgy' : ‖gradient u y‖<e := by simpa [mem_ball,hn,dist_zero_right] using hgy
      exact h.trans_lt hgy'
    exact Metric.eventually_nhds_iff.mp hev
  · exact (((Real.continuous_sqrt.continuousAt.comp ((hq.norm.pow 2).sub (continuousAt_const.mul hf))).div
      hq.norm (norm_ne_zero_iff.mpr hn)).smul hq)

noncomputable def truncatedVector (c : ℝ) (z : V) : V :=
  targetSwitch c (2*c) ‖z‖ • z

theorem truncatedVector_norm (c : ℝ) (z : V) : ‖truncatedVector c z‖≤‖z‖ := by
  unfold truncatedVector
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (targetSwitch_range _ _ _).1]
  simpa using mul_le_mul_of_nonneg_right (targetSwitch_range c (2*c) ‖z‖).2 (norm_nonneg z)

theorem truncatedVector_identity (c : ℝ) (hc : 0<c) (z : V) (hz : 2*c≤‖z‖) :
    truncatedVector c z=z := by
  unfold truncatedVector
  rw [targetSwitch_one _ _ _ (by linarith) hz,one_smul]

theorem truncatedVector_relative (c : ℝ) (hc : 0<c) (m z : V) (hm : 4*c≤‖m‖) :
    ‖truncatedVector c z-m‖≤3*‖z-m‖ := by
  by_cases hz : 2*c≤‖z‖
  · rw [truncatedVector_identity c hc z hz]
    linarith [norm_nonneg (z-m)]
  · have h : ‖truncatedVector c z-m‖≤‖truncatedVector c z‖+‖m‖ := norm_sub_le _ _
    have h1 := truncatedVector_norm c z
    have h3 := norm_add_le (m-z) z
    rw [show (m-z)+z=m by abel,norm_sub_rev m z] at h3
    have hz' : ‖z‖<2*c := lt_of_not_ge hz
    linarith

end Brezis
