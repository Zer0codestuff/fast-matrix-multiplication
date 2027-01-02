import SpatialRadialKernel
import TargetWeights
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open Filter Set MeasureTheory Measure Metric intervalIntegral
open scoped Topology InnerProductSpace Laplacian Interval
namespace Brezis.RadialKernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {μ : Measure V} [IsAddHaarMeasure μ]

/-- Fixed actual analytic radial bump: one near the center, zero beyond
    unit radius. Its dilations share both scalar radial cumulative mass
    and normalized spatial Haar mass. -/
noncomputable def baseBump (s : ℝ) : ℝ := 1-targetSwitch (1/2) 1 s

theorem baseBump_nonneg (s : ℝ) : 0≤baseBump s :=
  sub_nonneg.mpr (targetSwitch_range (1/2) 1 s).2

theorem baseBump_one (s : ℝ) (hs : s≤1/2) : baseBump s=1 := by
  unfold baseBump
  rw [targetSwitch_zero (1/2) 1 s (by norm_num) hs,sub_zero]

theorem baseBump_zero (s : ℝ) (hs : 1≤s) : baseBump s=0 := by
  unfold baseBump
  rw [targetSwitch_one (1/2) 1 s (by norm_num) hs,sub_self]

theorem baseBump_smooth : ContDiff ℝ 2 baseBump := by
  unfold baseBump targetSwitch
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem baseBump_continuous : Continuous baseBump := baseBump_smooth.continuous

noncomputable def spatialBaseBump (x : V) : ℝ := baseBump ‖x‖

theorem spatialBaseBump_contDiff : ContDiff ℝ 2 (spatialBaseBump (V:=V)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x=0
  · subst hx
    have he : spatialBaseBump (V:=V) =ᶠ[𝓝 0] fun _=>1 := by
      have hh : ∀ᶠ y : V in 𝓝 0, ‖y‖<1/2 := continuous_norm.continuousAt.eventually
        (Iio_mem_nhds (by norm_num))
      filter_upwards [hh] with y hy
      exact baseBump_one _ hy.le
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact baseBump_smooth.contDiffAt.comp x (contDiffAt_norm ℝ hx)

theorem spatialBaseBump_compact : HasCompactSupport (spatialBaseBump (V:=V)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:V) 1)
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra hn
  exact hx (baseBump_zero _ (le_of_not_ge hn))

noncomputable def spatialBumpMass (μ : Measure V) : ℝ := ∫ x, spatialBaseBump x ∂μ

theorem spatialBumpMass_pos : 0<spatialBumpMass μ := by
  unfold spatialBumpMass
  apply (integral_pos_iff_support_of_nonneg (fun x => baseBump_nonneg ‖x‖)
    (spatialBaseBump_contDiff.continuous.integrable_of_hasCompactSupport spatialBaseBump_compact)).mpr
  apply lt_of_lt_of_le (measure_ball_pos μ (0:V) (by norm_num : (0:ℝ)<1/2))
  apply measure_mono
  intro x hx
  have hh : ‖x‖<1/2 := by simpa [mem_ball,dist_zero_right] using hx
  rw [Function.mem_support]
  change baseBump ‖x‖≠0
  rw [baseBump_one _ hh.le]
  norm_num

noncomputable def scaledBump (N : ℕ) (M R s : ℝ) : ℝ :=
  (M*R^N)⁻¹*baseBump (s/R)

theorem scaledBump_continuous (N : ℕ) (M R : ℝ) : Continuous (scaledBump N M R) :=
  continuous_const.mul (baseBump_continuous.comp (continuous_id.div_const R))

theorem scaledBump_nonneg (N : ℕ) (M R s : ℝ) (hM : 0<M) (hR : 0<R) :
    0≤scaledBump N M R s := mul_nonneg (by positivity) (baseBump_nonneg _)

theorem scaledBump_zero (N : ℕ) (M R s : ℝ) (hR : 0<R) (hs : R≤s) :
    scaledBump N M R s=0 := by
  unfold scaledBump
  rw [baseBump_zero _ ((le_div_iff₀ hR).mpr (by simpa using hs)),mul_zero]

theorem scaledBump_center (N : ℕ) (M R s : ℝ) (hR : 0<R) (hs : s≤R/2) :
    scaledBump N M R s=(M*R^N)⁻¹ := by
  unfold scaledBump
  rw [baseBump_one _ ((div_le_iff₀ hR).mpr (by linarith)),mul_one]

/-- Exact ordinary substitution: all dilations have the same scalar
    radial cumulative mass, even without any polar-coordinate theorem. -/
theorem scaledBump_cumulative (m : ℕ) (M R : ℝ) (hM : 0<M) (hR : 0<R) :
    cumulative m (scaledBump (m+1) M R) R =
    M⁻¹*(∫ t in (0:ℝ)..1,t^m*baseBump t) := by
  let g : ℝ→ℝ := fun t=>t^m*baseBump t
  have hpoint : (fun t => t^m*scaledBump (m+1) M R t) =
      fun t=>((M*R^(m+1))⁻¹*R^m)*g (t/R) := by
    funext t
    unfold scaledBump g
    rw [div_pow]
    field_simp [hR.ne',hM.ne',pow_ne_zero _ hR.ne']
  unfold cumulative
  rw [hpoint,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div g hR.ne']
  simp only [zero_div,div_self hR.ne',smul_eq_mul]
  change ((M*R^(m+1))⁻¹*R^m)*(R*(∫ t in (0:ℝ)..1,g t))=M⁻¹*(∫ t in (0:ℝ)..1,g t)
  field_simp [hR.ne',hM.ne',pow_ne_zero _ hR.ne']
  rw [pow_succ]

/-- Independently, the actual spatial dilated bump is Haar-normalized
    using ordinary linear scaling, not polar integration. -/
theorem scaledBump_spatial_normalized (R : ℝ) (hR : 0<R) :
    ∫ x : V, scaledBump (Module.finrank ℝ V) (spatialBumpMass μ) R ‖x‖ ∂μ=1 := by
  let M := spatialBumpMass μ
  have hM : 0<M := spatialBumpMass_pos
  have hpoint : ∀ x : V, scaledBump (Module.finrank ℝ V) M R ‖x‖=
      (M*R^Module.finrank ℝ V)⁻¹*spatialBaseBump (R⁻¹ • x) := by
    intro x
    unfold scaledBump spatialBaseBump
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
    simp [div_eq_mul_inv,mul_comm]
  change (∫ x, scaledBump (Module.finrank ℝ V) M R ‖x‖ ∂μ)=_
  simp_rw [hpoint]
  rw [MeasureTheory.integral_const_mul,integral_comp_inv_smul μ spatialBaseBump R]
  change (M*R^Module.finrank ℝ V)⁻¹*(|R^Module.finrank ℝ V| *M)=_
  rw [abs_of_nonneg (pow_nonneg hR.le _)]
  field_simp [hM.ne',pow_ne_zero _ hR.ne']

/-- Difference of two spatially normalized scalar radial sources. -/
noncomputable def repairSource (m : ℕ) (M ε R : ℝ) : ℝ→ℝ :=
  fun s=>scaledBump (m+1) M ε s-scaledBump (m+1) M R s

theorem repairSource_continuous (m : ℕ) (M ε R : ℝ) :
    Continuous (repairSource m M ε R) :=
  (scaledBump_continuous _ _ _).sub (scaledBump_continuous _ _ _)

theorem repairSource_zero_after (m : ℕ) (M ε R s : ℝ) (hε : 0<ε) (hR : 0<R)
    (hεR : ε≤R) (hs : R≤s) : repairSource m M ε R s=0 := by
  simp [repairSource,scaledBump_zero _ M ε s hε (hεR.trans hs),scaledBump_zero _ M R s hR hs]

theorem repairSource_center (m : ℕ) (M ε R s : ℝ) (hε : 0<ε) (hR : 0<R)
    (hεR : ε≤R) (hs : s≤ε/2) :
    repairSource m M ε R s=(M*ε^(m+1))⁻¹-(M*R^(m+1))⁻¹ := by
  simp [repairSource,scaledBump_center _ M ε s hε hs,
    scaledBump_center _ M R s hR (by linarith)]

theorem repairSource_zero_mass (m : ℕ) (M ε R : ℝ) (hM : 0<M)
    (hε : 0<ε) (hR : 0<R) (hεR : ε≤R) :
    cumulative m (repairSource m M ε R) R=0 := by
  have h1 : Continuous (fun t : ℝ=>t^m*scaledBump (m+1) M ε t) := (continuous_id.pow m).mul (scaledBump_continuous (m+1) M ε)
  have h2 : Continuous (fun t : ℝ=>t^m*scaledBump (m+1) M R t) := (continuous_id.pow m).mul (scaledBump_continuous (m+1) M R)
  have htail : (∫ t in ε..R,t^m*scaledBump (m+1) M ε t)=0 := by
    rw [show (∫ t in ε..R,t^m*scaledBump (m+1) M ε t)=(∫ _ in ε..R,(0:ℝ)) by
      apply integral_congr
      intro t ht
      rw [uIcc_of_le hεR] at ht
      change t^m*scaledBump (m+1) M ε t=0
      rw [scaledBump_zero _ _ _ _ hε ht.1,mul_zero],intervalIntegral.integral_zero]
  have hadd := integral_add_adjacent_intervals (μ:=volume) (h1.intervalIntegrable 0 ε) (h1.intervalIntegrable ε R)
  change cumulative m (scaledBump (m+1) M ε) ε+
    (∫ t in ε..R,t^m*scaledBump (m+1) M ε t)=cumulative m (scaledBump (m+1) M ε) R at hadd
  rw [htail,add_zero] at hadd
  unfold repairSource cumulative
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  change cumulative m (scaledBump (m+1) M ε) R-cumulative m (scaledBump (m+1) M R) R=_
  rw [←hadd,scaledBump_cumulative m M ε hM hε,scaledBump_cumulative m M R hM hR,sub_self]

/-- Actual compact spatial Laplace-repair potential for two smooth
    normalized radial bumps, including the origin and outer boundary. -/
theorem repairPotential_actual (m : ℕ) (M ε R : ℝ) (hM : 0<M)
    (hε : 0<ε) (hR : 0<R) (hεR : ε≤R) (hm : Module.finrank ℝ V=m+1) :
    ContDiff ℝ 2 (spatialProfile (V:=V) m (repairSource m M ε R) R) ∧
    HasCompactSupport (spatialProfile (V:=V) m (repairSource m M ε R) R) ∧
    ∀ x : V, (Δ (spatialProfile (V:=V) m (repairSource m M ε R) R)) x=
      repairSource m M ε R ‖x‖ := by
  have hh := repairSource_continuous m M ε R
  let P := spatialProfile (V:=V) m (repairSource m M ε R) R
  have hlocal : ∀ x : V, ContDiffAt ℝ 2 P x ∧ (Δ P) x=repairSource m M ε R ‖x‖ := by
    intro x
    by_cases hx : x=0
    · subst hx
      simpa [P] using spatialProfile_laplacian_zero (V:=V) m (repairSource m M ε R) hh
        R (ε/2) ((M*ε^(m+1))⁻¹-(M*R^(m+1))⁻¹) hR (by positivity) hm
        (fun t ht=>repairSource_center m M ε R t hε hR hεR ht.2)
    · exact spatialProfile_laplacian_nonzero m (repairSource m M ε R) hh R hR hm x hx
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x => (hlocal x).1),?_,fun x => (hlocal x).2⟩
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:V) R)
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra hn
  exact hx (profile_zero_after_support m (repairSource m M ε R) hh R R ‖x‖ le_rfl (le_of_not_ge hn)
    (repairSource_zero_mass m M ε R hM hε hR hεR)
    (fun s hs=>repairSource_zero_after m M ε R s hε hR hεR hs))

end Brezis.RadialKernel
