import MollifierDerivative
import Mathlib.MeasureTheory.Function.L2Space

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {μ : Measure V} [IsAddHaarMeasure μ]

theorem real_integral_cauchy_sq {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (F G : X→ℝ) (hF : AEStronglyMeasurable F ν) (hG : AEStronglyMeasurable G ν)
    (hFi : Integrable (fun x=>(F x)^2) ν) (hGi : Integrable (fun x=>(G x)^2) ν) :
    (∫ x,F x*G x ∂ν)^2 ≤ (∫ x,(F x)^2 ∂ν)*(∫ x,(G x)^2 ∂ν) := by
  have hf := (memLp_two_iff_integrable_sq hF).2 hFi
  have hg := (memLp_two_iff_integrable_sq hG).2 hGi
  have hp : (2:ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have h := integral_mul_norm_le_Lp_mul_Lq (μ:=ν) hp
    (by simpa using hf) (by simpa using hg)
  have he : (fun x=>‖F x‖ ^ (2:ℝ))=fun x=>(F x)^2 := by
    funext x
    rw [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast,Real.norm_eq_abs,sq_abs]
  have he' : (fun x=>‖G x‖ ^ (2:ℝ))=fun x=>(G x)^2 := by
    funext x
    rw [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast,Real.norm_eq_abs,sq_abs]
  rw [he,he',←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at h
  have hh := norm_integral_le_integral_norm (μ:=ν) (fun x=>F x*G x)
  simp_rw [Real.norm_eq_abs,abs_mul] at hh
  have h' : |∫ x,F x*G x ∂ν|≤
      Real.sqrt (∫ x,(F x)^2 ∂ν)*Real.sqrt (∫ x,(G x)^2 ∂ν) := by
    exact hh.trans (by simpa only [Real.norm_eq_abs] using h)
  have hn : 0≤Real.sqrt (∫ x,(F x)^2 ∂ν)*Real.sqrt (∫ x,(G x)^2 ∂ν) := by positivity
  have hs := (sq_le_sq₀ (abs_nonneg _) hn).mpr h'
  rw [sq_abs,mul_pow,Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _)),
    Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))] at hs
  exact hs

theorem mollifier_derivative_zero (N : ℕ) (M R : ℝ) (hR : 0<R) (x a : V)
    (hx : R<‖x‖) : fderiv ℝ (mollifier N M R) x a=0 := by
  have hloc : mollifier (V:=V) N M R =ᶠ[𝓝 x] fun _=>0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds hx)] with y hy
    exact RadialKernel.scaledBump_zero N M R ‖y‖ hR hy.le
  rw [hloc.fderiv_eq]
  simp

/-- Actual interior directional gradient estimate for a centered
    normalized compact mollification. The energy is the literal integral
    on the radius-R ball about x. No derivative of the field is needed. -/
theorem mollifier_directional_bound (F : V→ℝ) (hF : Continuous F)
    (hFs : HasCompactSupport F) (R : ℝ) (hR : 0<R) (x a : V) (b : ℝ) :
    (fderiv ℝ (scalarConvolution (μ:=μ) F
      (mollifier (Module.finrank ℝ V) (RadialKernel.spatialBumpMass μ) R)) x a)^2≤
    (∫ y in closedBall x R,(F y-b)^2 ∂μ)*
      ((RadialKernel.spatialBumpMass μ)^2*R^(Module.finrank ℝ V+2))⁻¹*
      (∫ y,(fderiv ℝ RadialKernel.spatialBaseBump y a)^2 ∂μ) := by
  let M := RadialKernel.spatialBumpMass μ
  let N := Module.finrank ℝ V
  let K := mollifier (V:=V) N M R
  let g := fun y : V=>fderiv ℝ K (x-y) a
  let D := closedBall x R
  have hK : ContDiff ℝ 1 K := (mollifier_C2 N M R hR).of_le (by norm_num)
  have hKs : HasCompactSupport K := mollifier_compact N M R hR
  have hgc : Continuous g := (continuous_directional_deriv K a hK).comp (continuous_const.sub continuous_id)
  have hgs : HasCompactSupport g := by
    let H : V ≃ₜ V := (Homeomorph.neg V).trans (Homeomorph.addLeft x)
    have he : g=(fun y=>fderiv ℝ K y a) ∘ H := by funext y; simp [g,H,sub_eq_add_neg]
    rw [he]
    exact (hKs.fderiv_apply ℝ a).comp_homeomorph H
  have hgzero : ∀ y∉D,g y=0 := by
    intro y hy
    have hh : R<‖x-y‖ := by
      have hh : ¬dist y x≤R := hy
      rw [dist_comm,dist_eq_norm] at hh
      exact lt_of_not_ge hh
    exact mollifier_derivative_zero N M R hR (x-y) a hh
  have he : fderiv ℝ (scalarConvolution (μ:=μ) F K) x a=
      ∫ y in D,(F y-b)*g y ∂μ := by
    rw [scalarConvolution_deriv_centered F K hF hFs hK hKs]
    change (∫ y,(F y-b)*g y ∂μ)=_
    rw [←integral_indicator isClosed_closedBall.measurableSet]
    apply integral_congr_ae
    filter_upwards with y
    change (F y-b)*g y=D.indicator (fun y=>(F y-b)*g y) y
    by_cases hy : y∈D
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy,hgzero y hy,mul_zero]
  have hFi : IntegrableOn (fun y=>(F y-b)^2) D μ :=
    ((hF.sub continuous_const).pow 2).continuousOn.integrableOn_compact (isCompact_closedBall x R)
  have hGi : Integrable (fun y=>(g y)^2) μ :=
    (hgc.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using hgs.mul_right)
  have h := real_integral_cauchy_sq (μ.restrict D) (fun y=>F y-b) g
    (hF.sub continuous_const).aestronglyMeasurable hgc.aestronglyMeasurable hFi hGi.integrableOn
  have hGbound : (∫ y in D,(g y)^2 ∂μ)≤∫ y,(g y)^2 ∂μ :=
    setIntegral_le_integral hGi (Filter.Eventually.of_forall (fun _=>sq_nonneg _))
  have hGval : (∫ y,(g y)^2 ∂μ)=
      (M^2*R^(N+2))⁻¹*(∫ y,(fderiv ℝ RadialKernel.spatialBaseBump y a)^2 ∂μ) := by
    have hh := integral_neg_eq_self (μ:=μ) (fun y=>(fderiv ℝ K (x+y) a)^2)
    have ha := integral_add_left_eq_self (μ:=μ) (fun y=>(fderiv ℝ K y a)^2) x
    unfold g
    rw [show (fun y=>(fderiv ℝ K (x-y) a)^2)=(fun y=>(fderiv ℝ K (x+-y) a)^2) by simp only [sub_eq_add_neg],hh,ha]
    exact mollifier_fderiv_L2 M R RadialKernel.spatialBumpMass_pos hR a
  change (fderiv ℝ (scalarConvolution (μ:=μ) F K) x a)^2≤_
  rw [he]
  refine h.trans ?_
  have hnon : 0≤(∫ y in D,(F y-b)^2 ∂μ) := integral_nonneg (fun _=>sq_nonneg _)
  have hh := mul_le_mul_of_nonneg_left hGbound hnon
  rw [hGval,←mul_assoc] at hh
  exact hh

end Brezis
