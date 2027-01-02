import LocalRepairEstimate
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {μ : Measure V} [IsAddHaarMeasure μ]

theorem mollifier_C2 (N : ℕ) (M R : ℝ) (hR : 0<R) :
    ContDiff ℝ 2 (mollifier (V:=V) N M R) := by
  have he : mollifier (V:=V) N M R=fun x=>(M*R^N)⁻¹*RadialKernel.spatialBaseBump (R⁻¹ • x) := by
    funext x
    unfold mollifier RadialKernel.scaledBump RadialKernel.spatialBaseBump
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
    simp [div_eq_inv_mul]
  rw [he]
  exact contDiff_const.mul (RadialKernel.spatialBaseBump_contDiff.comp (contDiff_const.smul contDiff_id))

theorem mollifier_fderiv_scale (N : ℕ) (M R : ℝ) (hR : 0<R) (x a : V) :
    fderiv ℝ (mollifier N M R) x a=
    (M*R^N*R)⁻¹*fderiv ℝ RadialKernel.spatialBaseBump (R⁻¹ • x) a := by
  let g : V → ℝ := fun x=>RadialKernel.spatialBaseBump (R⁻¹ • x)
  have he : mollifier (V:=V) N M R=fun x=>(M*R^N)⁻¹*g x := by
    funext x
    unfold mollifier RadialKernel.scaledBump g RadialKernel.spatialBaseBump
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
    simp [div_eq_inv_mul]
  have hg : DifferentiableAt ℝ g x :=
    (RadialKernel.spatialBaseBump_contDiff.comp (contDiff_const.smul contDiff_id)).differentiable (by norm_num) x
  have hh := hg.hasFDerivAt.const_smul (M*R^N)⁻¹
  rw [he,show fderiv ℝ (fun x=>(M*R^N)⁻¹*g x) x=(M*R^N)⁻¹ • fderiv ℝ g x from hh.fderiv]
  change (M*R^N)⁻¹*fderiv ℝ g x a=_
  have hd : fderiv ℝ g x a=R⁻¹*fderiv ℝ RadialKernel.spatialBaseBump (R⁻¹ • x) a :=
    fderiv_dilate _ _ _ _ (RadialKernel.spatialBaseBump_contDiff.differentiable (by norm_num) _)
  rw [hd]
  simp only [mul_inv]
  ring

theorem mollifier_fderiv_L2 (M R : ℝ) (hM : 0<M) (hR : 0<R) (a : V) :
    (∫ x,(fderiv ℝ (mollifier (Module.finrank ℝ V) M R) x a)^2 ∂μ)=
    (M^2*R^(Module.finrank ℝ V+2))⁻¹*
      (∫ x,(fderiv ℝ RadialKernel.spatialBaseBump x a)^2 ∂μ) := by
  simp_rw [mollifier_fderiv_scale _ M R hR,mul_pow]
  rw [integral_const_mul,integral_comp_inv_smul μ (fun x=> (fderiv ℝ (RadialKernel.spatialBaseBump (V:=V)) x a)^2) R]
  rw [abs_of_nonneg (pow_nonneg hR.le _),smul_eq_mul]
  rw [pow_add]
  field_simp [hM.ne',hR.ne',pow_ne_zero _ hR.ne']

theorem scalarConvolution_directional (F K : V→ℝ) (hF : Continuous F)
    (hFs : HasCompactSupport F) (hK : ContDiff ℝ 1 K) (hKs : HasCompactSupport K)
    (x a : V) :
    fderiv ℝ (scalarConvolution (μ:=μ) F K) x a =
      ∫ y,F y*fderiv ℝ K (x-y) a ∂μ := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have h := hKs.hasFDerivAt_convolution_right L
    (hF.integrable_of_hasCompactSupport (μ:=μ) hFs).locallyIntegrable hK x
  change HasFDerivAt (scalarConvolution (μ:=μ) F K)
    (∫ y,L.precompR V (F y) (fderiv ℝ K (x-y)) ∂μ) x at h
  rw [h.fderiv]
  have hi : Integrable (fun y=>L.precompR V (F y) (fderiv ℝ K (x-y))) μ := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (continuous_const.clm_apply hF).clm_apply ((hK.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id))
    · apply HasCompactSupport.of_support_subset_isCompact hFs
      intro y hy
      apply subset_tsupport
      by_contra hn
      have hh := Function.notMem_support.mp hn
      exact hy (by simp [hh])
  rw [ContinuousLinearMap.integral_apply hi]
  rfl

theorem directional_integral_zero (K : V→ℝ) (hK : ContDiff ℝ 1 K) (hKs : HasCompactSupport K)
    (a : V) : (∫ y,fderiv ℝ K y a ∂μ)=0 := by
  have h := ibp_C1_compact_first (μ:=μ) K (fun _=> (1:ℝ)) a hK contDiff_const hKs
  simpa using h

/-- Exact cancellation of an arbitrary constant in the derivative of
    a genuine compact scalar mollification. -/
theorem scalarConvolution_deriv_centered (F K : V→ℝ) (hF : Continuous F)
    (hFs : HasCompactSupport F) (hK : ContDiff ℝ 1 K) (hKs : HasCompactSupport K)
    (x a : V) (b : ℝ) :
    fderiv ℝ (scalarConvolution (μ:=μ) F K) x a =
      ∫ y,(F y-b)*fderiv ℝ K (x-y) a ∂μ := by
  rw [scalarConvolution_directional F K hF hFs hK hKs]
  let g := fun y : V=>fderiv ℝ K (x-y) a
  have hgc : Continuous g := (continuous_directional_deriv K a hK).comp (continuous_const.sub continuous_id)
  have hgs : HasCompactSupport g := by
    let H : V ≃ₜ V := (Homeomorph.neg V).trans (Homeomorph.addLeft x)
    have he : g=(fun y=>fderiv ℝ K y a) ∘ H := by funext y; simp [g,H,sub_eq_add_neg]
    rw [he]
    exact (hKs.fderiv_apply ℝ a).comp_homeomorph H
  have hgi : Integrable g μ := hgc.integrable_of_hasCompactSupport hgs
  have hzero : (∫ y,g y ∂μ)=0 := by
    unfold g
    have hh := integral_neg_eq_self (μ:=μ) (fun y=>fderiv ℝ K (x+y) a)
    change (∫ y,fderiv ℝ K (x-y) a ∂μ)=0
    rw [show (fun y=>fderiv ℝ K (x-y) a)=(fun y=>fderiv ℝ K (x+-y) a) by simp only [sub_eq_add_neg],hh,integral_add_left_eq_self (μ:=μ) (fun y=>fderiv ℝ K y a) x]
    exact directional_integral_zero K hK hKs a
  change (∫ y,F y*g y ∂μ)=∫ y,(F y-b)*g y ∂μ
  simp_rw [sub_mul]
  have hfg : Integrable (fun y=>F y*g y) μ := (hF.mul hgc).integrable_of_hasCompactSupport hgs.mul_left
  rw [integral_sub hfg (hgi.const_mul b),integral_const_mul,hzero,mul_zero,sub_zero]

end Brezis
