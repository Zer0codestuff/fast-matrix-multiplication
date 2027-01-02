import PoissonKernel
import LocalRepairEstimate

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {μ : Measure V} [IsAddHaarMeasure μ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem repairPotential_zero_outside (m : ℕ) (M R : ℝ) (hM : 0<M) (hR : 0<R)
    (x : V) (hx : R≤‖x‖) :
    scalePotential (m+1) R (RadialKernel.baseRepairPotential (V:=V) m M) x=0 := by
  have hh : 1≤‖R⁻¹ • x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),←div_eq_inv_mul]
    exact (le_div_iff₀ hR).mpr (by simpa using hx)
  have hz : RadialKernel.baseRepairPotential (V:=V) m M (R⁻¹ • x)=0 :=
    RadialKernel.profile_zero_after_support m
      (RadialKernel.repairSource m M (1/2) 1)
      (RadialKernel.repairSource_continuous m M (1/2) 1) 1 1 ‖R⁻¹ • x‖ le_rfl hh
      (RadialKernel.repairSource_zero_mass m M (1/2) 1 hM (by norm_num) zero_lt_one (by norm_num))
      (fun s hs=>RadialKernel.repairSource_zero_after m M (1/2) 1 s (by norm_num) zero_lt_one (by norm_num) hs)
  simp [scalePotential,hz]

theorem classical_laplacian_integral_symmetry (v : OrthonormalBasis ι ℝ V)
    (F ψ : V→ℝ) (hF : ContDiff ℝ 2 F) (hψ : ContDiff ℝ 2 ψ)
    (hFs : HasCompactSupport F) (hψs : HasCompactSupport ψ) :
    (∫ y,F y*(Δ ψ) y ∂μ)=∫ y,(Δ F) y*ψ y ∂μ := by
  have hh := classical_weak_laplacian (μ:=μ) v F ψ hF (hψ.of_le (by norm_num)) hψs
  have hk := classical_weak_laplacian (μ:=μ) v ψ F hψ (hF.of_le (by norm_num)) hFs
  have he : (∫ x,∑ j,fderiv ℝ F x (v j)*fderiv ℝ ψ x (v j) ∂μ)=
    ∫ x,∑ j,fderiv ℝ ψ x (v j)*fderiv ℝ F x (v j) ∂μ := by simp [mul_comm]
  rw [←he,hh] at hk
  have hcomm : (∫ x,(Δ ψ) x*F x ∂μ)=∫ x,F x*(Δ ψ) x ∂μ := by simp [mul_comm]
  rw [hcomm] at hk
  linarith

theorem harmonic_dyadic_mean (v : OrthonormalBasis ι ℝ V)
    (m : ℕ) (hm : Module.finrank ℝ V=m+1)
    (F : V→ℝ) (hF : ContDiff ℝ 2 F) (hFs : HasCompactSupport F)
    (x : V) (R : ℝ) (hR : 0<R)
    (hΔ : ∀ y∈closedBall x R,(Δ F) y=0) :
    scalarConvolution (μ:=μ) F (mollifier (m+1) (RadialKernel.spatialBumpMass μ) (R/2)) x=
    scalarConvolution (μ:=μ) F (mollifier (m+1) (RadialKernel.spatialBumpMass μ) R) x := by
  let M := RadialKernel.spatialBumpMass μ
  have hM : 0<M := RadialKernel.spatialBumpMass_pos
  let ψR := scalePotential (m+1) R (RadialKernel.baseRepairPotential (V:=V) m M)
  let ψ := fun y : V=>ψR (y-x)
  have hh := RadialKernel.dyadicRepairPotential_actual (V:=V) m M R hM hR hm
  have hψ : ContDiff ℝ 2 ψ := hh.1.comp (contDiff_id.sub contDiff_const)
  have hψs : HasCompactSupport ψ := by
    have he : ψ=ψR ∘ Homeomorph.addRight (-x) := by funext y; simp [ψ,sub_eq_add_neg]
    rw [he]
    exact hh.2.1.comp_homeomorph _
  have hψΔ : ∀ y,(Δ ψ) y=RadialKernel.scaledBump (m+1) M (R/2) ‖y-x‖-
    RadialKernel.scaledBump (m+1) M R ‖y-x‖ := by
    intro y
    have he : ψ=fun z=>ψR (z+-x) := by funext z; simp [ψ,sub_eq_add_neg]
    rw [he,InnerProductSpace.laplacian_comp_add_const,show y+-x=y-x by abel]
    exact hh.2.2 _
  have hzero : (∫ y,F y*(Δ ψ) y ∂μ)=0 := by
    rw [classical_laplacian_integral_symmetry v F ψ hF hψ hFs hψs]
    have he : ∀ y,(Δ F) y*ψ y=0 := by
      intro y
      by_cases hy : y∈closedBall x R
      · rw [hΔ y hy,zero_mul]
      · have hb : R≤‖y-x‖ := le_of_lt (by simpa [mem_closedBall,dist_eq_norm,not_le] using hy)
        rw [show ψ y=0 from repairPotential_zero_outside m M R hM hR (y-x) hb,mul_zero]
    simp_rw [he]
    simp
  have hI : ∀ T>0,Integrable (fun y=>F y*mollifier (m+1) M T (x-y)) μ := by
    intro T hT
    exact (hF.continuous.mul ((mollifier_continuous (V:=V) (m+1) M T).comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hFs.mul_right
  apply sub_eq_zero.mp
  unfold scalarConvolution
  rw [←integral_sub (hI (R/2) (by positivity)) (hI R hR)]
  have he : (fun y=>F y*mollifier (m+1) M (R/2) (x-y)-F y*mollifier (m+1) M R (x-y))=
      fun y=>F y*(Δ ψ) y := by
    funext y
    rw [hψΔ]
    simp only [mollifier,norm_sub_rev x y,mul_sub]
  rw [he,hzero]

/-- Every actual classical harmonic field equals its normalized compact
    radial mollification on the interior buffer. This uses exactly the
    earlier compact dyadic potentials and ordinary integration by parts. -/
theorem harmonic_compact_mollifier_mean (v : OrthonormalBasis ι ℝ V)
    (m : ℕ) (hm : Module.finrank ℝ V=m+1)
    (F : V→ℝ) (hF : ContDiff ℝ 2 F) (hFs : HasCompactSupport F)
    (x : V) (R : ℝ) (hR : 0<R)
    (hΔ : ∀ y∈closedBall x R,(Δ F) y=0) :
    scalarConvolution (μ:=μ) F
      (mollifier (m+1) (RadialKernel.spatialBumpMass μ) R) x=F x := by
  let A := fun j : ℕ=>scalarConvolution (μ:=μ) F
    (mollifier (m+1) (RadialKernel.spatialBumpMass μ) (R*(1/2)^j)) x
  have hstep : ∀ j,A (j+1)=A j := by
    intro j
    have hr : 0<R*(1/2:ℝ)^j := by positivity
    have hRr : R*(1/2:ℝ)^j≤R := by
      have hh := pow_le_one₀ (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1) (n:=j)
      simpa using mul_le_mul_of_nonneg_left hh hR.le
    have hh := harmonic_dyadic_mean (μ:=μ) v m hm F hF hFs x (R*(1/2)^j) hr
      (fun y hy=>hΔ y (closedBall_subset_closedBall hRr hy))
    unfold A
    rw [show R*(1/2:ℝ)^(j+1)=R*(1/2)^j/2 by rw [pow_succ]; ring]
    exact hh
  have hall : ∀ j,A j=A 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => exact (hstep j).trans ih
  have hlim : Tendsto A atTop (𝓝 (F x)) := by
    unfold A
    rw [←hm]
    exact dyadic_mollifier_tendsto F hF.continuous R hR x
  have hlim' : Tendsto A atTop (𝓝 (A 0)) := by
    exact tendsto_const_nhds.congr (fun n=>(hall n).symm)
  have hh := tendsto_nhds_unique hlim' hlim
  simpa [A] using hh

end Brezis
