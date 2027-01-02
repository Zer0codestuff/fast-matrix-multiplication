import NormalizedRadialRepair
import WeakMinors

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {μ : Measure V} [IsAddHaarMeasure μ]

/-- Ordinary Laplacian homothety identity for a genuine C² scalar map. -/
theorem laplacian_dilate (ψ : V → ℝ) (t : ℝ) (hψ : ContDiff ℝ 2 ψ) (x : V) :
    (Δ (fun y=>ψ (t • y))) x=t^2*(Δ ψ) (t • x) := by
  let L : V →L[ℝ] V := t • ContinuousLinearMap.id ℝ V
  have hh : iteratedFDeriv ℝ 2 (ψ ∘ L) x =
      (iteratedFDeriv ℝ 2 ψ (L x)).compContinuousLinearMap (fun _=>L) :=
    L.iteratedFDeriv_comp_right hψ x (by norm_num)
  change (Δ (ψ ∘ L)) x=t^2*(Δ ψ) (L x)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [hh,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  let u := fun _ : Fin 2 => (stdOrthonormalBasis ℝ V) i
  have he : (fun j : Fin 2=>L (![stdOrthonormalBasis ℝ V i,stdOrthonormalBasis ℝ V i] j)) =
      fun j=>t • u j := by
    funext j
    fin_cases j <;> rfl
  rw [he,(iteratedFDeriv ℝ 2 ψ (L x)).map_smul_univ (fun _=>t) u]
  have hu : u= ![(stdOrthonormalBasis ℝ V) i,(stdOrthonormalBasis ℝ V) i] := by
    funext j
    fin_cases j <;> rfl
  rw [hu]
  simp [Fin.prod_const,smul_eq_mul]

theorem fderiv_dilate (ψ : V → ℝ) (t : ℝ) (x a : V)
    (hψ : DifferentiableAt ℝ ψ (t • x)) :
    fderiv ℝ (fun y=>ψ (t • y)) x a=t*fderiv ℝ ψ (t • x) a := by
  let L : V →L[ℝ] V := t • ContinuousLinearMap.id ℝ V
  have hh : HasFDerivAt (fun y=>ψ (t • y)) ((fderiv ℝ ψ (t • x)).comp L) x :=
    hψ.hasFDerivAt.comp x L.hasFDerivAt
  rw [hh.fderiv]
  change fderiv ℝ ψ (t • x) (t • a)=_
  simp

/-- A fixed-shape potential scaled by R²/R^N has directional-gradient L1
    norm exactly R times the base norm. This directly controls dyadic
    repair without any singular polar integral. -/
noncomputable def scalePotential (N : ℕ) (R : ℝ) (ψ : V → ℝ) (x : V) : ℝ :=
  (R^2/R^N)*ψ (R⁻¹ • x)

theorem scalePotential_contDiff (N : ℕ) (R : ℝ) (ψ : V → ℝ) (hψ : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 2 (scalePotential N R ψ) :=
  contDiff_const.mul (hψ.comp (contDiff_const.smul contDiff_id))

theorem scalePotential_fderiv (N : ℕ) (R : ℝ) (ψ : V → ℝ) (x a : V)
    (hψ : ContDiff ℝ 2 ψ) (hR : 0<R) :
    fderiv ℝ (scalePotential N R ψ) x a=
    (R/R^N)*fderiv ℝ ψ (R⁻¹ • x) a := by
  let g : V → ℝ := fun y=>ψ (R⁻¹ • y)
  have hg : DifferentiableAt ℝ g x :=
    (hψ.comp (contDiff_const.smul contDiff_id)).differentiable (by norm_num) x
  have hh := hg.hasFDerivAt.const_smul (R^2/R^N)
  have he : fderiv ℝ (scalePotential N R ψ) x=(R^2/R^N) • fderiv ℝ g x := hh.fderiv
  rw [he]
  change (R^2/R^N)*fderiv ℝ g x a=_
  have hd : fderiv ℝ g x a=R⁻¹*fderiv ℝ ψ (R⁻¹ • x) a :=
    fderiv_dilate ψ R⁻¹ x a (hψ.differentiable (by norm_num) _)
  rw [hd]
  field_simp [hR.ne',pow_ne_zero _ hR.ne']

theorem scalePotential_laplacian (N : ℕ) (R : ℝ) (ψ : V → ℝ) (x : V)
    (hψ : ContDiff ℝ 2 ψ) (hR : 0<R) :
    (Δ (scalePotential N R ψ)) x=(R^N)⁻¹*(Δ ψ) (R⁻¹ • x) := by
  let g : V → ℝ := fun y=>ψ (R⁻¹ • y)
  have hg : ContDiffAt ℝ 2 g x :=
    (hψ.comp (contDiff_const.smul contDiff_id)).contDiffAt
  change (Δ ((R^2/R^N) • g)) x=_
  rw [InnerProductSpace.laplacian_smul _ hg]
  have hd : (Δ g) x=(R⁻¹)^2*(Δ ψ) (R⁻¹ • x) := laplacian_dilate ψ R⁻¹ hψ x
  rw [hd,smul_eq_mul]
  field_simp [hR.ne',pow_ne_zero _ hR.ne']

theorem scalePotential_deriv_L1 (R : ℝ) (ψ : V → ℝ) (a : V)
    (hψ : ContDiff ℝ 2 ψ) (hR : 0<R) :
    (∫ x, |fderiv ℝ (scalePotential (Module.finrank ℝ V) R ψ) x a| ∂μ)=
    R*(∫ x, |fderiv ℝ ψ x a| ∂μ) := by
  simp_rw [scalePotential_fderiv (Module.finrank ℝ V) R ψ _ a hψ hR,abs_mul,
    abs_of_nonneg (by positivity : 0≤R/R^Module.finrank ℝ V)]
  rw [integral_const_mul,integral_comp_inv_smul μ (fun x => |fderiv ℝ ψ x a|) R]
  rw [abs_of_nonneg (pow_nonneg hR.le _),smul_eq_mul]
  field_simp [pow_ne_zero _ hR.ne']

namespace RadialKernel

/-- Fixed unit repair potential, source = normalized half-scale bump minus
    normalized unit-scale bump. -/
noncomputable def baseRepairPotential (m : ℕ) (M : ℝ) (x : V) : ℝ :=
  spatialProfile m (repairSource m M (1/2) 1) 1 x

/-- The actual smooth compact repair potential at any scale, producing
    the exact adjacent dyadic difference of actual normalized sources. -/
theorem dyadicRepairPotential_actual (m : ℕ) (M R : ℝ) (hM : 0<M) (hR : 0<R)
    (hm : Module.finrank ℝ V=m+1) :
    let ψ := baseRepairPotential (V:=V) m M
    let ψR := scalePotential (m+1) R ψ
    ContDiff ℝ 2 ψR ∧ HasCompactSupport ψR ∧
    ∀ x : V, (Δ ψR) x=
      scaledBump (m+1) M (R/2) ‖x‖-scaledBump (m+1) M R ‖x‖ := by
  let ψ := baseRepairPotential (V:=V) m M
  let ψR := scalePotential (m+1) R ψ
  have hb := repairPotential_actual (V:=V) m M (1/2) 1 hM (by norm_num)
    zero_lt_one (by norm_num) hm
  have hb1 : ContDiff ℝ 2 ψ := hb.1
  have hzero : ∀ x : V, 1≤‖x‖ → ψ x=0 := by
    intro x hx
    exact profile_zero_after_support m (repairSource m M (1/2) 1)
      (repairSource_continuous m M (1/2) 1) 1 1 ‖x‖ le_rfl hx
      (repairSource_zero_mass m M (1/2) 1 hM (by norm_num) zero_lt_one (by norm_num))
      (fun s hs=>repairSource_zero_after m M (1/2) 1 s (by norm_num) zero_lt_one (by norm_num) hs)
  have hcomp : HasCompactSupport ψR := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:V) R)
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    by_contra hn
    have hh : 1≤‖R⁻¹ • x‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),←div_eq_inv_mul]
      exact (le_div_iff₀ hR).mpr (by simpa using (le_of_not_ge hn))
    exact hx (by simp [ψR,scalePotential,hzero _ hh])
  refine ⟨scalePotential_contDiff _ _ _ hb1,hcomp,?_⟩
  intro x
  have hΔ : (Δ ψ) (R⁻¹ • x)=repairSource m M (1/2) 1 ‖R⁻¹ • x‖ := hb.2.2 _
  change (Δ (scalePotential (m+1) R ψ)) x=_
  rw [scalePotential_laplacian _ R ψ x hb1 hR,hΔ]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
  have scale (r : ℝ) (hr : 0<r) :
      (R^(m+1))⁻¹*scaledBump (m+1) M r (R⁻¹*‖x‖)=scaledBump (m+1) M (R*r) ‖x‖ := by
    unfold scaledBump
    have he : R⁻¹*‖x‖/r=‖x‖/(R*r) := by field_simp [hR.ne',hr.ne']
    rw [he,mul_pow]
    field_simp [hM.ne',pow_ne_zero _ hr.ne',pow_ne_zero _ hR.ne']
  unfold repairSource
  rw [mul_sub,scale (1/2) (by norm_num),scale 1 zero_lt_one]
  simp [div_eq_mul_inv]

end RadialKernel

end Brezis
