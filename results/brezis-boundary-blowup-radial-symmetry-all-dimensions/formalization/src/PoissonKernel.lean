import LaplacianProduct
import Mathlib.Analysis.Calculus.Deriv.ZPow

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem fderiv_radius (x : V) (hx : x≠0) :
    fderiv ℝ (norm : V→ℝ) x=(‖x‖⁻¹) • innerSL ℝ x := by
  have hp := norm_pos_iff.mpr hx
  have heq : (norm : V→ℝ)=fun y=>Real.sqrt (‖y‖^2) := by
    funext y
    rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg y)]
  have hh := ((contDiff_norm_sq (𝕜:=ℝ) (E:=V) (n:=1)).differentiable (by norm_num) x).hasFDerivAt.sqrt
    (pow_ne_zero _ hp.ne')
  rw [heq,hh.fderiv,fderiv_norm_sq_apply]
  have hm : Real.sqrt (‖x‖^2)=‖x‖ := by rw [Real.sqrt_sq_eq_abs,abs_of_nonneg hp.le]
  ext a
  change ((1/(2*Real.sqrt (‖x‖^2))) • (2 • innerSL ℝ x)) a =
    ((Real.sqrt (‖x‖^2))⁻¹ • innerSL ℝ x) a
  rw [hm]
  simp [two_smul]
  field_simp [hp.ne']
  ring

noncomputable def inverseRadiusPower (N : ℕ) (x : V) : ℝ :=
  ‖x‖ ^ (-(N:ℤ))

theorem inverseRadiusPower_C2 (N : ℕ) (x : V) (hx : x≠0) :
    ContDiffAt ℝ 2 (inverseRadiusPower N) x := by
  have hp := norm_pos_iff.mpr hx
  have h : inverseRadiusPower (V:=V) N=fun y=>(‖y‖^N)⁻¹ := by funext y; simp [inverseRadiusPower,zpow_neg]
  rw [h]
  exact ((contDiffAt_norm ℝ hx).pow N).inv (pow_ne_zero _ hp.ne')

theorem inverseRadiusPower_fderiv (N : ℕ) (x a : V) (hx : x≠0) :
    fderiv ℝ (inverseRadiusPower N) x a=
    -(N:ℝ)*(‖x‖ ^ (-(N:ℤ)-2))*⟪x,a⟫_ℝ := by
  have hp := norm_pos_iff.mpr hx
  have hh := (hasDerivAt_zpow (-(N:ℤ)) ‖x‖ (Or.inl hp.ne')).comp_hasFDerivAt x
    ((contDiffAt_norm ℝ hx (n:=1)).differentiableAt (by norm_num)).hasFDerivAt
  have he : fderiv ℝ (inverseRadiusPower N) x=
    (((-(N:ℤ)):ℝ)*‖x‖^(-(N:ℤ)-1)) • fderiv ℝ (norm : V→ℝ) x := hh.fderiv
  rw [he,fderiv_radius x hx]
  change ((-(N:ℤ)):ℝ)*‖x‖^(-(N:ℤ)-1)*(‖x‖⁻¹*⟪x,a⟫_ℝ)=_
  rw [zpow_sub₀ hp.ne' _ (2:ℤ),zpow_sub₀ hp.ne' _ (1:ℤ)]
  simp only [Int.cast_neg,Int.cast_natCast,zpow_ofNat,zpow_one]
  field_simp [hp.ne']

theorem inverseRadiusPower_laplacian (N : ℕ) (x : V) (hx : x≠0) :
    (Δ (inverseRadiusPower (V:=V) N)) x=
    (N:ℝ)*((N:ℝ)+2-(Module.finrank ℝ V:ℝ))*‖x‖^(-(N:ℤ)-2) := by
  have hp := norm_pos_iff.mpr hx
  let g : ℝ→ℝ := fun s=>s^(-(N:ℤ))
  have hg : ContDiffAt ℝ 2 g ‖x‖ := by
    have he : g=fun s=>(s^N)⁻¹ := by funext s; simp [g,zpow_neg]
    rw [he]
    exact ((contDiffAt_id (n:=2)).pow N).inv (pow_ne_zero _ hp.ne')
  have h := laplacian_scalar_comp (norm : V→ℝ) g x (contDiffAt_norm ℝ hx) hg
  change (Δ (inverseRadiusPower (V:=V) N)) x=deriv (deriv g) ‖x‖*gradientSquare (norm : V→ℝ) x+
    deriv g ‖x‖*(Δ (norm : V→ℝ)) x at h
  have hd : deriv g=fun s=>((-(N:ℤ)):ℝ)*s^(-(N:ℤ)-1) := deriv_zpow' _
  have hdd : deriv (deriv g) ‖x‖=(N:ℝ)*((N:ℝ)+1)*‖x‖^(-(N:ℤ)-2) := by
    rw [hd]
    have hh := ((hasDerivAt_zpow (-(N:ℤ)-1) ‖x‖ (Or.inl hp.ne')).const_mul ((-(N:ℤ)):ℝ)).deriv
    rw [hh]
    have hz : (-(N:ℤ)-1)-1=-(N:ℤ)-2 := by omega
    rw [hz]
    push_cast
    ring
  rw [hdd,hd,gradientSquare_norm x hx,laplacian_norm x hx,mul_one] at h
  rw [h]
  dsimp only
  rw [zpow_sub₀ hp.ne' _ (2:ℤ),zpow_sub₀ hp.ne' _ (1:ℤ)]
  simp only [Int.cast_neg,Int.cast_natCast,zpow_ofNat,zpow_one]
  field_simp [hp.ne']
  ring

noncomputable def poissonKernel (R : ℝ) (y x : V) : ℝ :=
  R^((Module.finrank ℝ V:ℤ)-2)*(ballCutoff (0:V) R x*inverseRadiusPower (Module.finrank ℝ V) (x-y))

theorem poissonKernel_C2 (R : ℝ) (y x : V) (hxy : x≠y) :
    ContDiffAt ℝ 2 (poissonKernel R y) x := by
  exact contDiffAt_const.mul ((ballCutoff_contDiffAt 0 R x).mul
    ((inverseRadiusPower_C2 (Module.finrank ℝ V) (x-y) (sub_ne_zero.mpr hxy)).comp x
      (contDiffAt_id.sub contDiffAt_const)))

theorem poissonKernel_laplacian (R : ℝ) (y x : V) (hxy : x≠y) (hy : ‖y‖=R) :
    (Δ (poissonKernel R y)) x=0 := by
  let N := Module.finrank ℝ V
  let f := ballCutoff (0:V) R
  let g := fun z=>inverseRadiusPower N (z-y)
  let r := ‖x-y‖
  have hr : 0<r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hf : ContDiffAt ℝ 2 f x := ballCutoff_contDiffAt _ _ _
  have hg : ContDiffAt ℝ 2 g x := (inverseRadiusPower_C2 N (x-y) (sub_ne_zero.mpr hxy)).comp x
    (contDiffAt_id.sub contDiffAt_const)
  have hfun : poissonKernel R y=R^((N:ℤ)-2) • (fun z=>f z*g z) := rfl
  rw [hfun,InnerProductSpace.laplacian_smul _ (hf.mul hg),laplacian_product_scalar f g x hf hg]
  have hfΔ : (Δ f) x=-2*(N:ℝ) := ballCutoff_laplacian _ _ _
  have hgΔ : (Δ g) x=2*(N:ℝ)*r^(-(N:ℤ)-2) := by
    have he : g=fun z=>inverseRadiusPower N (z+-y) := by funext z; simp [g,sub_eq_add_neg]
    rw [he,InnerProductSpace.laplacian_comp_add_const, inverseRadiusPower_laplacian N (x+-y) (by simpa [sub_eq_add_neg] using sub_ne_zero.mpr hxy)]
    change (N:ℝ)*((N:ℝ)+2-(Module.finrank ℝ V:ℝ))*‖x+-y‖^(-(N:ℤ)-2)=_
    rw [show (N:ℝ)+2-(Module.finrank ℝ V:ℝ)=2 by dsimp [N]; ring]
    simp only [←sub_eq_add_neg,r]
    ring
  have hfg : ∀ b : V,fderiv ℝ f x b=(-2:ℝ)*⟪x,b⟫_ℝ := by
    intro b
    have h := ((hasFDerivAt_const (R^2) x).add
      ((annularArg_smooth (0:V) 1 x).differentiableAt (by norm_num)).hasFDerivAt).fderiv
    change fderiv ℝ f x=0+fderiv ℝ (annularArg (0:V) 1) x at h
    rw [h,zero_add,annularArg_fderiv]
    simp
  have hgg : ∀ b : V,fderiv ℝ g x b=-(N:ℝ)*r^(-(N:ℤ)-2)*⟪x-y,b⟫_ℝ := by
    intro b
    have h := ((inverseRadiusPower_C2 N (x-y) (sub_ne_zero.mpr hxy)).differentiableAt (by norm_num)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const y)
    have he : HasFDerivAt g (fderiv ℝ (inverseRadiusPower N) (x-y)) x := by simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq] using h
    rw [he.fderiv,inverseRadiusPower_fderiv N (x-y) b (sub_ne_zero.mpr hxy)]
  have hcross : (∑ i,fderiv ℝ f x (stdOrthonormalBasis ℝ V i)*fderiv ℝ g x (stdOrthonormalBasis ℝ V i))=
      2*(N:ℝ)*r^(-(N:ℤ)-2)*⟪x,x-y⟫_ℝ := by
    simp_rw [hfg,hgg]
    calc
      _ = (2*(N:ℝ)*r^(-(N:ℤ)-2))*(∑ i,⟪x,stdOrthonormalBasis ℝ V i⟫_ℝ*⟪stdOrthonormalBasis ℝ V i,x-y⟫_ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [real_inner_comm (stdOrthonormalBasis ℝ V i) (x-y)]
        ring
      _ = _ := by rw [OrthonormalBasis.sum_inner_mul_inner]
  rw [hfΔ,hgΔ,hcross]
  have hfv : f x=R^2-‖x‖^2 := by change ballCutoff (0:V) R x=_; rw [ballCutoff_value,sub_zero]
  have hgv : g x=r^(-(N:ℤ)) := rfl
  rw [hfv,hgv]
  have hident : R^2-‖x‖^2-r^2+2*⟪x,x-y⟫_ℝ=0 := by
    rw [show r=‖x-y‖ by rfl,norm_sub_sq_real,←hy,inner_sub_right,real_inner_self_eq_norm_sq]
    ring
  have hz : r^(-(N:ℤ))=r^(-(N:ℤ)-2)*r^2 := by
    rw [zpow_sub₀ hr.ne']
    simp only [zpow_ofNat]
    field_simp [hr.ne']
  rw [hz]
  have he : (R^2-‖x‖^2)*(2*(N:ℝ)*r^(-(N:ℤ)-2))+
      (r^(-(N:ℤ)-2)*r^2)*(-2*(N:ℝ))+
      2*(2*(N:ℝ)*r^(-(N:ℤ)-2)*⟪x,x-y⟫_ℝ)=
      (2*(N:ℝ)*r^(-(N:ℤ)-2))*(R^2-‖x‖^2-r^2+2*⟪x,x-y⟫_ℝ) := by ring
  rw [he,hident,mul_zero,smul_zero]

end Brezis
