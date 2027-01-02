import BernsteinAlgebra
import LaplacianChain
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option maxHeartbeats 250000

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem fderiv_log_composition (u : V→ℝ) (x a : V)
    (hu : DifferentiableAt ℝ u x) (h : u x≠0) :
    fderiv ℝ (Real.log ∘ u) x a=(fderiv ℝ u x a)/(u x) := by
  have hh := (Real.hasDerivAt_log h).comp_hasFDerivAt x hu.hasFDerivAt
  rw [hh.fderiv]
  change (u x)⁻¹*fderiv ℝ u x a=_
  ring

theorem fderiv_exp_composition (u : V→ℝ) (x a : V) (hu : DifferentiableAt ℝ u x) :
    fderiv ℝ (Real.exp ∘ u) x a=Real.exp (u x)*fderiv ℝ u x a := by
  exact ((Real.hasDerivAt_exp (u x)).comp_hasFDerivAt x hu.hasFDerivAt).fderiv |> fun h=>congrArg (fun L : V→L[ℝ] ℝ=>L a) h

theorem laplacian_log_composition (u : V→ℝ) (x : V)
    (hu : ContDiffAt ℝ 2 u x) (h : u x≠0) :
    (Δ (Real.log ∘ u)) x=(Δ u) x/u x-gradientSquare u x/(u x)^2 := by
  rw [laplacian_scalar_comp u Real.log x hu (Real.contDiffAt_log.mpr h),
    Real.deriv_log', (hasDerivAt_inv h).deriv]
  change -((u x)^2)⁻¹*gradientSquare u x+(u x)⁻¹*(Δ u) x=_
  ring

theorem laplacian_exp_composition (u : V→ℝ) (x : V) (hu : ContDiffAt ℝ 2 u x) :
    (Δ (Real.exp ∘ u)) x=Real.exp (u x)*(gradientSquare u x+(Δ u) x) := by
  rw [laplacian_scalar_comp u Real.exp x hu Real.contDiff_exp.contDiffAt,
    Real.deriv_exp,Real.deriv_exp]
  ring

noncomputable def bernsteinLog (v η : V→ℝ) (c : ℝ) (x : V) : ℝ :=
  c+(Real.log (v x))/4-2*Real.log (η x)

noncomputable def bernsteinTest (v η : V→ℝ) (c : ℝ) (x : V) : ℝ :=
  Real.exp (bernsteinLog v η c x)

theorem bernsteinLog_contDiffAt (v η : V→ℝ) (c : ℝ) (x : V)
    (hv : ContDiffAt ℝ 2 v x) (hη : ContDiffAt ℝ 2 η x) (hvp : 0<v x) (hηp : 0<η x) :
    ContDiffAt ℝ 2 (bernsteinLog v η c) x :=
  (contDiffAt_const.add (((Real.contDiffAt_log.mpr hvp.ne').comp x hv).div_const 4)).sub
    (((Real.contDiffAt_log.mpr hηp.ne').comp x hη).const_smul (2:ℝ))

theorem bernsteinLog_directional (v η : V→ℝ) (c : ℝ) (x a : V)
    (hv : ContDiffAt ℝ 2 v x) (hη : ContDiffAt ℝ 2 η x) (hvp : 0<v x) (hηp : 0<η x) :
    fderiv ℝ (bernsteinLog v η c) x a=
    fderiv ℝ v x a/(4*v x)-2*fderiv ℝ η x a/η x := by
  let f := Real.log ∘ v
  let g := Real.log ∘ η
  have hf : ContDiffAt ℝ 2 f x := (Real.contDiffAt_log.mpr hvp.ne').comp x hv
  have hg : ContDiffAt ℝ 2 g x := (Real.contDiffAt_log.mpr hηp.ne').comp x hη
  have h1 := (hf.differentiableAt (by norm_num)).hasFDerivAt.const_smul (1/4:ℝ)
  have h2 := (hg.differentiableAt (by norm_num)).hasFDerivAt.const_smul (2:ℝ)
  have hh := (((hasFDerivAt_const c x).add h1).sub h2).fderiv
  have heq : bernsteinLog v η c=(fun _=>c)+(1/4:ℝ) • f-(2:ℝ) • g := by
    funext y
    unfold bernsteinLog f g
    simp [smul_eq_mul,div_eq_mul_inv,mul_comm]
  rw [heq,hh]
  simp only [zero_add]
  have hF := fderiv_log_composition v x a (hv.differentiableAt (by norm_num)) hvp.ne'
  have hG := fderiv_log_composition η x a (hη.differentiableAt (by norm_num)) hηp.ne'
  change (1/4:ℝ)*fderiv ℝ f x a-2*fderiv ℝ g x a=_
  rw [show fderiv ℝ f x a=fderiv ℝ v x a/v x from hF,
    show fderiv ℝ g x a=fderiv ℝ η x a/η x from hG]
  ring

theorem laplacian_affine_pair (f g : V→ℝ) (x : V) (c a b : ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    (Δ (fun y=>c+a*f y-b*g y)) x=a*(Δ f) x-b*(Δ g) x := by
  let F := fun y=>a • f y
  let G := fun y=>b • g y
  let C := fun _ : V=>c
  have hF : ContDiffAt ℝ 2 F x := hf.const_smul a
  have hG : ContDiffAt ℝ 2 G x := hg.const_smul b
  have hC : ContDiffAt ℝ 2 C x := contDiffAt_const
  have ha := (hC.add hF).laplacian_sub hG
  have hb := hC.laplacian_add hF
  have hFc : (Δ F) x=a*(Δ f) x := InnerProductSpace.laplacian_smul a hf
  have hGc : (Δ G) x=b*(Δ g) x := InnerProductSpace.laplacian_smul b hg
  have hCc : (Δ C) x=0 := congrFun (InnerProductSpace.laplacian_const (E:=V) (c:=c)) x
  calc
    _ = (Δ (C+F-G)) x := by rfl
    _ = (Δ (C+F)) x-(Δ G) x := ha
    _ = (Δ C) x+(Δ F) x-(Δ G) x := by rw [hb]
    _ = _ := by rw [hCc,hFc,hGc,zero_add]

theorem bernsteinLog_laplacian (v η : V→ℝ) (c : ℝ) (x : V)
    (hv : ContDiffAt ℝ 2 v x) (hη : ContDiffAt ℝ 2 η x) (hvp : 0<v x) (hηp : 0<η x) :
    (Δ (bernsteinLog v η c)) x =
    (Δ v) x/(4*v x)-gradientSquare v x/(4*(v x)^2)-
      2*(Δ η) x/η x+2*gradientSquare η x/(η x)^2 := by
  let f := Real.log ∘ v
  let g := Real.log ∘ η
  have hf : ContDiffAt ℝ 2 f x := (Real.contDiffAt_log.mpr hvp.ne').comp x hv
  have hg : ContDiffAt ℝ 2 g x := (Real.contDiffAt_log.mpr hηp.ne').comp x hη
  have he : bernsteinLog v η c=fun y=>c+(1/4:ℝ)*f y-2*g y := by
    funext y
    unfold bernsteinLog f g
    simp [div_eq_mul_inv,mul_comm]
  rw [he,laplacian_affine_pair f g x c (1/4) 2 hf hg]
  have hF : (Δ f) x=(Δ v) x/v x-gradientSquare v x/(v x)^2 := laplacian_log_composition v x hv hvp.ne'
  have hG : (Δ g) x=(Δ η) x/η x-gradientSquare η x/(η x)^2 := laplacian_log_composition η x hη hηp.ne'
  rw [hF,hG]
  ring

theorem bernsteinTest_directional (v η : V→ℝ) (c : ℝ) (x a : V)
    (hv : ContDiffAt ℝ 2 v x) (hη : ContDiffAt ℝ 2 η x) (hvp : 0<v x) (hηp : 0<η x) :
    fderiv ℝ (bernsteinTest v η c) x a=bernsteinTest v η c x*
      (fderiv ℝ v x a/(4*v x)-2*fderiv ℝ η x a/η x) := by
  have h := fderiv_exp_composition (bernsteinLog v η c) x a
    ((bernsteinLog_contDiffAt v η c x hv hη hvp hηp).differentiableAt (by norm_num))
  change fderiv ℝ (bernsteinTest v η c) x a=bernsteinTest v η c x*fderiv ℝ (bernsteinLog v η c) x a at h
  rw [h,bernsteinLog_directional v η c x a hv hη hvp hηp]

theorem bernsteinTest_laplacian (v η : V→ℝ) (c : ℝ) (x : V)
    (hv : ContDiffAt ℝ 2 v x) (hη : ContDiffAt ℝ 2 η x) (hvp : 0<v x) (hηp : 0<η x) :
    (Δ (bernsteinTest v η c)) x=bernsteinTest v η c x*
      (gradientSquare (bernsteinLog v η c) x+
        (Δ v) x/(4*v x)-gradientSquare v x/(4*(v x)^2)-
        2*(Δ η) x/η x+2*gradientSquare η x/(η x)^2) := by
  have h := laplacian_exp_composition (bernsteinLog v η c) x
    (bernsteinLog_contDiffAt v η c x hv hη hvp hηp)
  change (Δ (bernsteinTest v η c)) x=bernsteinTest v η c x*
    (gradientSquare (bernsteinLog v η c) x+(Δ (bernsteinLog v η c)) x) at h
  rw [h,bernsteinLog_laplacian v η c x hv hη hvp hηp]
  ring

end Brezis
