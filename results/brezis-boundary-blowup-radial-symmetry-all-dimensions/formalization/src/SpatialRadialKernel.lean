import RadialRegularity
import AnnularBarrier
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace Laplacian BigOperators
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The actual squared gradient of the radius in any dimension is one
    away from the origin. -/
theorem gradientSquare_norm (x : V) (hx : x≠0) :
    gradientSquare (norm : V → ℝ) x=1 := by
  have hp := norm_pos_iff.mpr hx
  have heq : (norm : V → ℝ)=fun y=>Real.sqrt (‖y‖^2) := by
    funext y
    rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg y)]
  have hh := ((contDiff_norm_sq (𝕜:=ℝ) (E:=V) (n:=1)).differentiable (by norm_num) x).hasFDerivAt.sqrt
    (pow_ne_zero _ hp.ne')
  have hd : fderiv ℝ (norm : V→ℝ) x =
      (‖x‖⁻¹) • innerSL ℝ x := by
    rw [heq,hh.fderiv,fderiv_norm_sq_apply]
    have hm : Real.sqrt (‖x‖^2)=‖x‖ := by rw [Real.sqrt_sq_eq_abs,abs_of_nonneg hp.le]
    ext a
    change ((1/(2*Real.sqrt (‖x‖^2))) • (2 • innerSL ℝ x)) a =
      ((Real.sqrt (‖x‖^2))⁻¹ • innerSL ℝ x) a
    rw [hm]
    simp [two_smul]
    field_simp [hp.ne']
    ring

  unfold gradientSquare
  rw [hd]
  change (∑ i, (‖x‖⁻¹*⟪x,(stdOrthonormalBasis ℝ V) i⟫_ℝ)^2)=_
  simp only [mul_pow,←Finset.mul_sum]
  rw [OrthonormalBasis.sum_sq_inner_left]
  field_simp [hp.ne']

/-- The actual radius Laplacian away from the origin, derived from the
    norm-square Laplacian and the scalar chain rule. -/
theorem laplacian_norm (x : V) (hx : x≠0) :
    (Δ (norm : V→ℝ)) x=((Module.finrank ℝ V : ℝ)-1)/‖x‖ := by
  have hp := norm_pos_iff.mpr hx
  have h := laplacian_scalar_comp (norm : V→ℝ) (fun s : ℝ => s^2) x
    (contDiffAt_norm ℝ hx) (by fun_prop)
  change (Δ (fun y : V => ‖y‖^2)) x =
    deriv (deriv (fun s : ℝ => s^2)) ‖x‖*gradientSquare (norm : V→ℝ) x+
      deriv (fun s : ℝ => s^2) ‖x‖*(Δ (norm : V→ℝ)) x at h
  have hd : deriv (fun s : ℝ => s^2) = fun s=>2*s := by
    funext s
    simpa using ((hasDerivAt_id s).fun_pow 2).deriv
  rw [hd,gradientSquare_norm x hx,laplacian_norm_sq] at h
  have he : deriv (fun s : ℝ => 2*s) ‖x‖=2 := by
    simpa using ((hasDerivAt_id ‖x‖).const_mul 2).deriv
  rw [he] at h
  apply (eq_div_iff hp.ne').mpr
  linarith

namespace RadialKernel

/-- Scalar integral-constructed repair profile is genuinely C² on the
    positive half-line, though the input profile need only be continuous. -/
theorem profile_contDiffOn_pos (m : ℕ) (h : ℝ → ℝ) (hh : Continuous h) (R : ℝ) (hR : 0<R) :
    ContDiffOn ℝ 2 (profile m h R) (Ioi 0) := by
  have hflux : ContDiffOn ℝ 1 (flux m h) (Ioi 0) := by
    rw [contDiffOn_one_iff_derivWithin (isOpen_Ioi : IsOpen (Ioi (0:ℝ))).uniqueDiffOn]
    refine ⟨fun s hs => (flux_hasDerivAt m h hh s hs).differentiableAt.differentiableWithinAt,?_⟩
    have hc : ContinuousOn (flux m h) (Ioi 0) := fun s hs =>
      (flux_hasDerivAt m h hh s hs).continuousAt.continuousWithinAt
    have hd : ContinuousOn (fun s : ℝ => h s-(m:ℝ)/s*flux m h s) (Ioi 0) :=
      hh.continuousOn.sub ((continuousOn_const.div continuousOn_id (fun s (hs : s∈Ioi (0:ℝ)) => (show 0<s from hs).ne')).mul hc)
    exact hd.congr (fun s hs => by
      rw [derivWithin_of_isOpen isOpen_Ioi hs,(flux_hasDerivAt m h hh s hs).deriv])
  change ContDiffOn ℝ (1+1) (profile m h R) (Ioi 0)
  rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun s hs => (profile_hasDerivAt m h hh R s hR hs).differentiableAt.differentiableWithinAt,
    by simp,?_⟩
  exact hflux.congr (fun s hs => (profile_hasDerivAt m h hh R s hR hs).deriv)

noncomputable def spatialProfile (m : ℕ) (h : ℝ → ℝ) (R : ℝ) (x : V) : ℝ :=
  profile m h R ‖x‖

/-- Away from the origin the composed radial profile is an actual classical
    solution of the prescribed scalar radial Laplacian equation. -/
theorem spatialProfile_laplacian_nonzero (m : ℕ) (h : ℝ → ℝ) (hh : Continuous h)
    (R : ℝ) (hR : 0<R) (hm : Module.finrank ℝ V=m+1) (x : V) (hx : x≠0) :
    ContDiffAt ℝ 2 (spatialProfile m h R) x ∧
      (Δ (spatialProfile (V:=V) m h R)) x=h ‖x‖ := by
  have hs : 0<‖x‖ := norm_pos_iff.mpr hx
  have hpc : ContDiffAt ℝ 2 (profile m h R) ‖x‖ :=
    (profile_contDiffOn_pos m h hh R hR).contDiffAt (Ioi_mem_nhds hs)
  have hn : ContDiffAt ℝ 2 (norm : V→ℝ) x := contDiffAt_norm ℝ hx
  refine ⟨hpc.comp x hn,?_⟩
  change (Δ ((profile m h R) ∘ (norm : V→ℝ))) x=_
  rw [laplacian_scalar_comp _ _ _ hn hpc,gradientSquare_norm x hx,laplacian_norm x hx,hm]
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,mul_one]
  rw [mul_comm (deriv (profile m h R) ‖x‖)]
  exact profile_radial_equation m h hh R ‖x‖ hR hs

/-- At the origin, the exact quadratic local profile proves both C²
    regularity and the actual Laplacian value, with no singularity. -/
theorem spatialProfile_laplacian_zero (m : ℕ) (h : ℝ → ℝ) (hh : Continuous h)
    (R δ c : ℝ) (hR : 0<R) (hδ : 0<δ) (hm : Module.finrank ℝ V=m+1)
    (hconst : ∀ t ∈ Icc (0:ℝ) δ,h t=c) :
    ContDiffAt ℝ 2 (spatialProfile (V:=V) m h R) 0 ∧
      (Δ (spatialProfile (V:=V) m h R)) 0=h 0 := by
  let Q : V→ℝ := fun x => profile m h R δ+
    c*(‖x‖^2-δ^2)/(2*(m+1:ℝ))
  have he : spatialProfile (V:=V) m h R =ᶠ[𝓝 0] Q := by
    have hnear : ∀ᶠ x : V in 𝓝 0, ‖x‖<δ :=
      continuous_norm.continuousAt.eventually (Iio_mem_nhds (by simpa using hδ))
    filter_upwards [hnear] with x hx
    exact profile_quadratic_near_center m h hh c δ R ‖x‖ hδ hR (norm_nonneg _) hx.le hconst
  have hc : ContDiffAt ℝ 2 Q 0 := by
    let A : ℝ := c/(2*(m+1:ℝ))
    let B : ℝ := profile m h R δ-A*δ^2
    have heq : Q=fun y=> A*‖y‖^2+B := by funext y; dsimp [Q,A,B]; ring
    rw [heq]
    exact ((contDiff_norm_sq (𝕜:=ℝ) (E:=V)).contDiffAt.const_smul A).add contDiffAt_const
  refine ⟨hc.congr_of_eventuallyEq he,?_⟩
  rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds]
  let A : ℝ := c/(2*(m+1:ℝ))
  let B : ℝ := profile m h R δ-A*δ^2
  have heq : Q=A • (fun y : V=>‖y‖^2)+fun _=>B := by
    funext y
    change _=A*‖y‖^2+B
    dsimp [Q,A,B]
    ring
  rw [heq]
  have h1 : ContDiffAt ℝ 2 (A • (fun y : V=>‖y‖^2)) 0 :=
    (contDiff_norm_sq (𝕜:=ℝ) (E:=V)).contDiffAt.const_smul A
  have h2 : ContDiffAt ℝ 2 (fun _ : V=>B) 0 := contDiffAt_const
  have h3 : (Δ (A • (fun y : V=>‖y‖^2)+(fun _ : V=>B))) (0:V)=
    (Δ (A • (fun y : V=>‖y‖^2))) 0+(Δ (fun _ : V=>B)) 0 := h1.laplacian_add h2
  rw [h3,InnerProductSpace.laplacian_smul A (contDiff_norm_sq (𝕜:=ℝ) (E:=V)).contDiffAt,
    InnerProductSpace.laplacian_const,laplacian_norm_sq,hm,hconst 0 ⟨le_rfl,hδ.le⟩]
  simp only [Pi.zero_apply,Nat.cast_add,Nat.cast_one,smul_eq_mul,add_zero]
  dsimp [A]
  field_simp

end RadialKernel

end Brezis
