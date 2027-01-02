import SmallPrimitiveAffineBlowup

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

noncomputable def normalizedDilation (u : V→ℝ) (x₀ : V) (r : ℝ) (x : V) : ℝ :=
  (u (r • x+x₀)-u x₀)/r

theorem normalizedDilation_C2 (u : V→ℝ) (x₀ : V) (r : ℝ) (x : V)
    (hu : ContDiffAt ℝ 2 u (r • x+x₀)) :
    ContDiffAt ℝ 2 (normalizedDilation u x₀ r) x := by
  have hc : ContDiffAt ℝ 2 (fun z : V=>r • z+x₀) x :=
    (contDiffAt_const.smul contDiffAt_id).add contDiffAt_const
  have hh := hu.comp x hc
  exact (hh.sub contDiffAt_const).div_const r

theorem normalizedDilation_fderiv (u : V→ℝ) (x₀ : V) (r : ℝ) (hr : 0<r) (x : V)
    (hu : DifferentiableAt ℝ u (r • x+x₀)) :
    fderiv ℝ (normalizedDilation u x₀ r) x=fderiv ℝ u (r • x+x₀) := by
  let L : V→L[ℝ] V := r • ContinuousLinearMap.id ℝ V
  have hL : HasFDerivAt (fun z=>r • z+x₀) L x := L.hasFDerivAt.add_const x₀
  have hh := hu.hasFDerivAt.comp x hL
  have hh' := (hh.sub_const (u x₀)).const_smul r⁻¹
  have he : HasFDerivAt (normalizedDilation u x₀ r)
      (r⁻¹ • ((fderiv ℝ u (r • x+x₀)).comp L)) x := by
    convert hh' using 1
    funext y
    simp [normalizedDilation,Function.comp_def,div_eq_inv_mul,mul_comm]
  rw [he.fderiv]
  ext a
  change r⁻¹ * fderiv ℝ u (r • x+x₀) (r • a)=_
  rw [map_smul,smul_eq_mul,←mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]

theorem normalizedDilation_laplacian (u : V→ℝ) (x₀ : V) (r : ℝ) (hr : 0<r) (x : V)
    (hu : ContDiffAt ℝ 2 u (r • x+x₀)) :
    (Δ (normalizedDilation u x₀ r)) x=r*(Δ u) (r • x+x₀) := by
  obtain ⟨U,hU,hUs,he⟩ := local_C2_compact_extension u (r • x+x₀) hu
  let g := fun y : V=>U (y+x₀)
  let H := fun y : V=>r⁻¹ • (g (r • y)-u x₀)
  have hg : ContDiff ℝ 2 g := hU.comp (contDiff_id.add contDiff_const)
  have hH : ContDiff ℝ 2 H := ((hg.comp (contDiff_const.smul contDiff_id)).sub contDiff_const).const_smul _
  have hloc : H=ᶠ[𝓝 x] normalizedDilation u x₀ r := by
    have hc : ContinuousAt (fun y : V=>r • y+x₀) x := (continuous_const.smul continuous_id).add continuous_const |>.continuousAt
    filter_upwards [hc.eventually he] with y hy
    simp [H,g,normalizedDilation,hy,div_eq_inv_mul,mul_comm]
  rw [←(InnerProductSpace.laplacian_congr_nhds hloc).self_of_nhds]
  have hfun : H=r⁻¹ • ((fun y=>g (r • y))-(fun _ : V=>u x₀)) := rfl
  rw [hfun]
  have hsmooth : ContDiffAt ℝ 2 ((fun y=>g (r • y))-(fun _ : V=>u x₀)) x :=
    ((hg.comp (contDiff_const.smul contDiff_id)).contDiffAt).sub contDiffAt_const
  have hsmul := InnerProductSpace.laplacian_smul (r⁻¹) hsmooth
  rw [hsmul]
  have hd : ContDiffAt ℝ 2 (fun y=>g (r • y)) x :=
    (hg.comp (contDiff_const.smul contDiff_id)).contDiffAt
  have hs := hd.laplacian_sub (contDiffAt_const (c:=u x₀))
  change (Δ ((fun y=>g (r • y))-(fun _ : V=>u x₀))) x=_
    at hs
  rw [hs,InnerProductSpace.laplacian_const,Pi.zero_apply,sub_zero,laplacian_dilate g r hg x]
  have hgΔ : (Δ g) (r • x)=(Δ U) (r • x+x₀) := InnerProductSpace.laplacian_comp_add_const (f:=U) (x:=r • x) (k:=x₀)
  rw [hgΔ,(InnerProductSpace.laplacian_congr_nhds he).self_of_nhds]
  change r⁻¹*(r^2*(Δ u) (r • x+x₀))=_
  field_simp [hr.ne']

noncomputable def normalizedPrimitive (F : ℝ→ℝ) (a r : ℝ) (s : ℝ) : ℝ := F (a+r*s)
noncomputable def normalizedReaction (f : ℝ→ℝ) (a r : ℝ) (s : ℝ) : ℝ := r*f (a+r*s)

theorem normalizedPrimitive_deriv (F f : ℝ→ℝ) (a r s : ℝ)
    (hF : ∀ t,HasDerivAt F (f t) t) :
    HasDerivAt (normalizedPrimitive F a r) (normalizedReaction f a r s) s := by
  have hh := (hF (a+r*s)).comp s ((hasDerivAt_id s).const_mul r |>.const_add a)
  change HasDerivAt (F ∘ (fun z : ℝ=>a+r*z)) (r*f (a+r*s)) s
  convert hh using 1 <;> simp [mul_comm]

theorem normalizedDilation_semilinear (u : V→ℝ) (f : ℝ→ℝ) (x₀ : V) (r : ℝ)
    (hr : 0<r) (x : V) (hu : ContDiffAt ℝ 2 u (r • x+x₀))
    (hΔ : (Δ u) (r • x+x₀)=f (u (r • x+x₀))) :
    (Δ (normalizedDilation u x₀ r)) x=
      normalizedReaction f (u x₀) r (normalizedDilation u x₀ r x) := by
  rw [normalizedDilation_laplacian u x₀ r hr x hu,hΔ]
  unfold normalizedReaction normalizedDilation
  have hh : u x₀+r*((u (r • x+x₀)-u x₀)/r)=u (r • x+x₀) := by field_simp [hr.ne']; ring
  rw [hh]

end Brezis
