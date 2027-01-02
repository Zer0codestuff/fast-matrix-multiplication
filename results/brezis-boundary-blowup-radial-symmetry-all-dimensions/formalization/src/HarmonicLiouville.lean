import HarmonicTrim

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem mollifier_fderiv_L1 (M R : ℝ) (hM : 0<M) (hR : 0<R) (a : V) :
    (∫ x,|fderiv ℝ (mollifier (Module.finrank ℝ V) M R) (x:V) a|)=
    (M*R)⁻¹*(∫ x,|fderiv ℝ RadialKernel.spatialBaseBump (x:V) a|) := by
  simp_rw [mollifier_fderiv_scale _ _ _ hR,abs_mul,abs_of_nonneg (by positivity : 0≤(M*R^(Module.finrank ℝ V)*R)⁻¹)]
  rw [integral_const_mul,integral_comp_inv_smul volume (fun x : V=>|fderiv ℝ RadialKernel.spatialBaseBump x a|) R]
  rw [abs_of_nonneg (pow_nonneg hR.le _),smul_eq_mul]
  field_simp [hM.ne',hR.ne']

theorem harmonic_global_local_mean (h : V→ℝ) (hh : ContDiff ℝ 2 h)
    (hΔ : ∀ x,(Δ h) x=0) (hN : 0<Module.finrank ℝ V)
    (x : V) (R : ℝ) (hR : 0<R) :
    let F := fun z=>ballTrim (4*R) x z*h z
    let K := mollifier (V:=V) (Module.finrank ℝ V) (RadialKernel.spatialBumpMass (volume : Measure V)) R
    scalarConvolution (μ:=volume) F K=ᶠ[𝓝 x] h := by
  let F := fun z=>ballTrim (4*R) x z*h z
  let K := mollifier (V:=V) (Module.finrank ℝ V) (RadialKernel.spatialBumpMass (volume : Measure V)) R
  change scalarConvolution (μ:=volume) F K=ᶠ[𝓝 x] h
  have hF : ContDiff ℝ 2 F := (ballTrim_C2 (4*R) x).mul hh
  have hFs : HasCompactSupport F := ballTrim_mul_compact (4*R) (by positivity) x h
  let m := Module.finrank ℝ V-1
  have hm : Module.finrank ℝ V=m+1 := by dsimp [m]; omega
  filter_upwards [ball_mem_nhds x (show 0<R/2 by positivity)] with y hy
  have hdist : ‖y-x‖<R/2 := by simpa [mem_ball,dist_eq_norm] using hy
  have hbuffer : ∀ z∈closedBall y R,‖z-x‖<2*R := by
    intro z hz
    have hz' : ‖z-y‖≤R := by simpa [mem_closedBall,dist_eq_norm] using hz
    have hn := norm_add_le (z-y) (y-x)
    rw [show (z-y)+(y-x)=z-x by abel] at hn
    linarith
  have hΔF : ∀ z∈closedBall y R,(Δ F) z=0 := by
    intro z hz
    have he : F=ᶠ[𝓝 z] h := ballTrim_mul_eq_near (4*R) (by positivity) x z h (by linarith [hbuffer z hz])
    rw [(InnerProductSpace.laplacian_congr_nhds he).self_of_nhds,hΔ]
  have hmean := harmonic_compact_mollifier_mean (μ:=volume) (stdOrthonormalBasis ℝ V)
    m hm F hF hFs y R hR hΔF
  rw [←hm] at hmean
  change scalarConvolution (μ:=volume) F K y=F y at hmean
  rw [hmean]
  have hQ : ballTrim (4*R) x y=1 := ballTrim_one _ (by positivity) _ _ (by linarith)
  simp [F,hQ]

set_option maxHeartbeats 500000
attribute [local irreducible] Module.finrank Laplacian.laplacian fderiv scalarConvolution
/-- Every bounded classical harmonic scalar field has zero gradient.
    The actual normalized radial mean and first derivative L¹ scaling
    give a bound proportional to 1/R at arbitrary R. -/
theorem bounded_harmonic_fderiv_zero (h : V→ℝ) (hh : ContDiff ℝ 2 h)
    (hΔ : ∀ x,(Δ h) x=0) (hN : 0<Module.finrank ℝ V)
    (B : ℝ) (hB : 0≤B) (hb : ∀ x,|h x|≤B) (x a : V) :
    fderiv ℝ h x a=0 := by
  let M := RadialKernel.spatialBumpMass (volume : Measure V)
  have hM : 0<M := RadialKernel.spatialBumpMass_pos
  let L := ∫ z,|fderiv ℝ RadialKernel.spatialBaseBump (z:V) a|
  have hL : 0≤L := integral_nonneg (fun _=>abs_nonneg _)
  have he : ∀ R>0,|fderiv ℝ h x a|≤B*(M*R)⁻¹*L := by
    intro R hR
    let F := fun z=>ballTrim (4*R) x z*h z
    let K := mollifier (V:=V) (Module.finrank ℝ V) M R
    have hF : ContDiff ℝ 2 F := (ballTrim_C2 (4*R) x).mul hh
    have hFs : HasCompactSupport F := ballTrim_mul_compact _ (by positivity) _ _
    have hK : ContDiff ℝ 1 K := (mollifier_C2 _ _ _ hR).of_le (by norm_num)
    have hKs : HasCompactSupport K := mollifier_compact _ _ _ hR
    have hm := harmonic_global_local_mean h hh hΔ hN x R hR
    change scalarConvolution (μ:=volume) F K=ᶠ[𝓝 x] h at hm
    rw [←hm.fderiv_eq,scalarConvolution_deriv_centered F K hF.continuous hFs hK hKs (b:=0)]
    simp only [sub_zero]
    let g := fun y : V=>fderiv ℝ K (x-y) a
    have hg : Continuous g := (continuous_directional_deriv K a hK).comp (continuous_const.sub continuous_id)
    have hgs : HasCompactSupport g := by
      let T : V ≃ₜ V := (Homeomorph.neg V).trans (Homeomorph.addLeft x)
      have ht : g=(fun y=>fderiv ℝ K y a) ∘ T := by funext y; simp [g,T,sub_eq_add_neg]
      rw [ht]
      exact (hKs.fderiv_apply ℝ a).comp_homeomorph T
    have hgi : Integrable (fun y=>|g y|) volume := hg.abs.integrable_of_hasCompactSupport hgs.abs
    have hfg : Integrable (fun y=>|F y| * |g y|) volume :=
      (hF.continuous.abs.mul hg.abs).integrable_of_hasCompactSupport hgs.abs.mul_left
    have hbound : ∀ y,|F y|≤B := by
      intro y
      change |ballTrim (4*R) x y*h y|≤B
      rw [abs_mul,abs_of_nonneg (ballTrim_bounds _ _ _).1]
      calc
        _ ≤ 1*|h y| := mul_le_mul_of_nonneg_right (ballTrim_bounds _ _ _).2 (abs_nonneg _)
        _ ≤ B := by simpa using hb y
    have hval : (∫ y,|g y|)=(M*R)⁻¹*L := by
      have hh := integral_neg_eq_self (μ:=volume) (fun y=>|fderiv ℝ K (x+y) a|)
      have ht := integral_add_left_eq_self (μ:=volume) (fun y=>|fderiv ℝ K y a|) x
      unfold g
      rw [show (fun y=>|fderiv ℝ K (x-y) a|)=(fun y=>|fderiv ℝ K (x+-y) a|) by simp only [sub_eq_add_neg],hh,ht]
      exact mollifier_fderiv_L1 M R hM hR a
    have hn := norm_integral_le_integral_norm (μ:=volume) (fun y=>F y*g y)
    simp_rw [Real.norm_eq_abs,abs_mul] at hn
    change |∫ y,F y*g y|≤B*(M*R)⁻¹*L
    refine hn.trans ?_
    calc
      _ ≤ ∫ y,B * |g y| := integral_mono hfg (hgi.const_mul B)
        (fun y=>mul_le_mul_of_nonneg_right (hbound y) (abs_nonneg _))
      _ = _ := by rw [integral_const_mul,hval]; ring
  by_contra hn
  have hd : 0 < |fderiv ℝ h x a| := abs_pos.mpr hn
  let R := (B*L+1)/(M * |fderiv ℝ h x a|)*2
  have hR : 0<R := by dsimp [R]; positivity
  have hest := he R hR
  have hq : |fderiv ℝ h x a|≤B*L/(M*R) := by
    calc
      |fderiv ℝ h x a| ≤ B*(M*R)⁻¹*L := hest
      _ = B*L/(M*R) := by ring
  have h' := (le_div_iff₀ (mul_pos hM hR)).mp hq
  have hRval : |fderiv ℝ h x a| * (M*R)=2*(B*L+1) := by dsimp [R]; field_simp [hM.ne',hd.ne']
  rw [hRval] at h'
  linarith [mul_nonneg hB hL]

end Brezis
