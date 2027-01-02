import HarmonicTrim

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

/-- Every continuous viscosity harmonic field on a ball is genuinely
    classical C² and harmonic at the center. The proof uses the actual
    finite harmonic approximants and exact compact radial mean identity.
    No weak-to-strong regularity assertion is left as a hypothesis. -/
theorem viscosity_harmonic_regular_center (y₀ : UnitSphere V) (u : V→ℝ) (R : ℝ)
    (hR : 0<R) (hu : ContinuousOn u (closedBall 0 R))
    (hupper : ∀ (φ : V→ℝ) (x : V),x∈ball 0 R→ContDiffAt ℝ 2 φ x→
      IsLocalMax (u-φ) x→0≤(Δ φ) x)
    (hlower : ∀ (φ : V→ℝ) (x : V),x∈ball 0 R→ContDiffAt ℝ 2 φ x→
      IsLocalMin (u-φ) x→(Δ φ) x≤0) :
    ContDiffAt ℝ 2 u 0 ∧ (Δ u) 0=0 := by
  let r := R/16
  let Q := ballTrim (R/2) (0:V)
  let F := fun x=>Q x*u x
  let K := mollifier (V:=V) (Module.finrank ℝ V) (RadialKernel.spatialBumpMass (volume : Measure V)) r
  let J := scalarConvolution (μ:=volume) F K
  have hr : 0<r := by dsimp [r]; positivity
  have hR2 : 0<R/2 := by positivity
  have hR2R : R/2<R := by linarith
  have hF : Continuous F := ballTrim_mul_continuous (R/2) R hR2 hR2R 0 u hu
  have hFs : HasCompactSupport F := ballTrim_mul_compact (R/2) hR2 0 u
  have hJ : ContDiff ℝ 2 J :=
    (mollifier_compact _ _ _ hr).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      (hF.integrable_of_hasCompactSupport hFs).locallyIntegrable (mollifier_C2 _ _ _ hr)
  have he : ∀ x∈ball (0:V) r,J x=u x := by
    intro x hx
    have hnx : ‖x‖<r := by simpa [mem_ball,dist_zero_right] using hx
    have hclose : ∀ ε>0,|J x-u x|≤2*ε := by
      intro ε hε
      obtain ⟨H,hH,herr⟩ := viscosity_harmonic_approx_zero y₀ u R hR hu hupper hlower ε hε
      let G := fun z=>Q z*H z
      have hG : ContDiff ℝ 2 G := ballTrim_mul_C2 (R/2) R hR2 hR2R 0 H (fun z hz=>(hH z hz).1)
      have hGs : HasCompactSupport G := ballTrim_mul_compact (R/2) hR2 0 H
      have hbuffer : ∀ z,‖x-z‖≤r→‖z‖<R/4 := by
        intro z hz
        have hn := norm_add_le x (z-x)
        rw [show x+(z-x)=z by abel,norm_sub_rev z x] at hn
        dsimp [r] at hnx hz
        linarith
      have hΔG : ∀ z∈closedBall x r,(Δ G) z=0 := by
        intro z hz
        have hdist : ‖x-z‖≤r := by simpa [mem_closedBall,dist_eq_norm,norm_sub_rev z x] using hz
        have hnz := hbuffer z hdist
        have hzR : z∈closedBall (0:V) R := by rw [mem_closedBall,dist_zero_right]; linarith
        have hlocal : G =ᶠ[𝓝 z] H := ballTrim_mul_eq_near (R/2) hR2 0 z H (by rw [sub_zero]; linarith)
        rw [(InnerProductSpace.laplacian_congr_nhds hlocal).self_of_nhds,(hH z hzR).2]
      let m := Module.finrank ℝ V-1
      have hdim : Module.finrank ℝ V=m+1 := by
        have hN : 0<Module.finrank ℝ V := Module.finrank_pos
        dsimp [m]; omega
      have hmean := harmonic_compact_mollifier_mean (μ:=volume) (stdOrthonormalBasis ℝ V)
        m hdim G hG hGs x r hr hΔG
      rw [←hdim] at hmean
      change scalarConvolution (μ:=volume) G K x=G x at hmean
      have hnear : ∀ z,‖x-z‖≤r→|F z-G z|≤ε := by
        intro z hz
        have hnz := hbuffer z hz
        have hzR : z∈closedBall (0:V) R := by rw [mem_closedBall,dist_zero_right]; linarith
        change |Q z*u z-Q z*H z|≤ε
        have hQ : Q z=1 := ballTrim_one (R/2) hR2 0 z (by rw [sub_zero]; linarith)
        rw [hQ,one_mul,one_mul]
        exact herr z hzR
      have hd := mollifier_difference_two F G hF hG.continuous r hr x ε hε.le hnear
      change |J x-scalarConvolution (μ:=volume) G K x|≤ε at hd
      rw [hmean] at hd
      have hxR : x∈closedBall (0:V) R := by rw [mem_closedBall,dist_zero_right]; dsimp [r] at hnx; linarith
      have hQx : Q x=1 := ballTrim_one (R/2) hR2 0 x (by
        rw [sub_zero]; dsimp [r] at hnx; linarith)
      have hGx : G x=H x := by simp [G,hQx]
      rw [hGx] at hd
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hd).1,(abs_le.mp hd).2,(abs_le.mp (herr x hxR)).1,(abs_le.mp (herr x hxR)).2]
    by_contra hn
    have hp : 0 < |J x-u x| := abs_pos.mpr (sub_ne_zero.mpr hn)
    linarith [hclose (|J x-u x|/4) (by positivity)]
  have hevent : J =ᶠ[𝓝 (0:V)] u := by filter_upwards [ball_mem_nhds (0:V) hr] with x hx; exact he x hx
  have huc : ContDiffAt ℝ 2 u (0:V) := hJ.contDiffAt.congr_of_eventuallyEq hevent.symm
  refine ⟨huc,?_⟩
  have h0 : (0:V)∈ball 0 R := mem_ball_self hR
  have hmin : IsLocalMin (u-u) (0:V) := by
    show ∀ᶠ y in 𝓝 (0:V),(u-u) 0≤(u-u) y
    filter_upwards with y
    simp
  have hmax : IsLocalMax (u-u) (0:V) := by
    show ∀ᶠ y in 𝓝 (0:V),(u-u) y≤(u-u) 0
    filter_upwards with y
    simp
  exact le_antisymm (hlower u 0 h0 huc hmin) (hupper u 0 h0 huc hmax)

end Brezis
