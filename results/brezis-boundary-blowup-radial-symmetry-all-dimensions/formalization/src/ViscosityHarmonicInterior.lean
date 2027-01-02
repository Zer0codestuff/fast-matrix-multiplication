import ViscosityHarmonicRegularity

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

theorem viscosity_harmonic_regular_at (y₀ : UnitSphere V) (u : V→ℝ) (x₀ : V) (R : ℝ)
    (hR : 0<R) (hu : ContinuousOn u (closedBall x₀ R))
    (hupper : ∀ (φ : V→ℝ) (x : V),x∈ball x₀ R→ContDiffAt ℝ 2 φ x→
      IsLocalMax (u-φ) x→0≤(Δ φ) x)
    (hlower : ∀ (φ : V→ℝ) (x : V),x∈ball x₀ R→ContDiffAt ℝ 2 φ x→
      IsLocalMin (u-φ) x→(Δ φ) x≤0) :
    ContDiffAt ℝ 2 u x₀ ∧ (Δ u) x₀=0 := by
  let v := fun x=>u (x+x₀)
  have hv : ContinuousOn v (closedBall 0 R) := hu.comp
    (continuous_id.add continuous_const).continuousOn (fun x hx=>by
      have hh : dist x 0≤R := hx
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_right]
      simpa [dist_zero_right] using hh)
  have hφmap : ∀ (x : V),x∈ball (0:V) R→x+x₀∈ball x₀ R := by
    intro x hx
    rw [mem_ball,dist_eq_norm,add_sub_cancel_right]
    simpa [mem_ball,dist_zero_right] using hx
  have hp := viscosity_harmonic_regular_center y₀ v R hR hv
    (fun φ x hx hφ hmax=>by
      let ψ := fun z=>φ (z-x₀)
      have hψ : ContDiffAt ℝ 2 ψ (x+x₀) := by
        have hc : ContDiffAt ℝ 2 (fun z : V=>z-x₀) (x+x₀) := contDiffAt_id.sub contDiffAt_const
        have hφ' : ContDiffAt ℝ 2 φ ((x+x₀)-x₀) := by simpa using hφ
        exact hφ'.comp (x+x₀) hc
      have hmax' : IsLocalMax (u-ψ) (x+x₀) := by
        have hc : ContinuousAt (fun z : V=>z-x₀) (x+x₀) := (continuous_id.sub continuous_const).continuousAt
        have hh' : IsLocalMax (v-φ) ((x+x₀)-x₀) := by simpa using hmax
        have hh := hh'.comp_continuous (g:=fun z : V=>z-x₀) (b:=x+x₀) hc
        have he : (v-φ) ∘ (fun z : V=>z-x₀)=u-ψ := by
          funext z
          simp [v,ψ,Function.comp_def]
        rwa [he] at hh
      have he := hupper ψ (x+x₀) (hφmap x hx) hψ hmax'
      have hΔ : (Δ ψ) (x+x₀)=(Δ φ) x := by
        have hfun : ψ=fun z=>φ (z+-x₀) := by funext z; simp [ψ,sub_eq_add_neg]
        rw [hfun,InnerProductSpace.laplacian_comp_add_const]
        simp
      rwa [hΔ] at he)
    (fun φ x hx hφ hmin=>by
      let ψ := fun z=>φ (z-x₀)
      have hψ : ContDiffAt ℝ 2 ψ (x+x₀) := by
        have hc : ContDiffAt ℝ 2 (fun z : V=>z-x₀) (x+x₀) := contDiffAt_id.sub contDiffAt_const
        have hφ' : ContDiffAt ℝ 2 φ ((x+x₀)-x₀) := by simpa using hφ
        exact hφ'.comp (x+x₀) hc
      have hmin' : IsLocalMin (u-ψ) (x+x₀) := by
        have hc : ContinuousAt (fun z : V=>z-x₀) (x+x₀) := (continuous_id.sub continuous_const).continuousAt
        have hh' : IsLocalMin (v-φ) ((x+x₀)-x₀) := by simpa using hmin
        have hh := hh'.comp_continuous (g:=fun z : V=>z-x₀) (b:=x+x₀) hc
        have he : (v-φ) ∘ (fun z : V=>z-x₀)=u-ψ := by
          funext z
          simp [v,ψ,Function.comp_def]
        rwa [he] at hh
      have he := hlower ψ (x+x₀) (hφmap x hx) hψ hmin'
      have hΔ : (Δ ψ) (x+x₀)=(Δ φ) x := by
        have hfun : ψ=fun z=>φ (z+-x₀) := by funext z; simp [ψ,sub_eq_add_neg]
        rw [hfun,InnerProductSpace.laplacian_comp_add_const]
        simp
      rwa [hΔ] at he)
  have huc : ContDiffAt ℝ 2 u x₀ := by
    have hc : ContDiffAt ℝ 2 (fun z : V=>z-x₀) x₀ := contDiffAt_id.sub contDiffAt_const
    have hv' : ContDiffAt ℝ 2 v (x₀-x₀) := by simpa using hp.1
    have hh := hv'.comp (f:=fun z : V=>z-x₀) x₀ hc
    have he : v ∘ (fun z : V=>z-x₀)=u := by funext z; simp [v,Function.comp_def]
    rwa [he] at hh
  have hΔ := hp.2
  change (Δ (fun x=>u (x+x₀))) 0=0 at hΔ
  rw [InnerProductSpace.laplacian_comp_add_const,zero_add] at hΔ
  exact ⟨huc,hΔ⟩

theorem viscosity_harmonic_interior (y₀ : UnitSphere V) (u : V→ℝ) (x₀ : V) (R : ℝ)
    (hu : ContinuousOn u (closedBall x₀ R))
    (hupper : ∀ (φ : V→ℝ) (x : V),x∈ball x₀ R→ContDiffAt ℝ 2 φ x→
      IsLocalMax (u-φ) x→0≤(Δ φ) x)
    (hlower : ∀ (φ : V→ℝ) (x : V),x∈ball x₀ R→ContDiffAt ℝ 2 φ x→
      IsLocalMin (u-φ) x→(Δ φ) x≤0) :
    ∀ x∈ball x₀ R,ContDiffAt ℝ 2 u x ∧ (Δ u) x=0 := by
  intro x hx
  let r := (R-dist x x₀)/2
  have hr : 0<r := by have hh : dist x x₀<R := hx; dsimp [r]; linarith
  have hsub : closedBall x r⊆closedBall x₀ R := by
    intro z hz
    have hh : dist z x≤r := hz
    have hx' : dist x x₀<R := hx
    change dist z x₀≤R
    dsimp [r] at hh
    linarith [dist_triangle z x x₀]
  have hsub' : ball x r⊆ball x₀ R := by
    intro z hz
    have hh : dist z x<r := hz
    have hx' : dist x x₀<R := hx
    change dist z x₀<R
    dsimp [r] at hh
    linarith [dist_triangle z x x₀]
  exact viscosity_harmonic_regular_at y₀ u x r hr (hu.mono hsub)
    (fun φ z hz=>hupper φ z (hsub' hz)) (fun φ z hz=>hlower φ z (hsub' hz))

end Brezis
