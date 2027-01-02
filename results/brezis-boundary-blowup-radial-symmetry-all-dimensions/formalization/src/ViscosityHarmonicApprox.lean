import PoissonBoundary

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

theorem viscosity_lower_comparison (u H : V→ℝ) (x₀ : V) (R c : ℝ)
    (hR : 0<R) (hu : ContinuousOn u (closedBall x₀ R))
    (hH : ∀ x∈closedBall x₀ R,ContDiffAt ℝ 2 H x)
    (hΔ : ∀ x∈ball x₀ R,(Δ H) x=0)
    (htest : ∀ (φ : V→ℝ) (x : V),x∈ball x₀ R→ContDiffAt ℝ 2 φ x→
      IsLocalMin (u-φ) x→(Δ φ) x≤0)
    (hb : ∀ x∈sphere x₀ R,H x-c≤u x) :
    ∀ x∈closedBall x₀ R,H x-c≤u x := by
  have hn : 0<Module.finrank ℝ V := Module.finrank_pos
  have hnegΔ : ∀ (φ : V→ℝ) (x : V),ContDiffAt ℝ 2 φ x→(Δ (-φ)) x=-(Δ φ) x := by
    intro φ x hφ
    have hh := InnerProductSpace.laplacian_smul (-1:ℝ) hφ
    change (Δ ((-1:ℝ) • φ)) x=(-1:ℝ)*(Δ φ) x at hh
    have he : -φ=(-1:ℝ) • φ := by funext z; simp
    rw [he,hh]
    ring
  have hh := viscosity_upper_comparison (-u) (-H) x₀ R c hn hR hu.neg
    (fun x hx=>(hH x hx).neg) (fun x hx=>by rw [hnegΔ H x (hH x (ball_subset_closedBall hx)),hΔ x hx,neg_zero])
    (fun φ x hx hφ hmax=>by
      have hm : IsLocalMin (u-(-φ)) x := by
        show ∀ᶠ y in 𝓝 x,(u-(-φ)) x≤(u-(-φ)) y
        filter_upwards [hmax] with y hy
        change -u y-φ y≤-u x-φ x at hy
        change u x-(-φ x)≤u y-(-φ y)
        linarith
      have he := htest (-φ) x hx hφ.neg hm
      rw [hnegΔ φ x hφ] at he
      linarith) (fun x hx=>by
        change -u x≤-H x+c
        linarith [hb x hx])
  intro x hx
  have h := hh x hx
  change -u x≤-H x+c at h
  linarith

/-- A continuous viscosity harmonic field admits uniform classical harmonic
    approximations on a closed ball, by genuine normalized Poisson boundary
    kernels and strict comparison. -/
theorem viscosity_harmonic_approx_zero (y₀ : UnitSphere V) (u : V→ℝ) (R : ℝ)
    (hR : 0<R) (hu : ContinuousOn u (closedBall 0 R))
    (hupper : ∀ (φ : V→ℝ) (x : V),x∈ball 0 R→ContDiffAt ℝ 2 φ x→
      IsLocalMax (u-φ) x→0≤(Δ φ) x)
    (hlower : ∀ (φ : V→ℝ) (x : V),x∈ball 0 R→ContDiffAt ℝ 2 φ x→
      IsLocalMin (u-φ) x→(Δ φ) x≤0)
    (ε : ℝ) (hε : 0<ε) :
    ∃ H : V→ℝ,(∀ x∈closedBall 0 R,ContDiffAt ℝ 2 H x ∧ (Δ H) x=0) ∧
      ∀ x∈closedBall 0 R,|u x-H x|≤ε := by
  let b := fun y : UnitSphere V=>u (R • (y:V))
  have hb : Continuous b := continuousOn_univ.mp (hu.comp
    (continuous_const.smul continuous_subtype_val).continuousOn
    (fun y _=>by rw [mem_closedBall,dist_zero_right,unitSphere_scaled_norm R hR.le]))
  obtain ⟨ρ,hρ,hbound⟩ := poisson_boundary_approx y₀ R hR b hb (ε/2) (by positivity)
  obtain ⟨H,hH,hclose⟩ := poissonIntegral_approx y₀ ρ R hρ (hR.trans hρ) b hb (ε/2) (by positivity)
  have he : ∀ x∈sphere (0:V) R,|u x-H x|≤ε := by
    intro x hx
    have hn : ‖x‖=R := by simpa [mem_sphere,dist_zero_right] using hx
    have hne : x≠0 := by intro hf; simp [hf] at hn; linarith
    let e := angularDirection y₀ x
    have he' : R • (e:V)=x := by
      rw [show (e:V)=‖x‖⁻¹ • x from angularDirection_nonzero y₀ hne,hn,smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
    have h1 := hbound e
    unfold b at h1
    rw [he'] at h1
    have h2 := hclose x (sphere_subset_closedBall hx)
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2]
  have hN : 0<Module.finrank ℝ V := Module.finrank_pos
  refine ⟨H,hH,?_⟩
  have h₁ := viscosity_upper_comparison u H 0 R ε hN hR hu
    (fun x hx=>(hH x hx).1) (fun x hx=>(hH x (ball_subset_closedBall hx)).2) hupper
    (fun x hx=>by linarith [(abs_le.mp (he x hx)).2])
  have h₂ := viscosity_lower_comparison u H 0 R ε hR hu
    (fun x hx=>(hH x hx).1) (fun x hx=>(hH x (ball_subset_closedBall hx)).2) hlower
    (fun x hx=>by linarith [(abs_le.mp (he x hx)).1])
  intro x hx
  rw [abs_le]
  constructor <;> linarith [h₁ x hx,h₂ x hx]

end Brezis
