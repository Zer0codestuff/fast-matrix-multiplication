import PoissonApproximation
import ViscosityComparison
import ReflectionPDE

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

theorem classical_subharmonic_upper_test (H φ : V→ℝ) (x : V)
    (hH : ContDiffAt ℝ 2 H x) (hφ : ContDiffAt ℝ 2 φ x)
    (hΔ : 0≤(Δ H) x) (hmax : IsLocalMax (H-φ) x) : 0≤(Δ φ) x := by
  have hm : IsLocalMin (φ-H) x := by
    show ∀ᶠ y in 𝓝 x,(φ-H) x≤(φ-H) y
    filter_upwards [hmax] with y hy
    change H y-φ y≤H x-φ x at hy
    change φ x-H x≤φ y-H y
    linarith
  have hh := laplacian_nonneg_of_local_min (φ-H) x (hφ.sub hH) hm
  rw [hφ.laplacian_sub hH] at hh
  linarith

theorem classical_harmonic_constant_upper (H : V→ℝ) (x₀ : V) (r c : ℝ)
    (hr : 0<r) (hH : ∀ x∈closedBall x₀ r,ContDiffAt ℝ 2 H x ∧ (Δ H) x=0)
    (hb : ∀ x∈sphere x₀ r,H x≤c) :
    ∀ x∈closedBall x₀ r,H x≤c := by
  have hN : 0<Module.finrank ℝ V := Module.finrank_pos
  simpa only [zero_add] using viscosity_upper_comparison H (fun _=>0) x₀ r c hN hr
    (fun x hx=>(hH x hx).1.continuousAt.continuousWithinAt)
    (fun _ _=>contDiffAt_const)
    (fun _ _=>by simp [InnerProductSpace.laplacian_const])
    (fun φ x hx hφ hm=>classical_subharmonic_upper_test H φ x (hH x (ball_subset_closedBall hx)).1 hφ
      (by rw [(hH x (ball_subset_closedBall hx)).2]) hm)
    (fun x hx=>by simpa using hb x hx)

theorem poissonKernel_center (R : ℝ) (hR : 0<R) (y : UnitSphere V) :
    poissonKernel R (R • (y:V)) 0=1 := by
  unfold poissonKernel inverseRadiusPower
  rw [ballCutoff_value,sub_zero,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),sub_zero,
    zero_sub,norm_neg,unitSphere_scaled_norm R hR.le]
  rw [show R^2=R^(2:ℤ) by simp]
  rw [←zpow_add₀ hR.ne',←zpow_add₀ hR.ne']
  have hz : (Module.finrank ℝ V:ℤ)-2+(2+(-(Module.finrank ℝ V:ℤ)))=0 := by omega
  rw [hz,zpow_zero]

theorem poissonMass_center (y₀ : UnitSphere V) (R : ℝ) (hR : 0<R) :
    poissonMass y₀ R 0=1 := by
  letI : IsProbabilityMeasure (angularProbability y₀) := angularProbability_isProbability y₀
  unfold poissonMass
  simp_rw [poissonKernel_center R hR]
  simp

theorem poissonMass_radial (y₀ : UnitSphere V) (R : ℝ) (x y : V) (hr : ‖x‖=‖y‖) :
    poissonMass y₀ R x=poissonMass y₀ R y := by
  by_cases hxy : x=y
  · rw [hxy]
  · obtain ⟨e,he,hre⟩ := reflection_between_equal_radii x y hr hxy
    have hh := poissonMass_isometry y₀ (centralRefIso e he) R x
    change poissonMass y₀ R (reflect e 0 x)=poissonMass y₀ R x at hh
    rw [hre] at hh
    exact hh.symm

/-- The angular Poisson kernel has exactly unit integral, rigorously
    obtained via finite harmonic approximations and the maximum principle. -/
theorem poissonMass_one (y₀ : UnitSphere V) (R : ℝ) (hR : 0<R) (x : V)
    (hx : ‖x‖<R) : poissonMass y₀ R x=1 := by
  by_cases hzero : x=0
  · rw [hzero,poissonMass_center y₀ R hR]
  let r := ‖x‖
  have hr : 0<r := norm_pos_iff.mpr hzero
  have hrR : r<R := hx
  have hx' : x∈closedBall 0 r := by simp [mem_closedBall,dist_zero_right,r]
  have h0' : (0:V)∈closedBall 0 r := by simp [mem_closedBall,hr.le]
  have hrad : ∀ z∈sphere (0:V) r,poissonMass y₀ R z=poissonMass y₀ R x := by
    intro z hz
    exact poissonMass_radial y₀ R z x (by simpa [mem_sphere,dist_zero_right,r] using hz)
  have he : ∀ ε>0,|poissonMass y₀ R x-1|≤2*ε := by
    intro ε hε
    obtain ⟨H,hH,ha⟩ := poissonIntegral_approx y₀ R r hrR hR (fun _=>1) continuous_const ε hε
    have hclose : ∀ z∈closedBall 0 r,|poissonMass y₀ R z-H z|≤ε := by
      intro z hz
      simpa only [one_mul,poissonMass] using ha z hz
    have hb : ∀ z∈sphere 0 r,H z≤poissonMass y₀ R x+ε := by
      intro z hz
      have hh := (abs_le.mp (hclose z (sphere_subset_closedBall hz))).1
      rw [hrad z hz] at hh
      linarith
    have hupper := classical_harmonic_constant_upper H 0 r (poissonMass y₀ R x+ε) hr hH hb 0 h0'
    have hHneg : ∀ z∈closedBall (0:V) r,ContDiffAt ℝ 2 (-H) z ∧ (Δ (-H)) z=0 := by
      intro z hz
      refine ⟨(hH z hz).1.neg,?_⟩
      have hh := InnerProductSpace.laplacian_smul (-1:ℝ) (hH z hz).1
      change (Δ ((-1:ℝ) • H)) z=(-1:ℝ)*(Δ H) z at hh
      have hfun : -H=(-1:ℝ) • H := by funext z; simp
      rw [hfun,hh,(hH z hz).2,mul_zero]
    have hbneg : ∀ z∈sphere 0 r,(-H) z≤-poissonMass y₀ R x+ε := by
      intro z hz
      have hh := (abs_le.mp (hclose z (sphere_subset_closedBall hz))).2
      rw [hrad z hz] at hh
      change -H z≤_
      linarith
    have hlower := classical_harmonic_constant_upper (-H) 0 r (-poissonMass y₀ R x+ε) hr hHneg hbneg 0 h0'
    have hh := hclose 0 h0'
    rw [poissonMass_center y₀ R hR] at hh
    change -H 0≤_ at hlower
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]
  by_contra hn
  have hp : 0 < |poissonMass y₀ R x-1| := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hh := he (|poissonMass y₀ R x-1|/4) (by positivity)
  linarith

end Brezis
