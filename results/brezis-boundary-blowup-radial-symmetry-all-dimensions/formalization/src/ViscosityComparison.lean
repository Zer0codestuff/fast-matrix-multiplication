import AngularIntegral
import SmallPrimitiveViscosity

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Comparison with an actual classical harmonic function on a closed ball
    by a strict quadratic upper test, without a viscosity existence theorem. -/
theorem viscosity_upper_comparison (u H : V→ℝ) (x₀ : V) (R c : ℝ)
    (hN : 0<Module.finrank ℝ V) (hR : 0<R)
    (hu : ContinuousOn u (closedBall x₀ R))
    (hH : ∀ x∈closedBall x₀ R,ContDiffAt ℝ 2 H x)
    (hΔ : ∀ x∈ball x₀ R,(Δ H) x=0)
    (htest : ∀ (φ : V→ℝ) (x : V),x∈ball x₀ R→ContDiffAt ℝ 2 φ x→
      IsLocalMax (u-φ) x→0≤(Δ φ) x)
    (hb : ∀ x∈sphere x₀ R,u x≤H x+c) :
    ∀ x∈closedBall x₀ R,u x≤H x+c := by
  intro x hx
  by_contra hn
  have hgap : 0<u x-H x-c := by linarith
  let δ := (u x-H x-c)/(2*(R^2+1))
  have hδ : 0<δ := div_pos hgap (by positivity)
  let η := ballCutoff x₀ R
  let φ := H + fun y=>c+δ*η y
  have hφ : ∀ y∈closedBall x₀ R,ContDiffAt ℝ 2 φ y :=
    fun y hy=>(hH y hy).add (contDiffAt_const.add (contDiffAt_const.mul (ballCutoff_contDiffAt x₀ R y)))
  have hc : ContinuousOn (u-φ) (closedBall x₀ R) :=
    hu.sub (fun y hy=>(hφ y hy).continuousAt.continuousWithinAt)
  have he : 0<(u-φ) x := by
    have hh := (ballCutoff_bounds x₀ x R hR hx).2.1
    change η x≤R^2 at hh
    have hmul := mul_le_mul_of_nonneg_left hh hδ.le
    have hd : δ*(2*(R^2+1))=u x-H x-c := by dsimp [δ]; field_simp
    change 0<u x-(H x+(c+δ*η x))
    nlinarith
  obtain ⟨z,hz,hmax⟩ := (isCompact_closedBall x₀ R).exists_isMaxOn
    ⟨x,hx⟩ hc
  have hpos : 0<(u-φ) z := he.trans_le (hmax hx)
  have hzin : z∈ball x₀ R := by
    by_contra hno
    have hd : dist z x₀=R := le_antisymm hz (le_of_not_gt (show ¬dist z x₀<R from hno))
    have hη : η z=0 := by
      rw [show η z=R^2-‖z-x₀‖^2 from ballCutoff_value _ _ _,←dist_eq_norm,hd,sub_self]
    have hb' := hb z (mem_sphere.mpr hd)
    change 0<u z-(H z+(c+δ*η z)) at hpos
    rw [hη] at hpos
    linarith
  have hm : IsLocalMax (u-φ) z := by
    show ∀ᶠ y in 𝓝 z,(u-φ) y≤(u-φ) z
    filter_upwards [closedBall_mem_nhds_of_mem hzin] with y hy
    exact hmax hy
  have hh := htest φ z hzin (hφ z hz) hm
  have hD : (Δ φ) z=-2*δ*(Module.finrank ℝ V:ℝ) := by
    rw [show φ=H+((fun _ : V=>c)+δ • η) by rfl]
    have ha : ContDiffAt ℝ 2 (fun _ : V=>c) z := contDiffAt_const
    have hs : ContDiffAt ℝ 2 (δ • η) z := (ballCutoff_contDiffAt x₀ R z).const_smul δ
    have Hsum := (hH z hz).laplacian_add (ha.add hs)
    change (Δ (H+((fun _ : V=>c)+δ • η))) z=(Δ H) z+(Δ ((fun _ : V=>c)+δ • η)) z at Hsum
    have Hsum2 := ha.laplacian_add hs
    change (Δ ((fun _ : V=>c)+δ • η)) z=(Δ (fun _ : V=>c)) z+(Δ (δ • η)) z at Hsum2
    rw [Hsum,Hsum2,InnerProductSpace.laplacian_const,Pi.zero_apply,zero_add,hΔ z hzin]
    have Hsmul := InnerProductSpace.laplacian_smul δ (ballCutoff_contDiffAt x₀ R z)
    change (Δ (δ • η)) z=δ*(Δ η) z at Hsmul
    rw [Hsmul]
    change 0+δ*(Δ η) z=_
    have hdη : (Δ η) z=-2*(Module.finrank ℝ V:ℝ) := ballCutoff_laplacian x₀ R z
    rw [hdη]
    ring
  rw [hD] at hh
  have hp : 0<(Module.finrank ℝ V:ℝ) := by exact_mod_cast hN
  nlinarith [mul_pos hδ hp]

end Brezis
