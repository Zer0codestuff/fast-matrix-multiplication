import ViscosityHarmonicInterior

open Filter Set MeasureTheory Measure Metric Finset
open scoped Topology InnerProductSpace Laplacian BigOperators Convolution
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

/-- The actual uniform small-primitive semilinear limit is a classical
    harmonic field at every interior point; this combines the genuine
    noncritical and critical viscosity tests with the exact Poisson
    and radial mollifier regularity argument. -/
theorem smallPrimitive_harmonic_limit (u : V→ℝ)
    (uSeq : ℕ→V→ℝ) (F f : ℕ→ℝ→ℝ) (ε : ℕ→ℝ)
    (s₀ B R : ℝ) (x₀ : V) (hR : 0<R) (hB : s₀≤B)
    (huc : ContinuousOn u (closedBall x₀ R))
    (hu : ∀ j (x:V),x∈closedBall x₀ R→ContDiffAt ℝ 2 (uSeq j) x)
    (hf : ∀ j,Continuous (f j)) (hF : ∀ j t,HasDerivAt (F j) (f j t) t)
    (hPDE : ∀ j (x:V),x∈closedBall x₀ R→(Δ (uSeq j)) x=f j (uSeq j x))
    (hfn : ∀ j (x:V),x∈closedBall x₀ R→0≤f j (uSeq j x))
    (hrange : ∀ j (x:V),x∈closedBall x₀ R→uSeq j x∈Icc s₀ B)
    (hFbound : ∀ j (t:ℝ),t∈Icc s₀ B→0≤F j t ∧ F j t≤ε j)
    (happrox : ∀ δ ζ : ℝ,0<δ→0<ζ→∃ j,
      (∀ x∈closedBall x₀ R,|uSeq j x-u x|≤δ) ∧ ε j≤ζ) :
    ∀ x∈ball x₀ R,ContDiffAt ℝ 2 u x ∧ (Δ u) x=0 := by
  obtain ⟨y,hy⟩ := exists_ne (0:V)
  let e := ‖y‖⁻¹ • y
  have he : ‖e‖=1 := by
    dsimp [e]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy)),
      inv_mul_cancel₀ (norm_pos_iff.mpr hy).ne']
  let y₀ : UnitSphere V := ⟨e,by simpa [mem_sphere,dist_zero_right] using he⟩
  apply viscosity_harmonic_interior y₀ u x₀ R huc
  · apply subharmonic_limit_upper u uSeq x₀ R hR huc hu
    · intro j x hx
      rw [hPDE j x hx]
      exact hfn j x hx
    · intro δ hd
      obtain ⟨j,hj,_⟩ := happrox δ 1 hd zero_lt_one
      exact ⟨j,hj⟩
  · exact smallPrimitive_limit_lower u uSeq F f ε s₀ B R x₀ hR hB huc hu hf hF hPDE hfn hrange hFbound happrox

end Brezis
