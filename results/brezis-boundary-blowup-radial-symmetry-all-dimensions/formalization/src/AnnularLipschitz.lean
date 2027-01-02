import AnnularPrimitiveSmall

open Filter Set Finset MeasureTheory Measure Metric
open scoped Topology BigOperators InnerProductSpace Laplacian
namespace Brezis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

attribute [local irreducible] Module.finrank Laplacian.laplacian stdOrthonormalBasis

/-- Uniform Bernstein estimate converted to a common true Lipschitz
    constant on the smaller ball. -/
theorem annular_uniform_lipschitz (u : V→ℝ) (F f : ℝ→ℝ) (ε : ℝ)
    (hε : 0≤ε) (hε1 : ε≤1)
    (hf : Continuous f) (hF : ∀ t,HasDerivAt F (f t) t)
    (hPDE : ∀ x∈closedBall (0:V) 2,ContDiffAt ℝ 2 u x ∧
        (Δ u) x=f (u x) ∧ 0≤f (u x))
    (hFu : ∀ x∈closedBall (0:V) 2,0≤F (u x) ∧ F (u x)≤ε)
    (hsize : ∀ x∈closedBall (0:V) 2,|u x|≤3) :
    ∀ x∈closedBall (0:V) 1,∀ y∈closedBall (0:V) 1,
      |u x-u y|≤Real.sqrt (8*(1024+32*(Module.finrank ℝ V:ℝ))*6^2+2)*‖x-y‖ := by
  let L2 := 8*(1024+32*(Module.finrank ℝ V:ℝ))*6^2+2
  have hn : 0≤(Module.finrank ℝ V:ℝ) := Nat.cast_nonneg _
  have hL2 : 0≤L2 := by dsimp [L2]; positivity
  have hderiv : ∀ x∈closedBall (0:V) 1,‖fderiv ℝ u x‖≤Real.sqrt L2 := by
    intro x hx
    have hsub : closedBall x 1⊆closedBall (0:V) 2 := by
      intro z hz
      have hx' : ‖x‖≤1 := by simpa [mem_closedBall,dist_zero_right] using hx
      have hz' : ‖z-x‖≤1 := by simpa [mem_closedBall,dist_eq_norm] using hz
      have ht := norm_add_le (z-x) x
      rw [sub_add_cancel] at ht
      simpa [mem_closedBall,dist_zero_right] using (show ‖z‖≤2 by linarith)
    have hG := local_bernstein_gradient_ball u F f x 1 (-9) 6 ε (by norm_num) (by norm_num) hε
      (fun z hz=>(hPDE z (hsub hz)).1) hf hF
      (fun z hz=>(hPDE z (hsub hz)).2.1) (fun z hz=>(hPDE z (hsub hz)).2.2)
      (fun z hz=>hFu z (hsub hz))
      (fun z hz=>by
        have h := abs_le.mp (hsize z (hsub hz))
        constructor <;> linarith [h.1,h.2])
    rw [gradientSquare_eq_norm_gradient] at hG
    have hG' : ‖gradient u x‖≤Real.sqrt L2 := by
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt hL2]
      dsimp [L2]
      norm_num at hG ⊢
      linarith
    have hnorm : ‖gradient u x‖=‖fderiv ℝ u x‖ := by
      unfold gradient
      exact LinearIsometryEquiv.norm_map _ _
    rwa [←hnorm]
  intro x hx y hy
  have hsub : closedBall (0:V) 1⊆closedBall (0:V) 2 := closedBall_subset_closedBall (by norm_num)
  have he := (convex_closedBall (0:V) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz=>(hPDE z (hsub hz)).1.differentiableAt (by norm_num)) hderiv hy hx
  simpa only [Real.norm_eq_abs,L2] using he

end Brezis
