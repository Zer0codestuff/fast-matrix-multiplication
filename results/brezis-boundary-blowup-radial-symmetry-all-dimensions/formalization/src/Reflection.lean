import BrezisPrelude

open scoped InnerProductSpace
namespace Brezis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual reflection in the plane with unit normal e and signed height h. -/
noncomputable def reflect (e : E) (h : ℝ) (x : E) : E :=
  x - (2*(⟪e,x⟫_ℝ-h)) • e

/-- Exact reflection radial-gap identity in arbitrary dimension. -/
theorem reflection_radial_gap (e x : E) (h : ℝ) (he : ‖e‖ = 1) :
    ‖x‖^2-‖reflect e h x‖^2 = 4*h*(⟪e,x⟫_ℝ-h) := by
  unfold reflect
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm x e, norm_smul, he, mul_one,
    Real.norm_eq_abs, sq_abs]
  ring

/-- In particular, central reflections preserve the Euclidean radius. -/
theorem central_reflect_norm (e x : E) (he : ‖e‖ = 1) : ‖reflect e 0 x‖ = ‖x‖ := by
  have h := reflection_radial_gap e x 0 he
  have h1 := norm_nonneg x
  have h2 := norm_nonneg (reflect e 0 x)
  nlinarith

/-- Two points of equal radius are related by one actual central reflection. -/
theorem reflection_between_equal_radii (x y : E) (hr : ‖x‖ = ‖y‖) (hxy : x ≠ y) :
    ∃ e : E, ‖e‖ = 1 ∧ reflect e 0 x = y := by
  have hp : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let e := (‖x-y‖)⁻¹ • (x-y)
  have he : ‖e‖ = 1 := by
    dsimp [e]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hp.ne']
  have hproj : ⟪e,x⟫_ℝ = ‖x-y‖/2 := by
    dsimp [e]
    rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq]
    have h := norm_sub_sq_real x y
    rw [← hr] at h
    rw [real_inner_comm x y]
    field_simp [hp.ne']
    nlinarith
  refine ⟨e, he, ?_⟩
  unfold reflect
  rw [hproj, sub_zero]
  dsimp [e]
  rw [smul_smul, show 2*(‖x-y‖/2)*(‖x-y‖)⁻¹ = 1 by field_simp [hp.ne'], one_smul]
  abel

/-- Once moving planes proves invariance under all central reflections, this
    gives the actual radial equality on the entire open ball. -/
theorem radial_of_central_reflections (u : E → ℝ)
    (h : ∀ e : E, ‖e‖ = 1 → ∀ x : E, ‖x‖ < 1 → u (reflect e 0 x) = u x) :
    ∀ x y : E, ‖x‖ < 1 → ‖x‖ = ‖y‖ → u x = u y := by
  intro x y hx hr
  by_cases hxy : x = y
  · rw [hxy]
  · obtain ⟨e, he, hey⟩ := reflection_between_equal_radii x y hr hxy
    exact (h e he x hx).symm.trans (congrArg u hey)

end Brezis
