import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.Dual

/-!
# Modulus of Convexity and Hilbert Space Specialization

Genuine Clarkson modulus of convexity `HasModulusOfConvexity E ε δ`, its Hilbert space
lower bound `δ(ε) ≥ ε² / 8` via the parallelogram law, transfer to the Hilbert dual via
the Fréchet-Riesz isometry, and the norm-drop inequality used in the induction step of
Proposition 2.
-/

noncomputable section

namespace Nikolski

/-- `HasModulusOfConvexity E ε δ` asserts that the unit sphere of `E` has modulus of convexity
at least `δ` at separation `ε`: whenever `‖a‖ = 1`, `‖b‖ = 1`, and `ε ≤ ‖a - b‖`, we have
`‖a + b‖ ≤ 2 - 2 * δ`. -/
def HasModulusOfConvexity (E : Type*) [SeminormedAddCommGroup E] (ε δ : ℝ) : Prop :=
  ∀ a b : E, ‖a‖ = 1 → ‖b‖ = 1 → ε ≤ ‖a - b‖ → ‖a + b‖ ≤ 2 - 2 * δ

theorem HasModulusOfConvexity.mono {E : Type*} [SeminormedAddCommGroup E] {ε δ δ' : ℝ}
    (h : HasModulusOfConvexity E ε δ) (hle : δ' ≤ δ) :
    HasModulusOfConvexity E ε δ' := by
  intro a b ha hb hsep
  exact (h a b ha hb hsep).trans (by linarith)

/-- In any complex inner product space, the parallelogram law yields `δ(ε) ≥ ε² / 8`. -/
theorem hilbert_modulusOfConvexity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ε : ℝ} (hε0 : 0 ≤ ε) (_hε2 : ε ≤ 2) :
    HasModulusOfConvexity H ε (ε ^ 2 / 8) := by
  intro a b ha hb hsep
  have hpar := parallelogram_law_with_norm (𝕜 := ℂ) a b
  rw [ha, hb] at hpar
  have hsep2 : ε ^ 2 ≤ ‖a - b‖ * ‖a - b‖ := by nlinarith [norm_nonneg (a - b)]
  have hsum2 : ‖a + b‖ ^ 2 ≤ (2 - 2 * (ε ^ 2 / 8)) ^ 2 := by nlinarith
  have hrhs0 : 0 ≤ 2 - 2 * (ε ^ 2 / 8) := by nlinarith
  nlinarith [norm_nonneg (a + b)]

/-- Transfer of `HasModulusOfConvexity` along any additive isometry (in particular, the
Fréchet-Riesz map on a Hilbert space). -/
theorem hilbert_dual_modulusOfConvexity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ε : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2) :
    HasModulusOfConvexity (StrongDual ℂ H) ε (ε ^ 2 / 8) := by
  intro a b ha hb hsep
  let e := InnerProductSpace.toDual ℂ H
  let a' : H := e.symm a
  let b' : H := e.symm b
  have ha' : ‖a'‖ = 1 := by simp [a', ha]
  have hb' : ‖b'‖ = 1 := by simp [b', hb]
  have hsep' : ε ≤ ‖a' - b'‖ := by
    have hmap : a' - b' = e.symm (a - b) := (map_sub e.symm a b).symm
    rw [hmap, e.symm.norm_map]
    exact hsep
  have hsum : ‖a + b‖ = ‖a' + b'‖ := by
    have hmap : a' + b' = e.symm (a + b) := (map_add e.symm a b).symm
    rw [hmap, e.symm.norm_map]
  rw [hsum]
  exact hilbert_modulusOfConvexity hε0 hε2 a' b' ha' hb' hsep'

/-- Core gain inequality: if `u₁ = ‖w₁‖ ≤ ‖w_f‖ = u_f` and the normalized vectors are
separated by at least `ε`, then `‖w₁ + w_f‖ ≤ u₁ + u_f - 2 σ u₁`. -/
theorem convexity_sum_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε σ : ℝ} (hconv : HasModulusOfConvexity E ε σ)
    {w₁ wf : E} (hu₁ : 0 < ‖w₁‖) (hle : ‖w₁‖ ≤ ‖wf‖)
    (hsep : ε ≤ ‖(‖w₁‖⁻¹ : ℝ) • w₁ - (‖wf‖⁻¹ : ℝ) • wf‖) :
    ‖w₁ + wf‖ ≤ ‖w₁‖ + ‖wf‖ - 2 * σ * ‖w₁‖ := by
  have huf : 0 < ‖wf‖ := hu₁.trans_le hle
  set a : E := (‖w₁‖⁻¹ : ℝ) • w₁
  set b : E := (‖wf‖⁻¹ : ℝ) • wf
  have ha : ‖a‖ = 1 := by
    simp only [a, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu₁),
      inv_mul_cancel₀ hu₁.ne']
  have hb : ‖b‖ = 1 := by
    simp only [b, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr huf),
      inv_mul_cancel₀ huf.ne']
  have hab : ‖a + b‖ ≤ 2 - 2 * σ := hconv a b ha hb hsep
  have hdecomp : w₁ + wf = ‖w₁‖ • (a + b) + (‖wf‖ - ‖w₁‖) • b := by
    simp only [a, b, smul_add, smul_smul]
    rw [mul_inv_cancel₀ hu₁.ne', one_smul, add_assoc, ← add_smul]
    have hcoeff : ‖w₁‖ * ‖wf‖⁻¹ + (‖wf‖ - ‖w₁‖) * ‖wf‖⁻¹ = 1 := by
      field_simp [huf.ne']
      ring
    rw [hcoeff, one_smul]
  rw [hdecomp]
  have h1 : ‖‖w₁‖ • (a + b)‖ ≤ ‖w₁‖ * (2 - 2 * σ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu₁]
    exact mul_le_mul_of_nonneg_left hab hu₁.le
  have h2 : ‖(‖wf‖ - ‖w₁‖) • b‖ = ‖wf‖ - ‖w₁‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle), hb, mul_one]
  linarith [norm_add_le (‖w₁‖ • (a + b)) ((‖wf‖ - ‖w₁‖) • b)]

end Nikolski
