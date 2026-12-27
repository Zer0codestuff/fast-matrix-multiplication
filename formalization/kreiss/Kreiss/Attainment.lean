import Kreiss.Block

noncomputable section
namespace Kreiss
open Real
namespace Block

theorem residual (n : ℕ) (L : Threshold n) (y : Block n L) {z : ℂ} (hz : 1 < ‖z‖) :
    (‖z‖-1)*‖y‖ ≤ L.val * ‖(algebraMap ℂ (Block n L →L[ℂ] Block n L) z - J n L) y‖ := by
  have hp := zero_lt_one.trans hz
  have hz0 := norm_pos_iff.mp hp
  have hw : ‖z⁻¹‖ < 1 := by rw [norm_inv,inv_lt_one₀ hp]; exact hz
  have hh : (1-‖z⁻¹‖)*‖y‖ ≤ L.val * ‖y - z⁻¹ • (J n L y)‖ :=
    gauge_residual L.property (coord y) hw
  change _ ≤ L.val * ‖z • y - J n L y‖
  rw [show z • y - J n L y = z • (y - z⁻¹ • J n L y) by rw [smul_sub,smul_inv_smul₀ hz0],
    norm_smul]
  rw [norm_inv,show 1-‖z‖⁻¹ = (‖z‖-1)/‖z‖ by field_simp,div_mul_eq_mul_div,
    div_le_iff₀ hp] at hh
  linarith

theorem upper (n : ℕ) (L : Threshold n) : K (J n L) ≤ L.val := by
  apply ciSup_le
  intro z
  have hz := sub_pos.mpr z.property
  have hu := (nilpotent_bound (nil n L)).1.regular z
  have hL := zero_lt_one.trans_le ((one_le_crit n).trans L.property)
  rw [weighted,← le_div_iff₀' hz]
  apply ContinuousLinearMap.opNorm_le_bound (resolvent (J n L) z.val) (div_nonneg hL.le hz.le)
  intro x
  have he := residual n L (resolvent (J n L) z.val x) z.property
  have hh : (algebraMap ℂ (Block n L →L[ℂ] Block n L) z.val - J n L) *
      resolvent (J n L) z.val = 1 := Ring.mul_inverse_cancel _ hu
  have h := DFunLike.congr_fun hh x
  change (algebraMap ℂ (Block n L →L[ℂ] Block n L) z.val - J n L)
    (resolvent (J n L) z.val x) = x at h
  rw [h] at he
  rw [div_mul_eq_mul_div,le_div_iff₀' hz]
  exact he
end Block

/-- The witness is the explicit coordinate norm on Block with the backward Jordan shift. -/
theorem theorem_1c_sharp {n : ℕ} (hn : 2 ≤ n) {L : ℝ} (hL : crit (n-1) ≤ L) :
    let E := Block (n-1) ⟨L,hL⟩
    let A := Block.J (n-1) ⟨L,hL⟩
    Module.finrank ℂ E = n ∧ A^n = 0 ∧ FiniteK A ∧ K A = L ∧ ‖A^(n-1)‖ = Cstar n * L := by
  let l : Threshold (n-1) := ⟨L,hL⟩
  let A := Block.J (n-1) l
  have hd : Module.finrank ℂ (Block (n-1) l) = n := (Block.dim _ _).trans (by omega)
  have he : A^n = 0 := by
    have hh := Block.nil (n-1) l
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hh
  have hf := (nilpotent_bound he).1
  have hl : Cstar n * L ≤ ‖A^(n-1)‖ := by
    have hh := Block.lower (by omega : 1 ≤ n-1) l
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hh
  let := FiniteDimensional.completeSpace ℂ (Block (n-1) l)
  have ha := finite_annihilated A
  rw [hd] at ha
  have hu := pointwise_bound (by omega : 1 ≤ n) ha hf (n-1)
  have hk : K A = L := le_antisymm (Block.upper _ _)
    (le_of_mul_le_mul_left (hl.trans hu) (Cstar_pos n))
  exact ⟨hd,he,hf,hk,le_antisymm (by rwa [hk] at hu) hl⟩

/-- The original statement, now a corollary because `crit (n-1) < 4/e`. -/
theorem theorem_1c {n : ℕ} (hn : 2 ≤ n) {L : ℝ} (hL : 4/exp 1 ≤ L) :
    let E := Block (n-1) ⟨L,(crit_lt _).le.trans hL⟩
    let A := Block.J (n-1) ⟨L,(crit_lt _).le.trans hL⟩
    Module.finrank ℂ E = n ∧ A^n = 0 ∧ FiniteK A ∧ K A = L ∧ ‖A^(n-1)‖ = Cstar n * L :=
  theorem_1c_sharp hn ((crit_lt _).le.trans hL)
end Kreiss
