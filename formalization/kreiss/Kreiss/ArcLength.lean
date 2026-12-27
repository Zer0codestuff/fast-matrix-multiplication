import Kreiss.Mean

noncomputable section
namespace Kreiss
open Complex Polynomial Metric Real

def curve (g : ℂ → ℂ) (d : ℕ) (θ : ℝ) :=
  circleMap 0 1 (d/2 * θ) * g (circleMap 0 1 θ)

/-- Length of the parametrized curve, computed by integrating its speed. -/
def arcLength (g : ℂ → ℂ) (d : ℕ) : ℝ :=
  ∫ θ in (0:ℝ)..2*π, ‖deriv (curve g d) θ‖

def boundaryMax (g : ℂ → ℂ) := sSup ((fun w => ‖g w‖) '' sphere 0 1)

theorem speed_eq (g : ℂ → ℂ) (d : ℕ) (θ : ℝ)
    (hg : DifferentiableAt ℂ g (circleMap 0 1 θ)) :
    ‖deriv (curve g d) θ‖ = ‖shifted g d (circleMap 0 1 θ)‖ := by
  have ha := (hasDerivAt_circleMap 0 1 (d/2*θ)).scomp θ
    ((hasDerivAt_id' θ).const_mul ((d:ℝ)/2))
  have hb := hg.hasDerivAt.comp θ (hasDerivAt_circleMap 0 1 θ)
  have he : deriv (curve g d) θ =
      circleMap 0 1 (d/2*θ) * I * shifted g d (circleMap 0 1 θ) := by
    refine (ha.fun_mul hb).deriv.trans ?_
    simp only [Function.comp_apply, Complex.real_smul, ofReal_mul, ofReal_div, ofReal_natCast,
      ofReal_ofNat, ofReal_one, shifted, D]
    ring
  rw [he, norm_mul, norm_mul, norm_circleMap_zero, abs_one, norm_I, one_mul, one_mul]

theorem length_eq (g : ℂ → ℂ) (d : ℕ) (hg : ∀ w : ℂ, ‖w‖ = 1 → DifferentiableAt ℂ g w) :
    arcLength g d = 2*π * Avg (fun w => ‖shifted g d w‖) := by
  rw [Avg, circleAverage_def, smul_eq_mul, mul_inv_cancel_left₀ (by positivity : 2*π ≠ 0)]
  apply intervalIntegral.integral_congr
  intro θ _
  exact speed_eq g d θ (hg _ (by simp))

theorem Regular.rat_da {Q : ℂ[X]} (hq : Regular Q) (P : ℂ[X]) {w : ℂ} (hw : ‖w‖ = 1) :
    DifferentiableAt ℂ (rat P Q) w :=
  ((P.hasDerivAt w).div (Q.hasDerivAt w) (hq w hw.le)).differentiableAt

theorem Regular.rat_max_le {Q : ℂ[X]} (hq : Regular Q) (P : ℂ[X]) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖rat P Q w‖ ≤ boundaryMax (rat P Q) := by
  have hc : ContinuousOn (fun z => ‖rat P Q z‖) (sphere 0 1) := fun z hz =>
    (hq.rat_da P (mem_sphere_zero_iff_norm.mp hz)).continuousAt.norm.continuousWithinAt
  exact le_csSup ((isCompact_sphere _ _).bddAbove_image hc) ⟨w, mem_sphere_zero_iff_norm.mpr hw, rfl⟩

theorem shifted_scale (a : ℂ) {g : ℂ → ℂ} (d : ℕ) {w : ℂ} (hg : DifferentiableAt ℂ g w) :
    shifted (fun z => a*g z) d w = a * shifted g d w := by
  rw [shifted, D, (hg.hasDerivAt.const_mul a).deriv, shifted, D]
  ring

theorem theorem_3 {P Q : ℂ[X]} {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) (hp : P.natDegree ≤ m)
    (hd : Q.natDegree ≤ n) (hq : Regular Q) :
    arcLength (rat P Q) (n-m) ≤ π * (n + (m:ℝ)) * boundaryMax (rat P Q) := by
  rw [length_eq _ _ (fun _ hw => hq.rat_da P hw)]
  let M := boundaryMax (rat P Q)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hq.rat_max_le P (w := 1) (by simp))
  have hbound (t : ℝ) (ht : M < t) :
      2 * Avg (fun w => ‖shifted (rat P Q) (n-m) w‖) ≤ ((n:ℝ)+m)*t := by
    have ht0 := hM.trans_lt ht
    let S := C (t:ℂ)⁻¹ * P
    have hs : rat S Q = fun w => (t:ℂ)⁻¹ * rat P Q w := by
      ext w
      simp [S, rat, mul_div_assoc]
    have hg (w : ℂ) (hw : ‖w‖ = 1) : ‖rat S Q w‖ ≤ 1 := by
      rw [hs, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
        inv_mul_le_iff₀ ht0, mul_one]
      exact (hq.rat_max_le P hw).trans ht.le
    have hs' : S.natDegree ≤ m := (natDegree_C_mul_le _ _).trans hp
    have hh := proposition_8 hn hm hs' hd hq hg
    have hc : (inside S).card ≤ m :=
      (Multiset.card_le_card (Multiset.filter_le _ _)).trans ((card_roots' S).trans hs')
    have he : Avg (fun w => ‖shifted (rat S Q) (n-m) w‖) =
        t⁻¹ * Avg (fun w => ‖shifted (rat P Q) (n-m) w‖) := by
      rw [← avg_mul]
      apply circleAverage_congr_sphere
      intro w hw
      have hw' : ‖w‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hw
      simp only [hs, shifted_scale _ _ (hq.rat_da P hw'), norm_mul, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    rw [he, mul_left_comm, inv_mul_le_iff₀ ht0] at hh
    rw [mul_comm _ t]
    exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add_right (by exact_mod_cast hc) _) ht0.le)
  have hn' : 0 < (n:ℝ) + m := by positivity
  have hh : 2 * Avg (fun w => ‖shifted (rat P Q) (n-m) w‖) ≤ ((n:ℝ)+m)*M := by
    rw [← div_le_iff₀' hn']
    exact le_of_forall_gt_imp_ge_of_dense fun t ht => (div_le_iff₀' hn').mpr (hbound t ht)
  change _ ≤ π * _ * M
  linarith only [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]

theorem theorem_3_attained {n m : ℕ} (hm : m ≤ n) :
    arcLength (fun z => z^m) (n-m) = π * (n + (m:ℝ)) := by
  rw [length_eq _ _ (fun w _ => ((hasDerivAt_id' w).fun_pow m).differentiableAt)]
  have he : Avg (fun w => ‖shifted (fun z => z^m) (n-m) w‖) = ((n:ℝ)+m)/2 := by
    apply circleAverage_const_on_circle
    intro w hw
    have hw' : ‖w‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hw
    have he : shifted (fun z => z^m) (n-m) w = ((((n:ℝ)+m)/2:ℝ):ℂ) * w^m := by
      rw [shifted, D, ((hasDerivAt_id' w).fun_pow m).deriv, Nat.cast_sub hm]
      push_cast
      cases m with
      | zero => simp
      | succ k => rw [Nat.succ_sub_one, pow_succ]; push_cast; ring
    rw [he, norm_mul, norm_pow, hw', one_pow, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [he]
  ring
end Kreiss
