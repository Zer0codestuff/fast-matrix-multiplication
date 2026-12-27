import Kreiss.Resolvent

noncomputable section
namespace Kreiss
open Finset
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem jordan_exists {n : ℕ} (dim : Module.finrank ℂ E = n+1) :
    ∃ J : E →L[ℂ] E, J^(n+1) = 0 ∧ J^n ≠ 0 := by
  let b := Module.finBasisOfFinrankEq ℂ E dim
  let v : ℕ → E := fun i => if h : i < n+1 then b ⟨i,h⟩ else 0
  let J := LinearMap.toContinuousLinearMap (b.constr ℂ fun i => v (i.val+1))
  have step (i : ℕ) : J (v i) = v (i+1) := by
    by_cases hi : i < n+1
    · change (b.constr ℂ fun j => v (j.val+1)) (v i) = _
      rw [show v i = b ⟨i,hi⟩ from dite_eq_left hi, b.constr_basis]
    · simp only [v, dite_eq_right hi, dite_eq_right (show ¬ i+1 < n+1 by omega), map_zero]
  have orbit (k i : ℕ) : (J^k) (v i) = v (i+k) := by
    induction k with
    | zero => rw [pow_zero, add_zero]; rfl
    | succ k ih =>
      rw [pow_succ']
      change J ((J^k) (v i)) = _
      rw [ih, step, Nat.add_assoc]
  refine ⟨J, ?_, ?_⟩
  · have he : (J^(n+1)).toLinearMap = 0 := by
      apply b.ext
      intro i
      change (J^(n+1)) (b i) = 0
      rw [show b i = v i.val by simp only [v, dite_eq_left i.isLt], orbit]
      exact dite_eq_right (by omega)
    exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun he x
  · intro h
    have hh := orbit n 0
    rw [h, zero_add, show v n = b ⟨n,by omega⟩ from dite_eq_left (by omega)] at hh
    exact b.ne_zero _ hh.symm

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

private theorem scaleBound (J : B) (n : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    t * nilBound ((t:ℂ) • J) (n+1) ≤
      t^n * (nilBound J n + t * (1/Cstar (n+1) * ‖J^n‖)) := by
  have ht0 : 0 ≤ t := by linarith
  unfold nilBound
  rw [sum_range_succ, mul_add, mul_add, mul_sum, mul_sum]
  simp only [smul_pow, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
  refine add_le_add (sum_le_sum fun i hi => ?_) (le_of_eq (by ring))
  have h := pow_le_pow_right₀ ht (show i+1 ≤ n from mem_range.mp hi)
  calc
    _ = t^(i+1) * (1/Cstar (i+1) * ‖J^i‖) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h
      (mul_nonneg (one_div_nonneg.mpr (Cstar_pos _).le) (norm_nonneg _))

theorem sharp_scale {J : B} {n : ℕ} (hJ : J^(n+1) = 0) (hn : J^n ≠ 0)
    {c : ℝ} (hc : c < Cstar (n+1)) :
    ∃ A : B, FiniteK A ∧ c * K A < ‖A^n‖ := by
  let d := max c 0
  have hd : 0 ≤ d := le_max_right _ _
  have hd' : d < Cstar (n+1) := max_lt hc (Cstar_pos _)
  let a := ‖J^n‖ - d * (1/Cstar (n+1) * ‖J^n‖)
  have ha : 0 < a := by
    have h := mul_lt_mul_of_pos_right (div_lt_one (Cstar_pos _) |>.mpr hd') (norm_pos_iff.mpr hn)
    dsimp [a]
    rw [div_eq_mul_inv, mul_assoc] at h
    rw [one_div]
    linarith
  obtain ⟨t, ht⟩ := exists_gt (max 1 (d * nilBound J n / a))
  have ht0 : 1 < t := (le_max_left _ _).trans_lt ht
  have htpos : 0 < t := by linarith
  have hlarge := (div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt ht)
  let A := (t:ℂ) • J
  obtain ⟨hfin, hb⟩ := nilpotent_bound (show A^(n+1) = 0 by simp [A, smul_pow, hJ])
  refine ⟨A, hfin, lt_of_le_of_lt (mul_le_mul (le_max_left c 0) hb (K_nonneg hfin) hd) ?_⟩
  apply lt_of_mul_lt_mul_left _ htpos.le
  rw [mul_left_comm]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (scaleBound J n ht0.le) hd) ?_
  rw [show ‖A^n‖ = t^n * ‖J^n‖ by simp [A, smul_pow, norm_smul, norm_pow, abs_of_pos htpos]]
  dsimp [a] at hlarge
  linarith only [mul_lt_mul_of_pos_left hlarge (pow_pos htpos n)]

/-- No smaller constant works, even for nilpotents in the given norm. -/
theorem theorem_1b {n : ℕ} (hn : 1 ≤ n) (dim : Module.finrank ℂ E = n)
    {c : ℝ} (hc : c < Cstar n) :
    ∃ A : E →L[ℂ] E, FiniteK A ∧ c * K A < ‖A^(n-1)‖ := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨J, hj, hj'⟩ := jordan_exists dim
    exact sharp_scale hj hj' hc
end Kreiss
