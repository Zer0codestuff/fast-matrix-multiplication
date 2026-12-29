import SecantThreshold.Annihilator
import Mathlib.Analysis.Complex.Exponential

noncomputable section
namespace SecantThreshold
open SecantDegree Filter

private theorem growth_multichoose (N t b : ℕ) (hN : 0 < N) (h : 256*(b+t) ≤ N) :
    256^b * (N+t-1).choose t ≤ (N+(b+t)-1).choose (b+t) := by
  induction b with
  | zero => simp
  | succ b ih =>
    specialize ih (by omega)
    rw [pow_succ', mul_assoc]
    apply (Nat.mul_le_mul_left 256 ih).trans
    let j := b+t
    have le : 256*(j+1) ≤ N+j := by unfold j;omega
    have eq := Nat.add_one_mul_choose_eq (N+j-1) j
    rw [Nat.sub_add_cancel (by omega)] at eq
    rw [show b.succ+t = j+1 by unfold j;omega,show N+(j+1)-1=N+j by omega]
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
    calc
      _ = 256*(j+1)*(N+j-1).choose j := by unfold j; simp only [Nat.succ_eq_add_one]; ring
      _ ≤ _ := (Nat.mul_le_mul_right _ le).trans_eq eq

theorem cubic_gap (b t : ℕ) (hb : 0 < b) (h : 256*(b+t) ≤ b^3) :
    (b+b-1).choose b ^ 3 * (b^3+t-1).choose t < (b^3+(b+t)-1).choose (b+t) := by
  have hc : (b+b-1).choose b ≤ 4^b := by
    refine (Nat.choose_le_two_pow _ _).trans ?_
    rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : (b+b-1).choose b ^ 3 < 256^b := by
    apply (Nat.pow_le_pow_left hc 3).trans_lt
    rw [← pow_mul, mul_comm b, pow_mul]
    exact Nat.pow_lt_pow_left (by decide) hb.ne'
  have hn : 0 < b^3 := by positivity
  exact (Nat.mul_lt_mul_of_pos_right he (Nat.choose_pos (by omega))).trans_le
    (growth_multichoose _ _ _ hn h)

/-- The real estimate in Section 8, specialized to d = b. -/
theorem exponential_ratio (b : ℕ) (hb : 0 < b) :
    (Real.exp 1 ^ 3 * (1 + (b : ℝ)/b)^3 * (↑(b^3/256 : ℕ) : ℝ) / (b : ℝ)^3)^b < 1 := by
  have he : Real.exp 1 ≤ 3 := by
    have := Real.exp_bound' (x := 1) zero_le_one le_rfl (n := 2) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at this
    linarith
  have le : 256*(↑(b^3/256 : ℕ) : ℝ) ≤ (b : ℝ)^3 := by
    exact_mod_cast Nat.mul_div_le (b^3) 256
  apply pow_lt_one₀ (by positivity) _ hb.ne'
  rw [div_self (by positivity : (b : ℝ) ≠ 0),div_lt_iff₀ (by positivity)]
  have he' : Real.exp 1 ^ 3 ≤ (3 : ℝ)^3 := by gcongr
  linarith only [mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (b^3/256)),le,
    (by positivity : 0 < (b : ℝ)^3)]

theorem cubic_obstruction (b : ℕ) (hb : 16 ≤ b) :
    ∃ f : Form (cube b) (Fin (b^3/256)), Diag Finset.univ f ∧ f ≠ 0 ∧ Killed b f := by
  have h : b ≤ b^3/256 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    have hs : 256 ≤ b^2 := by nlinarith
    rw [pow_succ',mul_comm b 256,mul_comm b (b^2)]
    exact Nat.mul_le_mul_right b hs
  have e : b+(b^3/256-b) = b^3/256 := Nat.add_sub_of_le h
  have gap := cubic_gap b (b^3/256-b) (by omega) (by rw [e];exact Nat.mul_div_le _ _)
  have hh := annihilator_of_dimension_gap _ _ _ gap
  rwa [e] at hh
end SecantThreshold
