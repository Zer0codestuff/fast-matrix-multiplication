import Kreiss.UniformLoss
import Kreiss.Estimates
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace Kreiss
open Real Nat

def weight (m i : ℕ) (r : ℝ) : ℝ := (m.multichoose i : ℝ) * (1-r)^m * r^i

def peak (m i : ℕ) : ℝ :=
  (m.multichoose i : ℝ) * (m:ℝ)^m * (i:ℝ)^i / ((m:ℝ)+i)^(m+i)

theorem weight_le_peak {m i : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) : weight m i r ≤ peak m i := by
  let a := (i:ℝ) / (m+i:ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hm0 : (0:ℝ) < m := by positivity
  have ha' : a < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have he : 1-a = (m:ℝ)/(m+i:ℝ) := by unfold a;field_simp;ring
  have hh : (1-r)^m * r^i ≤ (1-a)^m * a^i := by
    rcases hr.eq_or_lt with h|h
    · rw [← h,zero_pow (by omega : i ≠ 0),mul_zero]
      exact mul_nonneg (pow_nonneg (by linarith) _) (by positivity)
    have h1 := sub_pos.mpr hr'
    have h2 := sub_pos.mpr ha'
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow]
    have hm' := log_le_sub_one_of_pos (div_pos h1 h2)
    have hi' := log_le_sub_one_of_pos (div_pos h ha)
    rw [log_div h1.ne' h2.ne',he] at hm'
    rw [log_div h.ne' ha.ne'] at hi'
    have h3 := mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg m)
    have h4 := mul_le_mul_of_nonneg_left hi' (Nat.cast_nonneg i)
    rw [he]
    unfold a at *
    have hh : (m:ℝ)*((1-r)/(m/(m+i:ℝ))-1) + (i:ℝ)*(r/(i/(m+i:ℝ))-1) = 0 := by
      field_simp
      ring
    linarith
  rw [weight,mul_assoc]
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq ?_
  rw [he,peak]
  unfold a
  rw [div_pow,div_pow,pow_add]
  field_simp

theorem multi_ratio (m i : ℕ) (hm : 0 < m) :
    ((m+1).multichoose i:ℝ)*m = (m.multichoose i:ℝ)*(m+i) := by
  norm_cast
  rw [multichoose_eq,multichoose_eq,show m+1+i-1 = m+i by omega]
  have h := choose_mul_succ_eq (m+i-1) i
  rw [show m+i-1+1 = m+i by omega, Nat.add_sub_cancel] at h
  exact h.symm

theorem ratio_four (m : ℕ) (hm : 1 ≤ m) : (((m:ℝ)+1)/m)^(m+1) ≤ 4 := by
  have hh := bernoulli_lower (m+1) (by omega)
  rw [Nat.cast_add,Nat.cast_one,show 1-1/((m:ℝ)+1) = (m:ℝ)/(m+1) by field_simp; ring,
    div_pow] at hh
  rw [div_pow,div_le_iff₀ (by positivity)]
  rw [div_le_div_iff₀ (by norm_num) (by positivity)] at hh
  linarith

theorem peak_step {m i : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i) :
    peak (m+1) i ≤ peak m i * (4/exp 1) := by
  have he : peak (m+1) i = peak m i * (((m:ℝ)+1)/m)^(m+1) *
      (((m:ℝ)+i)/(m+i+1:ℝ))^(m+i+1) := by
    have hr := multi_ratio m i hm
    simp only [peak,Nat.cast_add,Nat.cast_one,show m+1+i=m+i+1 by omega,
      show (m:ℝ)+1+i=m+i+1 by ring,div_pow]
    rw [pow_succ (m:ℝ),pow_succ ((m:ℝ)+i)]
    field_simp
    linear_combination hr
  rw [he, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold peak; positivity)
  have hk : (((m:ℝ)+i)/(m+i+1:ℝ))^(m+i+1) ≤ 1 / exp 1 := by
    have hh := Cstar_gt_exp (show 2 ≤ m+i+1 by omega)
    rw [Cstar_succ, Nat.cast_add, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      lt_div_iff₀ (by positivity)] at hh
    rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity), pow_succ ((m:ℝ)+i)]
    linarith
  exact (mul_le_mul (ratio_four m hm) hk (by positivity) (by norm_num)).trans_eq (by ring)

theorem peak_bound {m i : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i) :
    Cstar (i+1) * peak m i ≤ (4/exp 1)^(m-1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [peak,multichoose_one,Nat.cast_one,Cstar_succ,
      show (1:ℝ)+i=i+1 by ring,show 1+i=i+1 by omega]
    field_simp
    simp
  | succ m hm ih =>
    have hh := mul_le_mul_of_nonneg_left (peak_step hm hi) (Cstar_pos (i+1)).le
    rw [← mul_assoc] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 4/exp 1)).trans_eq ?_)
    rw [← pow_succ, Nat.sub_add_cancel hm, Nat.succ_sub_one]

theorem diagonal_bound {m i : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) :
    Cstar (i+1) * weight m i r ≤ (4/exp 1)^(m-1) :=
  (mul_le_mul_of_nonneg_left (weight_le_peak hm hi hr hr') (Cstar_pos _).le).trans (peak_bound hm hi)

theorem threshold_one : 1 ≤ 4 / exp 1 := (le_div_iff₀ (exp_pos _)).mpr (by linarith [exp_one_lt_three])

theorem weight_nn (m i : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) : 0 ≤ weight m i r := by
  have := sub_pos.mpr hr'
  unfold weight
  positivity

theorem weight_zero (i : ℕ) (r : ℝ) : weight 0 i r = if i = 0 then 1 else 0 := by
  cases i <;> simp [weight, multichoose_zero_succ]

theorem weight_le {m i : ℕ} {r K : ℝ} (hK : 4/exp 1 ≤ K) (hr : 0 ≤ r) (hr' : r < 1) :
    weight m i r ≤ K^m := by
  have hk := threshold_one.trans hK
  by_cases hm : m = 0
  · rw [hm,weight_zero,pow_zero]; split <;> norm_num
  by_cases hi : i = 0
  · simp only [hi,weight,multichoose_zero_right,Nat.cast_one,pow_zero,mul_one,one_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hr'.le) (by linarith) _
  have hc : 1 ≤ Cstar (i+1) := Cstar_one ▸ Cstar_strict.monotoneOn
    (show 1 ≤ 1 by omega) (show 1 ≤ i+1 by omega) (by omega)
  exact (le_mul_of_one_le_left (weight_nn m i hr hr') hc).trans
    ((diagonal_bound (by omega : 1 ≤ m) (by omega : 1 ≤ i) hr hr').trans
    ((pow_le_pow_left₀ (by positivity) hK _).trans (pow_le_pow_right₀ hk (Nat.sub_le _ _))))
end Kreiss
