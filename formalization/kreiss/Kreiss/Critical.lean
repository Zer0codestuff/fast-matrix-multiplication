import Kreiss.Diagonal

/-! The exact threshold for attainment. `crit i` is the value for dimension `i+1`,
that is `4 (n/(n+1))^(n+1)` with `n = i+1`. -/

noncomputable section
namespace Kreiss
open Real Nat Set

def crit (i : ℕ) : ℝ := 4 * (((i:ℝ)+1)/(i+2))^(i+2)

private def beta (x : ℝ) := x * (log (x-1) - log x)
private def dbeta (x : ℝ) := log (x-1) - log x + 1/(x-1)

private theorem beta_deriv {x : ℝ} (hx : 1 < x) : HasDerivAt beta (dbeta x) x := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < x-1 := by linarith
  refine ((hasDerivAt_id' x).fun_mul ((((hasDerivAt_id' x).sub_const 1).log h1.ne').fun_sub
    ((hasDerivAt_id' x).log h0.ne'))).congr_deriv ?_
  unfold dbeta
  field_simp
  ring

private theorem dbeta_anti {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) : dbeta y ≤ dbeta x := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < x-1 := by linarith
  have h2 : 0 < y := by linarith
  have h3 : 0 < y-1 := by linarith
  have h := log_le_sub_one_of_pos (show 0 < ((y-1)*x)/(y*(x-1)) by positivity)
  rw [log_div (by positivity) (by positivity), log_mul h3.ne' h0.ne', log_mul h2.ne' h1.ne'] at h
  have he : ((y-1)*x)/(y*(x-1)) - 1 ≤ 1/(x-1) - 1/(y-1) := by
    rw [div_sub_one (by positivity), div_sub_div _ _ h1.ne' h3.ne',
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy) h1.le) zero_le_one]
  unfold dbeta
  linarith

private theorem gap_anti (i : ℕ) : AntitoneOn (fun x => beta (x+i) - beta x) (Ici 2) := by
  have hd (x : ℝ) (hx : 2 ≤ x) :
      HasDerivAt (fun x => beta (x+i) - beta x) (dbeta (x+i) - dbeta x) x := by
    have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
    have h := (beta_deriv (show 1 < x+i by linarith)).comp x ((hasDerivAt_id' x).add_const (i:ℝ))
    rw [mul_one] at h
    exact h.fun_sub (beta_deriv (by linarith))
  apply antitoneOn_of_deriv_nonpos (convex_Ici 2)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  have hx' : 2 ≤ x := interior_subset hx
  rw [(hd x hx').deriv, sub_nonpos]
  exact dbeta_anti (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) i])

theorem ratio_crit (m i : ℕ) (hm : 1 ≤ m) :
    (((m:ℝ)+1)/m)^(m+1) * (((m:ℝ)+i)/(m+i+1))^(m+i+1) ≤ crit i := by
  have hm0 : (0:ℝ) < m := by positivity
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h := gap_anti i (show (2:ℝ) ∈ Ici 2 from self_mem_Ici)
    (show (m:ℝ)+1 ∈ Ici 2 from by change (2:ℝ) ≤ m+1; linarith) (by linarith : (2:ℝ) ≤ m+1)
  have e1 : (((m:ℝ)+1)/m)^(m+1) * (((m:ℝ)+i)/(m+i+1))^(m+i+1) =
      exp (beta ((m:ℝ)+1+i) - beta ((m:ℝ)+1)) := by
    rw [← exp_log (show 0 < (((m:ℝ)+1)/m)^(m+1) * (((m:ℝ)+i)/(m+i+1))^(m+i+1) by positivity),
      log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      log_div (by positivity) (by positivity), log_div (by positivity) (by positivity)]
    congr 1
    unfold beta
    rw [show (m:ℝ)+1+i-1 = m+i by ring, show (m:ℝ)+1-1 = m by ring,
      show (m:ℝ)+1+i = m+i+1 by ring]
    push_cast
    ring
  have e2 : crit i = exp (beta ((2:ℝ)+i) - beta 2) := by
    rw [← exp_log (show 0 < crit i by unfold crit; positivity), crit,
      log_mul (by positivity) (by positivity), Real.log_pow,
      log_div (by positivity) (by positivity)]
    congr 1
    unfold beta
    rw [show (2:ℝ)+i-1 = i+1 by ring, show (2:ℝ)-1 = 1 by norm_num, log_one,
      show (4:ℝ) = 2^2 by norm_num, Real.log_pow, show (2:ℝ)+i = i+2 by ring]
    push_cast
    ring
  rw [e1, e2]
  exact exp_le_exp.mpr h

theorem crit_mono : Monotone crit := by
  apply monotone_nat_of_le_succ
  intro i
  have h := bernoulli_step (i+2) (by omega)
  unfold crit
  push_cast at h ⊢
  rw [show 1-1/((i:ℝ)+2) = (i+1)/(i+2) by field_simp; ring,
    show 1-1/((i:ℝ)+2+1) = (i+1+1)/(i+1+2) by field_simp; ring] at h
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem one_le_crit (i : ℕ) : 1 ≤ crit i := by
  have h := bernoulli_lower (i+2) (by omega)
  push_cast at h
  rw [show 1-1/((i:ℝ)+2) = (i+1)/(i+2) by field_simp; ring] at h
  unfold crit
  linarith

theorem crit_lt (i : ℕ) : crit i < 4/exp 1 := by
  have hh := Cstar_gt_exp (show 2 ≤ i+2 by omega)
  rw [show i+2 = (i+1)+1 by omega, Cstar_succ, lt_div_iff₀ (by positivity)] at hh
  push_cast at hh
  unfold crit
  rw [div_pow, mul_div_assoc', div_lt_div_iff₀ (by positivity) (exp_pos _),
    pow_succ ((i:ℝ)+1), show (i:ℝ)+2 = i+1+1 by ring]
  nlinarith

theorem peak_step_crit {m i : ℕ} (hm : 1 ≤ m) (_hi : 1 ≤ i) :
    peak (m+1) i ≤ peak m i * crit i := by
  have he : peak (m+1) i = peak m i * ((((m:ℝ)+1)/m)^(m+1) *
      (((m:ℝ)+i)/(m+i+1:ℝ))^(m+i+1)) := by
    have hr := multi_ratio m i hm
    simp only [peak,Nat.cast_add,Nat.cast_one,show m+1+i=m+i+1 by omega,
      show (m:ℝ)+1+i=m+i+1 by ring,div_pow]
    rw [pow_succ (m:ℝ),pow_succ ((m:ℝ)+i)]
    field_simp
    linear_combination hr
  rw [he]
  exact mul_le_mul_of_nonneg_left (ratio_crit m i hm) (by unfold peak; positivity)

theorem peak_bound_crit {m i : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i) :
    Cstar (i+1) * peak m i ≤ crit i^(m-1) := by
  have hc := zero_le_one.trans (one_le_crit i)
  induction m, hm using Nat.le_induction with
  | base => simpa using peak_bound (m := 1) le_rfl hi
  | succ m hm ih =>
    have hh := mul_le_mul_of_nonneg_left (peak_step_crit hm hi) (Cstar_pos (i+1)).le
    rw [← mul_assoc] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_right ih hc).trans_eq ?_)
    rw [← pow_succ, Nat.sub_add_cancel hm, Nat.succ_sub_one]

theorem diagonal_crit {m i : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) : Cstar (i+1) * weight m i r ≤ crit i^(m-1) :=
  (mul_le_mul_of_nonneg_left (weight_le_peak hm hi hr hr') (Cstar_pos _).le).trans
    (peak_bound_crit hm hi)

theorem weight_crit {m i n : ℕ} (hin : i ≤ n) {r K : ℝ} (hK : crit n ≤ K)
    (hr : 0 ≤ r) (hr' : r < 1) : weight m i r ≤ K^m := by
  have hk := (one_le_crit n).trans hK
  by_cases hm : m = 0
  · rw [hm,weight_zero,pow_zero]; split <;> norm_num
  by_cases hi : i = 0
  · simp only [hi,weight,multichoose_zero_right,Nat.cast_one,pow_zero,mul_one,one_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hr'.le) (by linarith) _
  have hc : 1 ≤ Cstar (i+1) := Cstar_one ▸ Cstar_strict.monotoneOn
    (show 1 ≤ 1 by omega) (show 1 ≤ i+1 by omega) (by omega)
  exact (le_mul_of_one_le_left (weight_nn m i hr hr') hc).trans
    ((diagonal_crit (by omega : 1 ≤ m) (by omega : 1 ≤ i) hr hr').trans
    ((pow_le_pow_left₀ (zero_le_one.trans (one_le_crit i)) ((crit_mono hin).trans hK) _).trans
      (pow_le_pow_right₀ hk (Nat.sub_le _ _))))
end Kreiss
