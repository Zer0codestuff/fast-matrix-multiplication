import Kreiss.LogBounds

noncomputable section
namespace Kreiss
open Real Set

def y (n : ℕ) := 1/(2*(n:ℝ)-1)

theorem y_bounds {n : ℕ} (hn : 2 ≤ n) : 0 < y n ∧ y n ≤ 1/3 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h : 0 < 2*(n:ℝ)-1 := by linarith
  exact ⟨one_div_pos.mpr h,one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem F_pos {n : ℕ} (hn : 1 ≤ n) : 0 < F n := by
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact div_pos (Cstar_pos _) (by linarith)

theorem F_eq {n : ℕ} (hn : 1 ≤ n) : F n * (n-1/2:ℝ) = Cstar n := by
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact div_mul_cancel₀ _ (by linarith)

theorem logF_eq {n : ℕ} (hn : 2 ≤ n) : log (F n) = logF (y n) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have h1 : 0 < (n:ℝ)-1 := by linarith
  have h2 : 0 < (n:ℝ)-1/2 := by linarith
  have h3 : 0 < 2*(n:ℝ)-1 := by linarith
  have he : 1+y n = (n:ℝ)/(n-1/2) := by unfold y; field_simp; ring
  have hf : 1-y n = ((n:ℝ)-1)/(n-1/2) := by unfold y; field_simp; ring
  rw [F, log_div (Cstar_pos n).ne' h2.ne', Cstar, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    log_div (by positivity) (by positivity), log_pow, log_pow, Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_one, logF, entropy, he, hf, log_div hn0.ne' h2.ne', log_div h1.ne' h2.ne', y]
  have h4 : 0 < (n:ℝ)*2-1 := by linarith
  field_simp [h4.ne']
  ring

theorem F_lt_exp {n : ℕ} (hn : 2 ≤ n) : F n < exp 1 := by
  obtain ⟨ha,hb⟩ := y_bounds hn
  rw [← log_lt_log_iff (F_pos (by omega : 1 ≤ n)) (exp_pos _), logF_eq hn, log_exp, logF,
    div_lt_iff₀ (by positivity), one_mul]
  exact entropy_upper ha hb

theorem F_difference {n N : ℕ} (hn : 2 ≤ n) (hN : n < N) :
    0 < log (F N) - log (F n) ∧ log (F N) - log (F n) < 2/11*((y n)^2-(y N)^2) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℝ) < N := by exact_mod_cast hN
  rw [logF_eq hn, logF_eq (hn.trans hN.le)]
  exact logF_diff (y_bounds (hn.trans hN.le)).1 (y_bounds hn).2
    (one_div_lt_one_div_of_lt (by linarith) (by linarith))

theorem F_strict : StrictMonoOn F (Ici 2) := by
  intro n hn N _ hN
  change 2 ≤ n at hn
  exact (log_lt_log_iff (F_pos (by omega : 1 ≤ n)) (F_pos (by omega : 1 ≤ N))).mp
    (sub_pos.mp (F_difference hn hN).1)

theorem F_lower {n : ℕ} (hn : 2 ≤ n) : 8/3 ≤ F n := by
  rw [show (8/3:ℝ) = F 2 by norm_num [F]]
  exact F_strict.monotoneOn (mem_Ici.mpr le_rfl) hn hn

theorem Cstar_strict : StrictMonoOn Cstar (Ici 1) := by
  intro n hn N _ hN
  change 1 ≤ n at hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℝ) < N := by exact_mod_cast hN
  rw [← F_eq hn, ← F_eq (hn.trans hN.le)]
  have he : F n < F N := by
    rcases hn.eq_or_lt with rfl|hlt
    · have h := F_lower (show 2 ≤ N by omega)
      norm_num [F] at h ⊢
      linarith
    · exact F_strict hlt (show 2 ≤ N by omega) hN
  exact mul_lt_mul he (by linarith) (by linarith) (F_pos (hn.trans hN.le)).le

theorem Cstar_gt_exp {n : ℕ} (hn : 2 ≤ n) : exp 1 * (n-1:ℝ) < Cstar n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < (n:ℝ)-1 := by linarith
  have h2 : (0:ℝ) < n := by linarith
  have he := log_lt_sub_one_of_pos (div_pos h1 h2) (by rw [Ne, div_eq_iff h2.ne']; linarith)
  rw [log_div h1.ne' h2.ne'] at he
  have hh := mul_lt_mul_of_pos_right he h2
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ h2.ne'] at hh
  rw [← log_lt_log_iff (by positivity) (Cstar_pos n),log_mul (exp_pos _).ne' h1.ne',log_exp,
    Cstar,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,log_div (by positivity) (by positivity),
    log_pow,log_pow,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  linarith

theorem lambda_bound {n N : ℕ} (hn : 2 ≤ n) (hN : n < N) :
    LambdaStar n N < 4/11*((N:ℝ)-n)*(N+n-1)/((2*n-1)*(2*N-1)^2) ∧
    4/11*((N:ℝ)-n)*(N+n-1)/((2*n-1)*(2*N-1)^2) < 1/(11*(2*(n:ℝ)-1)) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℝ) < N := by exact_mod_cast hN
  have h1 : 0 < 2*(n:ℝ)-1 := by linarith
  have h2 : 0 < 2*(N:ℝ)-1 := by linarith
  have h3 : 0 < (N:ℝ)-1/2 := by linarith
  have h4 : 0 < (n:ℝ)-1/2 := by linarith
  have h5 : 0 < (n:ℝ)*2-1 := by linarith
  have h6 : 0 < (N:ℝ)*2-1 := by linarith
  have hf := F_pos (by omega : 1 ≤ N)
  have he := log_le_sub_one_of_pos (div_pos (F_pos (by omega : 1 ≤ n)) hf)
  rw [log_div (F_pos (by omega : 1 ≤ n)).ne' hf.ne'] at he
  constructor
  · have hh : 1-F n / F N < 2/11*((y n)^2-(y N)^2) := by linarith [(F_difference hn hN).2]
    calc
      _ = ((n:ℝ)-1/2)*(1-F n / F N) := by
        rw [LambdaStar, ← F_eq (by omega : 1 ≤ N), ← F_eq (by omega : 1 ≤ n)]
        field_simp
      _ < _ := (mul_lt_mul_of_pos_left hh h4).trans_eq (by unfold y; field_simp [h5.ne',h6.ne']; ring)
  · field_simp
    nlinarith [sq_pos_of_pos h1]
end Kreiss
