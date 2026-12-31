import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Numerical Inequalities for the Nikolski Sublinear Growth Proof

All explicit rational, logarithmic, exponential, and `Real.rpow` bounds used in
Sections 3 and 4 of the Nikolski sublinear dimension growth theorem.
-/

noncomputable section

namespace Nikolski.Constants

open Real

/-- Elementary Taylor lower bound `1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 ≤ exp x` for `x ≥ 0`. -/
theorem exp_taylor5_le {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 ≤ exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at h
  norm_num [Nat.factorial] at h
  linarith

theorem log_three_lt : log 3 < 1.1 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have h := exp_taylor5_le (x := 1.1) (by norm_num)
  norm_num at h
  linarith

theorem exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : exp x ≤ (1 - x)⁻¹ := by
  have h1 : 0 < 1 - x := by linarith
  have h2 : 1 - x ≤ (exp x)⁻¹ := by
    rw [← exp_neg]
    linarith [add_one_le_exp (-x)]
  simpa using inv_anti₀ h1 h2

theorem three_rpow_eps_le {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 27) :
    (3 : ℝ) ^ (σ / 317) ≤ 1.0002 := by
  rw [rpow_def_of_pos (by norm_num)]
  have h1 : log 3 * (σ / 317) ≤ 1.1 / (27 * 317) := by
    have hlog := log_three_lt
    have hlog0 : 0 ≤ log 3 := log_nonneg (by norm_num)
    nlinarith
  have h2 : exp (log 3 * (σ / 317)) ≤ (1 - 1.1 / (27 * 317))⁻¹ :=
    (exp_le_exp.mpr h1).trans (exp_le_inv_one_sub (by norm_num))
  refine h2.trans ?_
  norm_num

theorem three_rpow_mul_one_sub_le_one {σ : ℝ} (hσ0 : 0 < σ) :
    (3 : ℝ) ^ (σ / 317) * (1 - σ / 288) ≤ 1 := by
  rw [rpow_def_of_pos (by norm_num)]
  have h1 : 1 - σ / 288 ≤ exp (-(σ / 288)) := by linarith [add_one_le_exp (-(σ / 288))]
  have h2 : log 3 * (σ / 317) + -(σ / 288) ≤ 0 := by
    have hlog := log_three_lt
    nlinarith
  calc
    exp (log 3 * (σ / 317)) * (1 - σ / 288)
        ≤ exp (log 3 * (σ / 317)) * exp (-(σ / 288)) :=
          mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    _ = exp (log 3 * (σ / 317) + -(σ / 288)) := (exp_add _ _).symm
    _ ≤ exp 0 := exp_le_exp.mpr h2
    _ = 1 := exp_zero

theorem base_case_rpow_le {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 27) {J : ℕ}
    (hJ1 : 1 ≤ J) (hJ : J < 680) :
    (J : ℝ) ^ (σ / 317) ≤ 4 := by
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ1
  have hJlt : (J : ℝ) ≤ 3 ^ 6 := by
    have : (J : ℝ) < 680 := by exact_mod_cast hJ
    linarith
  calc
    (J : ℝ) ^ (σ / 317) ≤ ((3 : ℝ) ^ 6) ^ (σ / 317) :=
      rpow_le_rpow hJpos.le hJlt (by positivity)
    _ = ((3 : ℝ) ^ (σ / 317)) ^ 6 := by
      rw [← rpow_natCast (3 : ℝ) 6, ← rpow_mul (by norm_num), mul_comm,
        rpow_mul (by norm_num), rpow_natCast]
    _ ≤ (1.0002 : ℝ) ^ 6 := pow_le_pow_left₀ (rpow_nonneg (by norm_num) _)
        (three_rpow_eps_le hσ0 hσ) 6
    _ ≤ 4 := by norm_num

theorem c1_ge {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 27) :
    (0.934 : ℝ) ≤ 1 - (σ / 288) * 510 * (3 : ℝ) ^ (σ / 317) := by
  have h3 := three_rpow_eps_le hσ0 hσ
  have h30 : 0 ≤ (3 : ℝ) ^ (σ / 317) := rpow_nonneg (by norm_num) _
  nlinarith

theorem cf_ge {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 27) :
    (0.999 : ℝ) ≤ 1 - (σ / 288) * 2 * (3 : ℝ) ^ (σ / 317) := by
  have h3 := three_rpow_eps_le hσ0 hσ
  have h30 : 0 ≤ (3 : ℝ) ^ (σ / 317) := rpow_nonneg (by norm_num) _
  nlinarith

theorem one_div_340_rpow_lt {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 27) :
    ((1 : ℝ) / 340) ^ (1 - σ / 317) < 0.999 * ((1 : ℝ) / 2) ^ (1 - σ / 317) := by
  have hp : (1 : ℝ) / 2 ≤ 1 - σ / 317 := by linarith
  have h1 : ((1 : ℝ) / 340) ^ (1 - σ / 317) / ((1 : ℝ) / 2) ^ (1 - σ / 317) =
      ((1 : ℝ) / 170) ^ (1 - σ / 317) := by
    rw [← div_rpow (by norm_num) (by norm_num)]
    norm_num
  have h2 : ((1 : ℝ) / 170) ^ (1 - σ / 317) ≤ ((1 : ℝ) / 170) ^ ((1 : ℝ) / 2) :=
    rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp
  have h3 : ((1 : ℝ) / 170) ^ ((1 : ℝ) / 2) < 0.999 := by
    rw [← sqrt_eq_rpow]
    have : sqrt (1 / 170 : ℝ) < sqrt (0.999 ^ 2) := sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [sqrt_sq (by norm_num)] at this
  have hpos : 0 < ((1 : ℝ) / 2) ^ (1 - σ / 317) := rpow_pos_of_pos (by norm_num) _
  rw [← div_lt_iff₀ hpos, h1]
  exact h2.trans_lt h3

theorem far_gap_ge : (0.53 : ℝ) ≤ 2 / π - 9 / 85 := by
  have hpi := pi_lt_d4
  have hpi0 : 0 < π := pi_pos
  have hdiv : 2 / (3.1416 : ℝ) ≤ 2 / π := div_le_div_of_nonneg_left (by norm_num) hpi0 hpi.le
  linarith

theorem far_coeff_le : 9 / (170 / π - 9) ≤ (1 : ℝ) / 5 := by
  have hpi := pi_lt_d4
  have hpi0 : 0 < π := pi_pos
  have hdiv : 170 / (3.1416 : ℝ) ≤ 170 / π := div_le_div_of_nonneg_left (by norm_num) hpi0 hpi.le
  have hden : 45 ≤ 170 / π - 9 := by linarith
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem near_rem_le {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 27) :
    (4 / 15 : ℝ) / (0.934 * 4 * (2 : ℝ) ^ (1 - σ / 317)) ≤ 0.036 := by
  have h2eps : (2 : ℝ) ^ (σ / 317) ≤ 1.0002 :=
    (rpow_le_rpow (by norm_num) (by norm_num : (2 : ℝ) ≤ 3) (by positivity)).trans
      (three_rpow_eps_le hσ0 hσ)
  have h2p : (2 : ℝ) / 1.0002 ≤ (2 : ℝ) ^ (1 - σ / 317) := by
    rw [rpow_sub (by norm_num : (0 : ℝ) < 2), rpow_one]
    exact div_le_div_of_nonneg_left (by norm_num) (rpow_pos_of_pos (by norm_num) _) h2eps
  have hden : 0 < 0.934 * 4 * (2 : ℝ) ^ (1 - σ / 317) := by positivity
  rw [div_le_iff₀ hden]
  nlinarith

theorem log_191_div_21_lt : log (191 / 21 : ℝ) < 2.35 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have he1 : (2.71 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]
  have he2 : (1.35 : ℝ) ≤ exp 0.35 := by linarith [add_one_le_exp (0.35 : ℝ)]
  have hexp : exp (2.35 : ℝ) = exp 1 * exp 1 * exp 0.35 := by
    rw [← exp_add, ← exp_add]; norm_num
  rw [hexp]
  nlinarith [exp_pos (1 : ℝ)]

theorem log_191_div_21_gt_two : (2 : ℝ) < log (191 / 21 : ℝ) := by
  rw [lt_log_iff_exp_lt (by norm_num)]
  have he1 : exp 1 < 2.72 := by linarith [exp_one_lt_d9]
  have hexp : exp (2 : ℝ) = exp 1 * exp 1 := by rw [← exp_add]; norm_num
  rw [hexp]
  nlinarith [exp_pos (1 : ℝ)]

theorem far_rem_le {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 27) {J : ℕ} (hJ : 680 ≤ J) :
    (2 / 0.53 : ℝ) * log (1 + (J : ℝ) / 84) / (0.999 * 4 * ((J : ℝ) / 2) ^ (1 - σ / 317)) ≤
      0.007 := by
  set p := 1 - σ / 317
  have hp_lo : (1 : ℝ) / 2 ≤ p := by dsimp [p]; linarith
  have hp_pos : 0 < p := by linarith
  have hJr : (680 : ℝ) ≤ J := by exact_mod_cast hJ
  set t := (J : ℝ) / 680
  have ht1 : 1 ≤ t := by dsimp [t]; linarith
  have ht0 : 0 < t := by linarith
  have htp_pos : 0 < t ^ p := rpow_pos_of_pos ht0 p
  have harg : 1 + (J : ℝ) / 84 ≤ (191 / 21 : ℝ) * t := by
    dsimp [t]; linarith
  have hlog_step : log (1 + (J : ℝ) / 84) ≤ log (191 / 21 : ℝ) * t ^ p := by
    have h1 : log (1 + (J : ℝ) / 84) ≤ log ((191 / 21 : ℝ) * t) :=
      log_le_log (by positivity) harg
    rw [log_mul (by norm_num) ht0.ne'] at h1
    have h2 : log t ≤ 2 * (t ^ p - 1) := by
      have hlp : log (t ^ p) = p * log t := log_rpow ht0 p
      have hle : log (t ^ p) ≤ t ^ p - 1 := log_le_sub_one_of_pos htp_pos
      have hlogt0 : 0 ≤ log t := log_nonneg ht1
      nlinarith
    have h3 : 2 * (t ^ p - 1) ≤ log (191 / 21 : ℝ) * (t ^ p - 1) := by
      have htp1 : 1 ≤ t ^ p := one_le_rpow ht1 hp_pos.le
      nlinarith [log_191_div_21_gt_two]
    linarith
  have h340 : (339.5 : ℝ) ≤ (340 : ℝ) ^ p := by
    have h340_le : (340 : ℝ) ≤ (3 : ℝ) ^ 6 := by norm_num
    have h340eps : (340 : ℝ) ^ (σ / 317) ≤ (1.0002 : ℝ) ^ 6 := by
      calc
        (340 : ℝ) ^ (σ / 317) ≤ ((3 : ℝ) ^ 6) ^ (σ / 317) :=
          rpow_le_rpow (by norm_num) h340_le (by positivity)
        _ = ((3 : ℝ) ^ (σ / 317)) ^ 6 := by
          rw [← rpow_natCast (3 : ℝ) 6, ← rpow_mul (by norm_num), mul_comm,
            rpow_mul (by norm_num), rpow_natCast]
        _ ≤ (1.0002 : ℝ) ^ 6 := pow_le_pow_left₀ (rpow_nonneg (by norm_num) _)
            (three_rpow_eps_le hσ0 hσ) 6
    have heq : (340 : ℝ) ^ p = (340 : ℝ) / (340 : ℝ) ^ (σ / 317) := by
      dsimp [p]; rw [rpow_sub (by norm_num : (0 : ℝ) < 340), rpow_one]
    rw [heq]
    have hdiv : (340 : ℝ) / (1.0002 : ℝ) ^ 6 ≤ (340 : ℝ) / (340 : ℝ) ^ (σ / 317) :=
      div_le_div_of_nonneg_left (by norm_num) (rpow_pos_of_pos (by norm_num) _) h340eps
    refine le_trans ?_ hdiv
    norm_num
  have hJ2 : ((J : ℝ) / 2) ^ p = (340 : ℝ) ^ p * t ^ p := by
    rw [← mul_rpow (by norm_num) ht0.le]
    congr 1; dsimp [t]; ring
  have hden_pos : 0 < 0.999 * 4 * ((J : ℝ) / 2) ^ p := by positivity
  rw [div_le_iff₀ hden_pos, hJ2]
  have hlog_ub := log_191_div_21_lt
  calc
    (2 / 0.53 : ℝ) * log (1 + (J : ℝ) / 84)
        ≤ (2 / 0.53 : ℝ) * (log (191 / 21 : ℝ) * t ^ p) :=
          mul_le_mul_of_nonneg_left hlog_step (by norm_num)
    _ ≤ (2 / 0.53 : ℝ) * (2.35 * t ^ p) := by gcongr
    _ ≤ 0.007 * (0.999 * 4 * (339.5 * t ^ p)) := by nlinarith
    _ ≤ 0.007 * (0.999 * 4 * ((340 : ℝ) ^ p * t ^ p)) := by gcongr

theorem delta_sum_lt : (0.2 : ℝ) / 0.934 + 0.036 + 0.2 / 0.999 + 0.007 < 0.46 := by
  norm_num

theorem gain_gt {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 27) :
    (1 : ℝ) / 288 < 2 * 0.934 / (510 * (3 : ℝ) ^ (σ / 317)) := by
  have h3 := three_rpow_eps_le hσ0 hσ
  have h3pos : 0 < (3 : ℝ) ^ (σ / 317) := rpow_pos_of_pos (by norm_num) _
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

theorem hilbert_sigma_lt_inv27 {K : ℝ} (hK : 1 ≤ K) :
    (27 / (50 * K)) ^ 2 / 8 ≤ 1 / 27 := by
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hden : 0 < (50 * K) ^ 2 := by positivity
  rw [div_pow, div_div, div_le_iff₀ (by positivity)]
  nlinarith

theorem hilbert_eps_ge {K : ℝ} (hK : 1 ≤ K) :
    1 / (10000 * K ^ 2) ≤ ((27 / (50 * K)) ^ 2 / 8) / 317 := by
  have hK2 : 0 < K ^ 2 := by positivity
  rw [div_pow, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem const_142 : 52 * exp 1 ≤ 142 := by
  have := exp_one_lt_d9
  linarith

theorem const_223 : 26 * π * exp 1 ≤ 223 := by
  have hpi := pi_lt_d4
  have he := exp_one_lt_d9
  have hpi0 := pi_pos
  nlinarith

theorem one_add_inv_pow_le_exp (n : ℕ) :
    (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) ≤ exp 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : 1 + 1 / ((n : ℝ) + 1) ≤ exp (1 / ((n : ℝ) + 1)) := by
    linarith [add_one_le_exp (1 / ((n : ℝ) + 1))]
  calc
    (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1)
        ≤ (exp (1 / ((n : ℝ) + 1))) ^ (n + 1) :=
          pow_le_pow_left₀ (by positivity) h1 (n + 1)
    _ = exp (((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1))) := (exp_natCast_mul _ _).symm
    _ = exp 1 := by congr 1; push_cast; field_simp

end Nikolski.Constants
