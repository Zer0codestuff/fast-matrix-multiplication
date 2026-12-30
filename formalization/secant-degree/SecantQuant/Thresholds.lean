import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log

noncomputable section
namespace SecantQuant
open Real

/-!
# Section 1 halving thresholds and quantitative arithmetic inequalities

Unconditional formalization of the halving threshold recursion from Section 1:
- `delta R 0 = 1 / (100 * R)`
- `uParam R r = delta R (r / 2) / (10^6 * R)^2`
- `delta R r = (uParam R r)^(1000 * r)` for `r >= 1`

We prove strict positivity, geometric monotonicity `delta R r <= delta R (r - 1) / 2`,
the explicit double-logarithmic upper bound `log (1 / delta R r) <= exp (25 * (log (2 * R))^2)`,
and all halving exponent and endpoint rational inequalities.
-/

/-- The halving threshold sequence `delta_r` from Section 1. -/
def delta (R : ℕ) : ℕ → ℝ
  | 0 => 1 / (100 * (R : ℝ))
  | r + 1 =>
    have _h : (r + 1) / 2 < r + 1 := Nat.div_lt_self (Nat.succ_pos r) (by decide)
    (delta R ((r + 1) / 2) / ((10 ^ 6 * (R : ℝ)) ^ 2)) ^ (1000 * (r + 1))
termination_by r => r

/-- The intermediate scale `u = delta_{floor(r/2)} / (10^6 * R)^2`. -/
def uParam (R r : ℕ) : ℝ :=
  delta R (r / 2) / ((10 ^ 6 * (R : ℝ)) ^ 2)

lemma delta_zero (R : ℕ) : delta R 0 = 1 / (100 * (R : ℝ)) := by
  conv_lhs => unfold delta

lemma delta_succ (R r : ℕ) :
    delta R (r + 1) = (uParam R (r + 1)) ^ (1000 * (r + 1)) := by
  conv_lhs => unfold delta
  rfl

lemma delta_pos {R : ℕ} (hR : 2 ≤ R) : ∀ r, 0 < delta R r := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero =>
      rw [delta_zero]
      have hR' : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
      positivity
    | succ r =>
      rw [delta_succ, uParam]
      have hsub := ih ((r + 1) / 2) (Nat.div_lt_self (Nat.succ_pos r) (by decide))
      have hR' : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
      positivity

lemma uParam_pos {R : ℕ} (hR : 2 ≤ R) (r : ℕ) : 0 < uParam R r := by
  unfold uParam
  have hR' : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hd := delta_pos hR (r / 2)
  positivity

lemma delta_le_init {R : ℕ} (hR : 2 ≤ R) : ∀ r, delta R r ≤ 1 / (100 * (R : ℝ)) := by
  intro r
  have hR' : (2 : ℝ) ≤ R := by exact_mod_cast hR
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero => rw [delta_zero]
    | succ r =>
      rw [delta_succ, uParam]
      have hsub := ih ((r + 1) / 2) (Nat.div_lt_self (Nat.succ_pos r) (by decide))
      have hpos := delta_pos hR ((r + 1) / 2)
      have hden : (1 : ℝ) ≤ (10 ^ 6 * (R : ℝ)) ^ 2 := by nlinarith
      have hu_le : delta R ((r + 1) / 2) / ((10 ^ 6 * (R : ℝ)) ^ 2) ≤ 1 / (100 * (R : ℝ)) :=
        (div_le_self hpos.le hden).trans hsub
      have hu_le_one : delta R ((r + 1) / 2) / ((10 ^ 6 * (R : ℝ)) ^ 2) ≤ 1 := by
        refine hu_le.trans ?_
        rw [div_le_one (by positivity)]
        linarith
      have hu_nn : 0 ≤ delta R ((r + 1) / 2) / ((10 ^ 6 * (R : ℝ)) ^ 2) := by positivity
      have hexp : 1 ≤ 1000 * (r + 1) := by omega
      calc
        (delta R ((r + 1) / 2) / ((10 ^ 6 * (R : ℝ)) ^ 2)) ^ (1000 * (r + 1))
            ≤ (delta R ((r + 1) / 2) / ((10 ^ 6 * (R : ℝ)) ^ 2)) ^ 1 :=
          pow_le_pow_of_le_one hu_nn hu_le_one hexp
        _ = delta R ((r + 1) / 2) / ((10 ^ 6 * (R : ℝ)) ^ 2) := pow_one _
        _ ≤ 1 / (100 * (R : ℝ)) := hu_le

lemma uParam_le {R : ℕ} (hR : 2 ≤ R) (r : ℕ) :
    uParam R r ≤ 1 / (10 ^ 14 * (R : ℝ) ^ 3) := by
  unfold uParam
  have hR' : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hd := delta_le_init hR (r / 2)
  have hden : (0 : ℝ) < (10 ^ 6 * (R : ℝ)) ^ 2 := by positivity
  calc
    delta R (r / 2) / ((10 ^ 6 * (R : ℝ)) ^ 2)
        ≤ (1 / (100 * (R : ℝ))) / ((10 ^ 6 * (R : ℝ)) ^ 2) :=
      div_le_div_of_nonneg_right hd hden.le
    _ = 1 / (10 ^ 14 * (R : ℝ) ^ 3) := by ring

lemma uParam_le_half {R : ℕ} (hR : 2 ≤ R) (r : ℕ) : uParam R r ≤ 1 / 2 := by
  have hR' : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hR3 : (8 : ℝ) ≤ (R : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by positivity) hR' 3; norm_num at this; exact this
  refine (uParam_le hR r).trans ?_
  rw [one_div_le_one_div (by positivity) (by positivity)]
  nlinarith

/-- Monotonicity with geometric decay: `delta R r <= delta R (r - 1) / 2` for all `r >= 1`. -/
theorem delta_step_le_half {R : ℕ} (hR : 2 ≤ R) :
    ∀ r, 1 ≤ r → delta R r ≤ delta R (r - 1) / 2 := by
  have hR' : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hstrong : ∀ n, ∀ r < n, 1 ≤ r → delta R r ≤ delta R (r - 1) / 2 := by
    intro n
    induction n with
    | zero => intro r hr; omega
    | succ n ih =>
      have hant : ∀ a b, a ≤ b → b < n → delta R b ≤ delta R a := by
        intro a b hab hb
        induction b with
        | zero =>
          have : a = 0 := by omega
          subst this; exact le_rfl
        | succ b ihb =>
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · have hstep := ih (b + 1) hb (by omega)
            rw [Nat.add_sub_cancel] at hstep
            have hpos := delta_pos hR b
            have h1 : delta R (b + 1) ≤ delta R b := by linarith
            exact h1.trans (ihb (by omega) (by omega))
      intro r hr hr1
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | rfl
      · exact ih r hlt hr1
      · rcases r with _ | r
        · omega
        · rcases r with _ | r
          · -- r = 1
            rw [delta_succ, uParam]
            have h0pos := delta_pos hR 0
            have hden : (2 : ℝ) ≤ (10 ^ 6 * (R : ℝ)) ^ 2 := by nlinarith
            have hu_le : delta R 0 / ((10 ^ 6 * (R : ℝ)) ^ 2) ≤ delta R 0 / 2 :=
              div_le_div_of_nonneg_left h0pos.le (by positivity) hden
            have hu_le_one : delta R 0 / ((10 ^ 6 * (R : ℝ)) ^ 2) ≤ 1 := by
              have := delta_le_init hR 0
              have : delta R 0 ≤ 1 := by
                refine this.trans ?_
                rw [div_le_one (by positivity)]; linarith
              linarith
            have hu_nn : 0 ≤ delta R 0 / ((10 ^ 6 * (R : ℝ)) ^ 2) := by positivity
            calc
              (delta R 0 / ((10 ^ 6 * (R : ℝ)) ^ 2)) ^ (1000 * 1)
                  ≤ (delta R 0 / ((10 ^ 6 * (R : ℝ)) ^ 2)) ^ 1 :=
                pow_le_pow_of_le_one hu_nn hu_le_one (by omega)
              _ = delta R 0 / ((10 ^ 6 * (R : ℝ)) ^ 2) := pow_one _
              _ ≤ delta R 0 / 2 := hu_le
          · -- r + 2 >= 2
            change delta R (r + 2) ≤ delta R (r + 1) / 2
            have hdiv_le : (r + 1) / 2 ≤ (r + 2) / 2 := Nat.div_le_div_right (by omega)
            have hdiv_lt : (r + 2) / 2 < r + 2 := Nat.div_lt_self (by omega) (by decide)
            have hd_le : delta R ((r + 2) / 2) ≤ delta R ((r + 1) / 2) :=
              hant _ _ hdiv_le hdiv_lt
            have hu_le : uParam R (r + 2) ≤ uParam R (r + 1) :=
              div_le_div_of_nonneg_right hd_le (by positivity)
            have hu_nn : 0 ≤ uParam R (r + 2) := (uParam_pos hR _).le
            have hu1_nn : 0 ≤ uParam R (r + 1) := (uParam_pos hR _).le
            have hu1_half : uParam R (r + 1) ≤ 1 / 2 := uParam_le_half hR (r + 1)
            have hpow_half : uParam R (r + 1) ^ 1000 ≤ 1 / 2 := by
              calc
                uParam R (r + 1) ^ 1000 ≤ uParam R (r + 1) ^ 1 :=
                  pow_le_pow_of_le_one hu1_nn (by linarith) (by omega)
                _ = uParam R (r + 1) := pow_one _
                _ ≤ 1 / 2 := hu1_half
            rw [delta_succ, delta_succ]
            have hexp : 1000 * (r + 2) = 1000 * (r + 1) + 1000 := by ring
            calc
              uParam R (r + 2) ^ (1000 * (r + 2))
                  ≤ uParam R (r + 1) ^ (1000 * (r + 2)) := pow_le_pow_left₀ hu_nn hu_le _
              _ = uParam R (r + 1) ^ (1000 * (r + 1)) * uParam R (r + 1) ^ 1000 := by
                rw [hexp, pow_add]
              _ ≤ uParam R (r + 1) ^ (1000 * (r + 1)) * (1 / 2) :=
                mul_le_mul_of_nonneg_left hpow_half (pow_nonneg hu1_nn _)
              _ = uParam R (r + 1) ^ (1000 * (r + 1)) / 2 := by ring
  intro r hr
  exact hstrong (r + 1) r (Nat.lt_succ_self r) hr

theorem delta_antitone {R : ℕ} (hR : 2 ≤ R) : Antitone (delta R) := by
  refine antitone_nat_of_succ_le fun r => ?_
  have h1 := delta_step_le_half hR (r + 1) (Nat.succ_pos r)
  rw [Nat.add_sub_cancel] at h1
  have hpos := delta_pos hR r
  linarith

private lemma log_two_mul_gt_one {R : ℕ} (hR : 2 ≤ R) : 1 < Real.log (2 * (R : ℝ)) := by
  have h4 : (4 : ℝ) ≤ 2 * (R : ℝ) := by
    have : (2 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have he : Real.exp 1 < 4 := by
    have := Real.exp_one_lt_d9
    linarith
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 4 := Real.log_lt_log (Real.exp_pos 1) he
    _ ≤ Real.log (2 * (R : ℝ)) := Real.log_le_log (by positivity) h4

/-- Inductive upper bound on `log (1 / delta R r)` via the halving depth `Nat.log 2 r`. -/
lemma log_inv_delta_ind {R : ℕ} (hR : 2 ≤ R) :
    ∀ r ≤ R, Real.log (1 / delta R r) ≤
      (2000 * (R : ℝ)) ^ (Nat.log 2 r + 1) * (25 * Real.log (2 * (R : ℝ))) := by
  have hR' : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hlog_pos : 0 < Real.log (2 * (R : ℝ)) := lt_trans zero_lt_one (log_two_mul_gt_one hR)
  have hlog100 : Real.log (100 * (R : ℝ)) ≤ 4 * Real.log (2 * (R : ℝ)) := by
    have hpow : (100 * (R : ℝ)) ≤ (2 * (R : ℝ)) ^ 4 := by
      have hR3 : (8 : ℝ) ≤ (R : ℝ) ^ 3 := by
        have := pow_le_pow_left₀ (by positivity) hR' 3; norm_num at this; exact this
      have h4 : (2 * (R : ℝ)) ^ 4 = 16 * (R : ℝ) * (R : ℝ) ^ 3 := by ring
      rw [h4]
      nlinarith
    calc
      Real.log (100 * (R : ℝ)) ≤ Real.log ((2 * (R : ℝ)) ^ 4) :=
        Real.log_le_log (by positivity) hpow
      _ = 4 * Real.log (2 * (R : ℝ)) := by rw [Real.log_pow]; norm_num
  have hlog106 : Real.log (10 ^ 6 * (R : ℝ)) ≤ 11 * Real.log (2 * (R : ℝ)) := by
    have hpow : (10 ^ 6 * (R : ℝ)) ≤ (2 * (R : ℝ)) ^ 11 := by
      have h1 : (1024 : ℝ) ≤ (R : ℝ) ^ 10 := by
        have h2 : (2 : ℝ) ^ 10 ≤ (R : ℝ) ^ 10 := pow_le_pow_left₀ (by positivity) hR' 10
        norm_num at h2
        exact h2
      have h3 : (2 * (R : ℝ)) ^ 11 = 2048 * (R : ℝ) * (R : ℝ) ^ 10 := by ring
      rw [h3]
      nlinarith
    calc
      Real.log (10 ^ 6 * (R : ℝ)) ≤ Real.log ((2 * (R : ℝ)) ^ 11) :=
        Real.log_le_log (by positivity) hpow
      _ = 11 * Real.log (2 * (R : ℝ)) := by rw [Real.log_pow]; norm_num
  have hrec : ∀ k, 1 ≤ k →
      Real.log (1 / delta R k) =
        (1000 * (k : ℝ)) * (Real.log (1 / delta R (k / 2)) + 2 * Real.log (10 ^ 6 * (R : ℝ))) := by
    intro k hk
    cases k with
    | zero => omega
    | succ m =>
      rw [delta_succ, uParam]
      have hdpos := delta_pos hR ((m + 1) / 2)
      have hdenpos : (0 : ℝ) < (10 ^ 6 * (R : ℝ)) ^ 2 := by positivity
      have hinv : 1 / (delta R ((m + 1) / 2) / ((10 ^ 6 * (R : ℝ)) ^ 2)) ^ (1000 * (m + 1)) =
          ((1 / delta R ((m + 1) / 2)) * (10 ^ 6 * (R : ℝ)) ^ 2) ^ (1000 * (m + 1)) := by
        rw [← one_div_pow]
        congr 1
        field_simp
      rw [hinv, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      ring
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hrR
    rcases r with _ | r
    · -- r = 0
      rw [delta_zero, one_div_one_div, Nat.log_zero_right, zero_add, pow_one]
      nlinarith
    · rcases r with _ | r
      · -- r = 1
        have h1 := hrec 1 (by omega)
        simp only [Nat.cast_one, mul_one, Nat.reduceDiv] at h1
        rw [h1, delta_zero, one_div_one_div, Nat.log_one_right, zero_add, pow_one]
        nlinarith
      · -- r + 2 >= 2
        have hj_pos : 1 ≤ (r + 2) / 2 := by omega
        have hj_lt : (r + 2) / 2 < r + 2 := Nat.div_lt_self (by omega) (by decide)
        have hj_le : (r + 2) / 2 ≤ R := (Nat.le_of_lt hj_lt).trans hrR
        have hih := ih ((r + 2) / 2) hj_lt hj_le
        have hlog_step : Nat.log 2 (r + 2) = Nat.log 2 ((r + 2) / 2) + 1 := by
          rw [Nat.log_of_one_lt_of_le (by decide) (by omega)]
        have hlog_ge : 2 * Real.log (10 ^ 6 * (R : ℝ)) ≤ Real.log (1 / delta R ((r + 2) / 2)) := by
          have hd_le : delta R ((r + 2) / 2) ≤ delta R 1 := delta_antitone hR hj_pos
          have hd1_pos := delta_pos hR 1
          have hdj_pos := delta_pos hR ((r + 2) / 2)
          have hinv_le : 1 / delta R 1 ≤ 1 / delta R ((r + 2) / 2) :=
            one_div_le_one_div_of_le hdj_pos hd_le
          have h1 := hrec 1 (by omega)
          simp only [Nat.cast_one, mul_one, Nat.reduceDiv] at h1
          have h0pos : 0 ≤ Real.log (1 / delta R 0) := by
            rw [delta_zero, one_div_one_div]
            exact Real.log_nonneg (by linarith)
          have h106pos : 0 ≤ Real.log (10 ^ 6 * (R : ℝ)) := by
            apply Real.log_nonneg
            have h1e6 : (10 : ℝ) ^ 6 = 1000000 := by norm_num
            rw [h1e6]
            linarith
          calc
            2 * Real.log (10 ^ 6 * (R : ℝ))
                ≤ 1000 * (Real.log (1 / delta R 0) + 2 * Real.log (10 ^ 6 * (R : ℝ))) := by
              have hA : 0 ≤ Real.log (1 / delta R 0) := h0pos
              have hB : 0 ≤ Real.log (10 ^ 6 * (R : ℝ)) := h106pos
              have hstep1 : 2 * Real.log (10 ^ 6 * (R : ℝ)) ≤
                  2000 * Real.log (10 ^ 6 * (R : ℝ)) :=
                mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 2000) hB
              have hstep2 : 2000 * Real.log (10 ^ 6 * (R : ℝ)) ≤
                  1000 * (Real.log (1 / delta R 0) + 2 * Real.log (10 ^ 6 * (R : ℝ))) := by
                have hmulA := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1000) hA
                linarith
              exact hstep1.trans hstep2
            _ = Real.log (1 / delta R 1) := h1.symm
            _ ≤ Real.log (1 / delta R ((r + 2) / 2)) := Real.log_le_log (by positivity) hinv_le
        have hr_le : ((r + 2 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrR
        have hrec_eq := hrec (r + 2) (by omega)
        rw [hrec_eq, hlog_step]
        have hsum_le : Real.log (1 / delta R ((r + 2) / 2)) + 2 * Real.log (10 ^ 6 * (R : ℝ)) ≤
            2 * Real.log (1 / delta R ((r + 2) / 2)) := by linarith
        have hnonneg : 0 ≤ Real.log (1 / delta R ((r + 2) / 2)) := by
          have := delta_le_init hR ((r + 2) / 2)
          have hdj_pos := delta_pos hR ((r + 2) / 2)
          exact Real.log_nonneg ((one_le_div hdj_pos).mpr (this.trans (by
            rw [div_le_one (by positivity)]; linarith)))
        calc
          1000 * ((r + 2 : ℕ) : ℝ) *
              (Real.log (1 / delta R ((r + 2) / 2)) + 2 * Real.log (10 ^ 6 * (R : ℝ)))
              ≤ 1000 * (R : ℝ) * (2 * Real.log (1 / delta R ((r + 2) / 2))) := by
            have h1 : 1000 * ((r + 2 : ℕ) : ℝ) ≤ 1000 * (R : ℝ) := by linarith
            have h2 : 0 ≤ Real.log (1 / delta R ((r + 2) / 2)) + 2 * Real.log (10 ^ 6 * (R : ℝ)) := by
              have h106pos : 0 ≤ Real.log (10 ^ 6 * (R : ℝ)) := by
                apply Real.log_nonneg
                have h1e6 : (10 : ℝ) ^ 6 = 1000000 := by norm_num
                rw [h1e6]
                linarith
              exact add_nonneg hnonneg (mul_nonneg (by norm_num) h106pos)
            exact mul_le_mul h1 hsum_le h2 (by positivity)
          _ = 2000 * (R : ℝ) * Real.log (1 / delta R ((r + 2) / 2)) := by ring
          _ ≤ 2000 * (R : ℝ) *
              ((2000 * (R : ℝ)) ^ (Nat.log 2 ((r + 2) / 2) + 1) * (25 * Real.log (2 * (R : ℝ)))) :=
            mul_le_mul_of_nonneg_left hih (by positivity)
          _ = (2000 * (R : ℝ)) ^ (Nat.log 2 ((r + 2) / 2) + 1 + 1) *
              (25 * Real.log (2 * (R : ℝ))) := by
            rw [pow_succ']
            ring

/-- Explicit double-logarithmic upper bound:
`log (1 / delta R r) <= exp (25 * (log (2 * R))^2)` for all `R >= 2` and `r <= R`. -/
theorem log_inv_delta_le {R : ℕ} (hR : 2 ≤ R) {r : ℕ} (hr : r ≤ R) :
    Real.log (1 / delta R r) ≤ Real.exp (25 * (Real.log (2 * (R : ℝ))) ^ 2) := by
  have hR' : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hB : 1 < Real.log (2 * (R : ℝ)) := log_two_mul_gt_one hR
  have h2Rpos : (0 : ℝ) < 2 * (R : ℝ) := by positivity
  have h2000pos : (0 : ℝ) < 2000 * (R : ℝ) := by positivity
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hdepth : (Nat.log 2 r : ℝ) + 1 ≤ 3 * Real.log (2 * (R : ℝ)) := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp only [Nat.log_zero_right, Nat.cast_zero, zero_add]
      linarith
    · have h2pow : (2 : ℝ) ^ (Nat.log 2 r) ≤ (R : ℝ) := by
        have h1 : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 hr0
        exact_mod_cast h1.trans hr
      have hlogpow : (Nat.log 2 r : ℝ) * Real.log 2 ≤ Real.log (2 * (R : ℝ)) := by
        calc
          (Nat.log 2 r : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ Nat.log 2 r) := by
            rw [Real.log_pow]
          _ ≤ Real.log (R : ℝ) := Real.log_le_log (by positivity) h2pow
          _ ≤ Real.log (2 * (R : ℝ)) := Real.log_le_log (by positivity) (by linarith)
      have hnat_nn : (0 : ℝ) ≤ Nat.log 2 r := Nat.cast_nonneg _
      have : (Nat.log 2 r : ℝ) * (1 / 2) ≤ Real.log (2 * (R : ℝ)) :=
        (mul_le_mul_of_nonneg_left hlog2.le hnat_nn).trans hlogpow
      linarith
  have hbase : Real.log (2000 * (R : ℝ)) ≤ 7 * Real.log (2 * (R : ℝ)) := by
    have hpow : 2000 * (R : ℝ) ≤ (2 * (R : ℝ)) ^ 7 := by
      have h6 : (64 : ℝ) ≤ (R : ℝ) ^ 6 := by
        have := pow_le_pow_left₀ (by positivity) hR' 6
        norm_num at this
        exact this
      have h7 : (2 * (R : ℝ)) ^ 7 = 128 * (R : ℝ) * (R : ℝ) ^ 6 := by ring
      rw [h7]
      nlinarith
    calc
      Real.log (2000 * (R : ℝ)) ≤ Real.log ((2 * (R : ℝ)) ^ 7) :=
        Real.log_le_log h2000pos hpow
      _ = 7 * Real.log (2 * (R : ℝ)) := by rw [Real.log_pow]; norm_num
  have hcoeff : 25 * Real.log (2 * (R : ℝ)) ≤ Real.exp (4 * (Real.log (2 * (R : ℝ))) ^ 2) := by
    have h1 : 25 * Real.log (2 * (R : ℝ)) ≤ (2 * (R : ℝ)) ^ 4 := by
      have hlog_le : Real.log (2 * (R : ℝ)) ≤ 2 * (R : ℝ) :=
        (Real.log_le_sub_one_of_pos h2Rpos).trans (by linarith)
      have h2R4 : (4 : ℝ) ≤ 2 * (R : ℝ) := by linarith
      have hcube : (64 : ℝ) ≤ (2 * (R : ℝ)) ^ 3 := by
        have := pow_le_pow_left₀ (by positivity) h2R4 3; norm_num at this; exact this
      have h4 : (2 * (R : ℝ)) ^ 4 = (2 * (R : ℝ)) * (2 * (R : ℝ)) ^ 3 := by ring
      rw [h4]
      nlinarith
    have h2 : (2 * (R : ℝ)) ^ 4 = Real.exp (4 * Real.log (2 * (R : ℝ))) := by
      rw [show (4 : ℝ) * Real.log (2 * (R : ℝ)) = ((4 : ℕ) : ℝ) * Real.log (2 * (R : ℝ)) by norm_num,
        Real.exp_nat_mul, Real.exp_log h2Rpos]
    have h3 : 4 * Real.log (2 * (R : ℝ)) ≤ 4 * (Real.log (2 * (R : ℝ))) ^ 2 := by
      nlinarith
    exact h1.trans (h2.le.trans (Real.exp_le_exp.mpr h3))
  have hpow_exp :
      (2000 * (R : ℝ)) ^ (Nat.log 2 r + 1) ≤ Real.exp (21 * (Real.log (2 * (R : ℝ))) ^ 2) := by
    have heq : (2000 * (R : ℝ)) ^ (Nat.log 2 r + 1) =
        Real.exp (((Nat.log 2 r : ℝ) + 1) * Real.log (2000 * (R : ℝ))) := by
      rw [← Real.exp_log h2000pos, ← Real.exp_nat_mul]
      congr 1
      rw [Real.log_exp]
      push_cast
      ring
    rw [heq]
    apply Real.exp_le_exp.mpr
    have hlog2000_nn : 0 ≤ Real.log (2000 * (R : ℝ)) := Real.log_nonneg (by linarith)
    calc
      ((Nat.log 2 r : ℝ) + 1) * Real.log (2000 * (R : ℝ))
          ≤ (3 * Real.log (2 * (R : ℝ))) * (7 * Real.log (2 * (R : ℝ))) :=
        mul_le_mul hdepth hbase hlog2000_nn (by positivity)
      _ = 21 * (Real.log (2 * (R : ℝ))) ^ 2 := by ring
  calc
    Real.log (1 / delta R r)
        ≤ (2000 * (R : ℝ)) ^ (Nat.log 2 r + 1) * (25 * Real.log (2 * (R : ℝ))) :=
      log_inv_delta_ind hR r hr
    _ ≤ Real.exp (21 * (Real.log (2 * (R : ℝ))) ^ 2) *
          Real.exp (4 * (Real.log (2 * (R : ℝ))) ^ 2) :=
      mul_le_mul hpow_exp hcoeff (by positivity) (by positivity)
    _ = Real.exp (25 * (Real.log (2 * (R : ℝ))) ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-! ## Section 1 halving exponent and arm-step arithmetic -/

lemma halving_double_gt (r : ℕ) : r < 2 * (r / 2 + 1) := by omega

lemma halving_exp_parseval {r : ℕ} (hr : 1 ≤ r) :
    800 * r + 80 * r + 9 < 1000 * r := by omega

lemma halving_exp_contradiction {r : ℕ} (hr : 1 ≤ r) :
    2 * (r / 2 + 1) + 1 < 800 * r - r - 8 * (r / 2) - 4 := by omega

/-- Exact Parseval-to-`u^(800*r)` bound from Section 1:
`200 * u^(-9) * (u^(20*r))^(-4) * delta_r <= u^(800*r)`. -/
theorem parseval_bound_le {R r : ℕ} (hR : 2 ≤ R) (hr : 1 ≤ r) :
    200 * (uParam R r)⁻¹ ^ 9 * ((uParam R r ^ (20 * r))⁻¹) ^ 4 * delta R r ≤
      uParam R r ^ (800 * r) := by
  have hu_pos := uParam_pos hR r
  have hu_le := uParam_le hR r
  have hR' : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hR3 : (8 : ℝ) ≤ (R : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by positivity) hR' 3; norm_num at this; exact this
  have hu_small : uParam R r ≤ 1 / 200 := by
    refine hu_le.trans ?_
    rw [one_div_le_one_div (by positivity) (by positivity)]
    nlinarith
  have hdel : delta R r = uParam R r ^ (1000 * r) := by
    cases r with
    | zero => omega
    | succ m => exact delta_succ R m
  rw [hdel]
  have hsimp : (uParam R r)⁻¹ ^ 9 * (((uParam R r ^ (20 * r))⁻¹) ^ 4 * uParam R r ^ (1000 * r)) =
      uParam R r ^ (1000 * r - 80 * r - 9) := by
    have hsplit : 1000 * r = (1000 * r - 80 * r - 9) + (9 + 80 * r) := by omega
    conv_lhs => rw [hsplit, pow_add, pow_add]
    rw [inv_pow, inv_pow, ← pow_mul, show 20 * r * 4 = 80 * r by ring]
    have h1 : uParam R r ^ 9 ≠ 0 := pow_ne_zero 9 hu_pos.ne'
    have h2 : uParam R r ^ (80 * r) ≠ 0 := pow_ne_zero _ hu_pos.ne'
    field_simp
  rw [mul_assoc, mul_assoc, hsimp]
  have hge : 800 * r + 1 ≤ 1000 * r - 80 * r - 9 := by omega
  have hpow : uParam R r ^ (1000 * r - 80 * r - 9) ≤ uParam R r ^ (800 * r + 1) :=
    pow_le_pow_of_le_one hu_pos.le (by linarith) hge
  calc
    200 * uParam R r ^ (1000 * r - 80 * r - 9)
        ≤ 200 * uParam R r ^ (800 * r + 1) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (200 * uParam R r) * uParam R r ^ (800 * r) := by rw [pow_succ]; ring
    _ ≤ 1 * uParam R r ^ (800 * r) := by
      apply mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hu_pos.le _)
    _ = uParam R r ^ (800 * r) := one_mul _

/-- Exact `E ||G||_F^2` bound from Section 1:
`u^(800*r) + 2 * R^2 * u^4 <= 1 / (100 * R)`. -/
theorem tail_G_bound_le {R r : ℕ} (hR : 2 ≤ R) (hr : 1 ≤ r) :
    uParam R r ^ (800 * r) + 2 * (R : ℝ) ^ 2 * uParam R r ^ 4 ≤ 1 / (100 * (R : ℝ)) := by
  have hu_pos := uParam_pos hR r
  have hu_le := uParam_le hR r
  have hR' : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hu_le_one : uParam R r ≤ 1 := by
    have := uParam_le_half hR r; linarith
  have h1 : uParam R r ^ (800 * r) ≤ uParam R r := by
    calc
      uParam R r ^ (800 * r) ≤ uParam R r ^ 1 :=
        pow_le_pow_of_le_one hu_pos.le hu_le_one (by omega)
      _ = uParam R r := pow_one _
  have h2 : uParam R r ^ 4 ≤ uParam R r ^ 2 :=
    pow_le_pow_of_le_one hu_pos.le hu_le_one (by omega)
  have hR3 : (8 : ℝ) ≤ (R : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by positivity) hR' 3; norm_num at this; exact this
  have hR_le_R3 : (R : ℝ) ≤ (R : ℝ) ^ 3 := by
    have hR2 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith
    have : (R : ℝ) ^ 3 = (R : ℝ) * (R : ℝ) ^ 2 := by ring
    rw [this]; nlinarith
  have hA : uParam R r ≤ 1 / (200 * (R : ℝ)) := by
    refine hu_le.trans ?_
    rw [one_div_le_one_div (by positivity) (by positivity)]
    have h14 : (200 : ℝ) ≤ (10 : ℝ) ^ 14 := by norm_num
    nlinarith
  have hB : 2 * (R : ℝ) ^ 2 * uParam R r ^ 2 ≤ 1 / (200 * (R : ℝ)) := by
    have hsq : uParam R r ^ 2 ≤ (1 / (10 ^ 14 * (R : ℝ) ^ 3)) ^ 2 :=
      pow_le_pow_left₀ hu_pos.le hu_le 2
    have hstep : 2 * (R : ℝ) ^ 2 * (1 / (10 ^ 14 * (R : ℝ) ^ 3)) ^ 2 ≤ 1 / (200 * (R : ℝ)) := by
      have hpos : (0 : ℝ) < (10 ^ 14 * (R : ℝ) ^ 3) ^ 2 := by positivity
      rw [one_div_pow, mul_one_div, div_le_div_iff₀ hpos (by positivity)]
      have hpow6 : (10 ^ 14 * (R : ℝ) ^ 3) ^ 2 = 10 ^ 28 * (R : ℝ) ^ 3 * (R : ℝ) ^ 3 := by ring
      have hmul_eq : 2 * (R : ℝ) ^ 2 * (200 * (R : ℝ)) = 400 * (R : ℝ) ^ 3 := by ring
      rw [hpow6, hmul_eq]
      nlinarith
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans hstep
  have hC : 2 * (R : ℝ) ^ 2 * uParam R r ^ 4 ≤ 1 / (200 * (R : ℝ)) :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans hB
  have hsum : 1 / (200 * (R : ℝ)) + 1 / (200 * (R : ℝ)) = 1 / (100 * (R : ℝ)) := by ring
  linarith

/-- Exact inductive arm addition step from Section 1 (Eq. 4):
`r + arm(j) + 1 / (100 * R) <= 2 * r - 1 + r / (10 * R)`. -/
theorem halving_arm_step {R r : ℕ} (hR : 2 ≤ R) (hr : 1 ≤ r) :
    let j := r / 2
    let arm : ℝ := if j = 0 then 1 / (100 * (R : ℝ)) else 2 * (j : ℝ) - 1 + (j : ℝ) / (10 * (R : ℝ))
    (r : ℝ) + arm + 1 / (100 * (R : ℝ)) ≤ 2 * (r : ℝ) - 1 + (r : ℝ) / (10 * (R : ℝ)) := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  dsimp only
  split_ifs with hj
  · -- j = 0, so r = 1
    have hr1 : r = 1 := by omega
    subst hr1
    simp only [Nat.cast_one]
    have h1 : 1 / (100 * (R : ℝ)) + 1 / (100 * (R : ℝ)) ≤ 1 / (10 * (R : ℝ)) := by
      rw [show 1 / (100 * (R : ℝ)) + 1 / (100 * (R : ℝ)) = 2 / (100 * (R : ℝ)) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  · -- j >= 1, so 2 * j <= r and r - j >= 1
    have h2j : 2 * (r / 2) ≤ r := Nat.mul_div_le r 2
    have h2j' : 2 * ((r / 2 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast h2j
    have hdiff : (1 : ℝ) ≤ (r : ℝ) - ((r / 2 : ℕ) : ℝ) := by
      have : r / 2 + 1 ≤ r := by omega
      have hcast : ((r / 2 : ℕ) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast this
      linarith
    have hfrac : 1 / (100 * (R : ℝ)) ≤ ((r : ℝ) - ((r / 2 : ℕ) : ℝ)) / (10 * (R : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hsub : ((r : ℝ) - ((r / 2 : ℕ) : ℝ)) / (10 * (R : ℝ)) =
        (r : ℝ) / (10 * (R : ℝ)) - ((r / 2 : ℕ) : ℝ) / (10 * (R : ℝ)) := by ring
    linarith

end SecantQuant
