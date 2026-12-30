import SecantQuant.Thresholds
import SecantQuant.Potential
import SecantQuant.ScaleSeparation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace SecantQuant
open Real Filter Topology

/-!
# Section 7 quantitative parameter chain, accounting, telescoping, and Eq. (1) specialization

Unconditional formalization of Section 7:
1. Full explicit parameter chain:
   - `Lmax K = ceil(600 * B0(K)^2) + 1`
   - `Hmax K = 3 * Lmax K`
   - `UParam C_U K = exp (C_U * (log (2 * K))^2)` (with explicit `C_U = 4000` dominating `log(1/delta_H)`)
   - `MParam C_U K = ceil (exp (UParam C_U K)^2)`
   - `hBarParam C_U K = hScale (Lmax K) (MParam C_U K) (T0Param K)`
   - `p0Param C_U K = ceil ((MParam C_U K * hBarParam C_U K)^100)`
2. Unconditional proof of `log (log (p0Param C_U K)) <= C_p * K` (`log_log_p0_linear`).
3. Exact rational accounting inequality for all `K >= 5`:
   `(1 + (lambda + sigma / 2) * K) / (1/2 + 1/(30 * K)) + 1/(100 * K) <= 2 - 1/(20 * K)`.
4. Unconditional telescoping of the local drop (5) to `W(p, d) <= 2*d - d/(20*K)` for
   `p <= K * d` and `p0 <= d / (100 * K)`.
5. Unconditional specialization `K = floor (c * log (log d))` proving the quantitative rate
   of Eq. (1): `exists c0 c1 > 0` such that eventually in `d`,
   `r >= 2 * d - c0 * d / log (log d)` implies every degree `p <= c1 * d * log (log d)`
   is covered within `r` blocks (`W(p, d) <= r`).
-/

/-- Common upper bound on `L = ceil(6 / m)` from `m >= 1 / (100 * B0^2)` (Section 2 & 7). -/
def Lmax (K : ℕ) : ℕ := ⌈600 * (B0Param K) ^ 2⌉₊ + 1

/-- Common upper bound `H = 3 * L` on total initial columns across 3 colors. -/
def Hmax (K : ℕ) : ℕ := 3 * Lmax K

/-- Section 7 signal scale `U = exp(C_U * (log(2 * K))^2)`. -/
def UParam (C_U : ℝ) (K : ℕ) : ℝ := Real.exp (C_U * (Real.log (2 * (K : ℝ))) ^ 2)

/-- Section 7 ratio cutoff `M = ceil(exp(U^2))`. -/
def MParam (C_U : ℝ) (K : ℕ) : ℕ := ⌈Real.exp ((UParam C_U K) ^ 2)⌉₊

/-- Section 7 common upper bound `h_bar` on `h_{T_0}` starting from `Lmax K`. -/
def hBarParam (C_U : ℝ) (K : ℕ) : ℕ := hScale (Lmax K) (MParam C_U K) (T0Param K)

/-- Section 7 starting active size `p_0(K) = ceil((M * h_bar)^100)`. -/
def p0Param (C_U : ℝ) (K : ℕ) : ℕ :=
  ⌈(((MParam C_U K : ℝ) * (hBarParam C_U K : ℝ)) ^ 100)⌉₊

lemma Lmax_eq (K : ℕ) : Lmax K = 6000000 * K ^ 4 + 1 := by
  unfold Lmax B0Param
  have hval : 600 * (100 * (K : ℝ) ^ 2) ^ 2 = ((6000000 * K ^ 4 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hval, Nat.ceil_natCast]

lemma Lmax_ge_two (K : ℕ) (hK : 1 ≤ K) : 2 ≤ Lmax K := by
  rw [Lmax_eq]
  have : 1 ≤ K ^ 4 := Nat.one_le_pow 4 K hK
  omega

lemma Hmax_ge_two (K : ℕ) (hK : 1 ≤ K) : 2 ≤ Hmax K := by
  unfold Hmax; have := Lmax_ge_two K hK; omega

lemma two_mul_Hmax_le_pow {K : ℕ} (hK : 5 ≤ K) :
    2 * (Hmax K : ℝ) ≤ (2 * (K : ℝ)) ^ 12 := by
  unfold Hmax
  rw [Lmax_eq]
  push_cast
  have hK' : (5 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK4 : (625 : ℝ) ≤ (K : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) hK' 4; norm_num at this; exact this
  have hK8 : (390625 : ℝ) ≤ (K : ℝ) ^ 8 := by
    have : (K : ℝ) ^ 8 = ((K : ℝ) ^ 4) ^ 2 := by ring
    rw [this]; nlinarith
  have hpow : (2 * (K : ℝ)) ^ 12 = 4096 * (K : ℝ) ^ 8 * (K : ℝ) ^ 4 := by ring
  rw [hpow]
  nlinarith

/-- Explicit domination of Section 1's `log(1 / delta_{Hmax})` by `UParam 4000 K` for all `K >= 5`. -/
theorem log_inv_delta_Hmax_le_U {K : ℕ} (hK : 5 ≤ K) :
    Real.log (1 / delta (Hmax K) (Hmax K)) ≤ UParam 4000 K := by
  have hH2 : 2 ≤ Hmax K := Hmax_ge_two K (by omega)
  have h1 := log_inv_delta_le hH2 (le_refl (Hmax K))
  refine h1.trans ?_
  unfold UParam
  apply Real.exp_le_exp.mpr
  have h2H_pos : (0 : ℝ) < 2 * (Hmax K : ℝ) := by
    have : (2 : ℝ) ≤ Hmax K := by exact_mod_cast hH2
    positivity
  have hlog_le : Real.log (2 * (Hmax K : ℝ)) ≤ 12 * Real.log (2 * (K : ℝ)) := by
    calc
      Real.log (2 * (Hmax K : ℝ)) ≤ Real.log ((2 * (K : ℝ)) ^ 12) :=
        Real.log_le_log h2H_pos (two_mul_Hmax_le_pow hK)
      _ = 12 * Real.log (2 * (K : ℝ)) := by rw [Real.log_pow]; norm_num
  have hlogH_nn : 0 ≤ Real.log (2 * (Hmax K : ℝ)) := by
    apply Real.log_nonneg
    have : (2 : ℝ) ≤ Hmax K := by exact_mod_cast hH2
    linarith
  have hsq : (Real.log (2 * (Hmax K : ℝ))) ^ 2 ≤ (12 * Real.log (2 * (K : ℝ))) ^ 2 :=
    pow_le_pow_left₀ hlogH_nn hlog_le 2
  nlinarith

/-- Elementary inequality `(log x)^2 <= 4 * x` for all `x >= 1`. -/
lemma log_sq_le_four_mul {x : ℝ} (hx : 1 ≤ x) : (Real.log x) ^ 2 ≤ 4 * x := by
  have hx_pos : 0 < x := by linarith
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog_sq : Real.log (Real.sqrt x) ≤ Real.sqrt x :=
    (Real.log_le_sub_one_of_pos hsq_pos).trans (by linarith)
  have hhalf : Real.log (Real.sqrt x) = (1 / 2) * Real.log x := by
    rw [Real.log_sqrt hx_pos.le]; ring
  rw [hhalf] at hlog_sq
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ 2 * Real.sqrt x := by linarith
  have h2 := pow_le_pow_left₀ hlog_nn h1 2
  rw [mul_pow, Real.sq_sqrt hx_pos.le] at h2
  nlinarith

lemma MParam_ge_two {C_U : ℝ} (_hC : 0 ≤ C_U) {K : ℕ} (_hK : 5 ≤ K) : 2 ≤ MParam C_U K := by
  unfold MParam UParam
  have h1 : (1 : ℝ) < Real.exp ((Real.exp (C_U * (Real.log (2 * (K : ℝ))) ^ 2)) ^ 2) := by
    rw [Real.one_lt_exp_iff]
    exact sq_pos_of_pos (Real.exp_pos _)
  have h2 : (1 : ℕ) < ⌈Real.exp ((Real.exp (C_U * (Real.log (2 * (K : ℝ))) ^ 2)) ^ 2)⌉₊ :=
    Nat.lt_ceil.mpr (by simpa using h1)
  omega

lemma p0Param_ge_two {C_U : ℝ} (hC : 0 ≤ C_U) {K : ℕ} (hK : 5 ≤ K) : 2 ≤ p0Param C_U K := by
  unfold p0Param
  have hM2 : 2 ≤ MParam C_U K := MParam_ge_two hC hK
  have hhBar_pos : 1 ≤ hBarParam C_U K := hScale_pos (by have := Lmax_ge_two K (by omega); omega) (by omega) (T0Param K)
  have hMh : (2 : ℝ) ≤ (MParam C_U K : ℝ) * (hBarParam C_U K : ℝ) := by
    have h1 : (2 : ℝ) ≤ (MParam C_U K : ℝ) := by exact_mod_cast hM2
    have h2 : (1 : ℝ) ≤ (hBarParam C_U K : ℝ) := by exact_mod_cast hhBar_pos
    nlinarith
  have h100 : (2 : ℝ) ≤ ((MParam C_U K : ℝ) * (hBarParam C_U K : ℝ)) ^ 100 := by
    calc
      (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ 100 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ ((MParam C_U K : ℝ) * (hBarParam C_U K : ℝ)) ^ 100 :=
        pow_le_pow_left₀ (by norm_num) hMh 100
  have hceil : (2 : ℝ) ≤ (⌈(((MParam C_U K : ℝ) * (hBarParam C_U K : ℝ)) ^ 100)⌉₊ : ℝ) :=
    h100.trans (Nat.le_ceil _)
  exact_mod_cast hceil

private theorem ceil_real_le_twice {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  have h := Nat.ceil_lt_add_one (zero_le_one.trans hx)
  linarith
set_option maxHeartbeats 600000 in
/-- Section 7 double-logarithmic starting-size bound (unconditional):
for any `C_U >= 1` and all `K >= 5`,
`log (log (p0Param C_U K)) <= (2003000 + 16 * C_U) * K`. -/
theorem log_log_p0_linear {C_U : ℝ} (hC : 1 ≤ C_U) {K : ℕ} (hK : 5 ≤ K) :
    Real.log (Real.log (p0Param C_U K : ℝ)) ≤ (2003000 + 16 * C_U) * (K : ℝ) := by
  have hK' : (5 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hM2 : 2 ≤ MParam C_U K := MParam_ge_two (by linarith) hK
  have hL2 : 2 ≤ Lmax K := Lmax_ge_two K (by omega)
  have hM_pos : (0 : ℝ) < (MParam C_U K : ℝ) := by exact_mod_cast (show 0 < MParam C_U K by omega)
  have hL_pos : (0 : ℝ) < (Lmax K : ℝ) := by exact_mod_cast (show 0 < Lmax K by omega)
  have hhBar_pos : 1 ≤ hBarParam C_U K := hScale_pos (by omega) (by omega) (T0Param K)
  have hMh_ge_two : (2 : ℝ) ≤ (MParam C_U K : ℝ) * (hBarParam C_U K : ℝ) := by
    have h1 : (2 : ℝ) ≤ (MParam C_U K : ℝ) := by exact_mod_cast hM2
    have h2 : (1 : ℝ) ≤ (hBarParam C_U K : ℝ) := by exact_mod_cast hhBar_pos
    nlinarith
  have hMh100_ge_one : (1 : ℝ) ≤ ((MParam C_U K : ℝ) * (hBarParam C_U K : ℝ)) ^ 100 :=
    one_le_pow₀ (by linarith)
  have hp0_le : (p0Param C_U K : ℝ) ≤
      2 * ((MParam C_U K : ℝ) * (hBarParam C_U K : ℝ)) ^ 100 := by
    exact ceil_real_le_twice hMh100_ge_one
  have hprod_eq : (MParam C_U K : ℝ) * (hBarParam C_U K : ℝ) =
      ((MParam C_U K : ℝ) * (Lmax K : ℝ)) ^ (2 ^ T0Param K) := by
    unfold hBarParam
    have hnat := mul_hScale_eq (Lmax K) (MParam C_U K) (T0Param K)
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
  have hp0_pos : (0 : ℝ) < (p0Param C_U K : ℝ) := by
    have := p0Param_ge_two (by linarith : 0 ≤ C_U) hK
    exact_mod_cast (show 0 < p0Param C_U K by omega)
  have hlogML_ge_one : (1 : ℝ) ≤ Real.log ((MParam C_U K : ℝ) * (Lmax K : ℝ)) := by
    have hML4 : (4 : ℝ) ≤ (MParam C_U K : ℝ) * (Lmax K : ℝ) := by
      have h1 : (2 : ℝ) ≤ (MParam C_U K : ℝ) := by exact_mod_cast hM2
      have h2 : (2 : ℝ) ≤ (Lmax K : ℝ) := by exact_mod_cast hL2
      exact (show (4 : ℝ) = 2 * 2 by norm_num).le.trans (mul_le_mul h1 h2 (by norm_num) hM_pos.le)
    have he4 : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) he4.le
      _ ≤ Real.log ((MParam C_U K : ℝ) * (Lmax K : ℝ)) := Real.log_le_log (by positivity) hML4
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog_p0 : Real.log (p0Param C_U K : ℝ) ≤
      200 * (2 : ℝ) ^ T0Param K * Real.log ((MParam C_U K : ℝ) * (Lmax K : ℝ)) := by
    calc
      Real.log (p0Param C_U K : ℝ)
          ≤ Real.log (2 * ((MParam C_U K : ℝ) * (hBarParam C_U K : ℝ)) ^ 100) :=
        Real.log_le_log hp0_pos hp0_le
      _ = Real.log 2 + 100 * Real.log ((MParam C_U K : ℝ) * (hBarParam C_U K : ℝ)) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        norm_num
      _ = Real.log 2 + 100 * ((2 : ℝ) ^ T0Param K * Real.log ((MParam C_U K : ℝ) * (Lmax K : ℝ))) := by
        rw [hprod_eq, Real.log_pow]; push_cast; rfl
      _ ≤ 200 * (2 : ℝ) ^ T0Param K * Real.log ((MParam C_U K : ℝ) * (Lmax K : ℝ)) := by
        have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ T0Param K := one_le_pow₀ (by norm_num)
        linarith only [hlog2_le_one, one_le_mul_of_one_le_of_one_le h2pow hlogML_ge_one]
  have hU_ge_one : (1 : ℝ) ≤ UParam C_U K := by
    unfold UParam
    exact Real.one_le_exp (mul_nonneg (by linarith) (sq_nonneg _))
  have hU_sq_ge_one : (1 : ℝ) ≤ (UParam C_U K) ^ 2 := one_le_pow₀ hU_ge_one
  have hlogM_le : Real.log (MParam C_U K : ℝ) ≤ 2 * (UParam C_U K) ^ 2 := by
    unfold MParam
    have hceil : (⌈Real.exp ((UParam C_U K) ^ 2)⌉₊ : ℝ) ≤ 2 * Real.exp ((UParam C_U K) ^ 2) := by
      exact ceil_real_le_twice (Real.one_le_exp (sq_nonneg _))
    calc
      Real.log (⌈Real.exp ((UParam C_U K) ^ 2)⌉₊ : ℝ)
          ≤ Real.log (2 * Real.exp ((UParam C_U K) ^ 2)) :=
        Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) (Nat.le_ceil _)) hceil
      _ = Real.log 2 + (UParam C_U K) ^ 2 := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ 2 * (UParam C_U K) ^ 2 := by linarith
  have hlogL_le : Real.log (Lmax K : ℝ) ≤ 12 * (UParam C_U K) ^ 2 := by
    have hL_le : (Lmax K : ℝ) ≤ (2 * (K : ℝ)) ^ 12 := by
      have h1 : (Lmax K : ℝ) ≤ 2 * (Hmax K : ℝ) := by
        unfold Hmax; push_cast; linarith [hL_pos]
      exact h1.trans (two_mul_Hmax_le_pow hK)
    have hlog2K_le : Real.log (2 * (K : ℝ)) ≤ UParam C_U K := by
      have hlog2K_ge_one : (1 : ℝ) ≤ Real.log (2 * (K : ℝ)) := by
        have h4 : (4 : ℝ) ≤ 2 * (K : ℝ) := by linarith
        have he4 : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
        calc
          (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) he4.le
          _ ≤ Real.log (2 * (K : ℝ)) := Real.log_le_log (by positivity) h4
      have hsq_ge : Real.log (2 * (K : ℝ)) ≤ C_U * (Real.log (2 * (K : ℝ))) ^ 2 :=
        (le_self_pow₀ hlog2K_ge_one (by decide : (2 : ℕ) ≠ 0)).trans
          (le_mul_of_one_le_left (sq_nonneg _) hC)
      exact hsq_ge.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    calc
      Real.log (Lmax K : ℝ) ≤ Real.log ((2 * (K : ℝ)) ^ 12) := Real.log_le_log hL_pos hL_le
      _ = 12 * Real.log (2 * (K : ℝ)) := by rw [Real.log_pow]; norm_num
      _ ≤ 12 * UParam C_U K := by linarith
      _ ≤ 12 * (UParam C_U K) ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hU_ge_one (by decide)) (by norm_num)
  have hlogML_le : Real.log ((MParam C_U K : ℝ) * (Lmax K : ℝ)) ≤ 14 * (UParam C_U K) ^ 2 := by
    rw [Real.log_mul hM_pos.ne' hL_pos.ne']
    linarith
  have hlog_p0_pos : 0 < Real.log (p0Param C_U K : ℝ) := by
    have hp0_ge2 : (2 : ℝ) ≤ (p0Param C_U K : ℝ) := by
      exact_mod_cast p0Param_ge_two (by linarith : 0 ≤ C_U) hK
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    exact lt_of_lt_of_le hlog2_pos (Real.log_le_log (by norm_num) hp0_ge2)
  have hlog_p0_le2 : Real.log (p0Param C_U K : ℝ) ≤
      2800 * (2 : ℝ) ^ T0Param K * (UParam C_U K) ^ 2 := by
    calc
      Real.log (p0Param C_U K : ℝ)
          ≤ 200 * (2 : ℝ) ^ T0Param K * Real.log ((MParam C_U K : ℝ) * (Lmax K : ℝ)) := hlog_p0
      _ ≤ 200 * (2 : ℝ) ^ T0Param K * (14 * (UParam C_U K) ^ 2) :=
        mul_le_mul_of_nonneg_left hlogML_le (by positivity)
      _ = 2800 * (2 : ℝ) ^ T0Param K * (UParam C_U K) ^ 2 := by ring
  have hlog2800 : Real.log 2800 ≤ 2800 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2800)).trans (by norm_num)
  have hlogsq : (Real.log (2 * (K : ℝ))) ^ 2 ≤ 8 * (K : ℝ) := by
    have := log_sq_le_four_mul (by linarith : (1 : ℝ) ≤ 2 * (K : ℝ))
    linarith
  have hT0_eq : (T0Param K : ℝ) = 2000000 * (K : ℝ) := by
    rw [T0Param_eq (by omega)]; push_cast; rfl
  calc
    Real.log (Real.log (p0Param C_U K : ℝ))
        ≤ Real.log (2800 * (2 : ℝ) ^ T0Param K * (UParam C_U K) ^ 2) :=
      Real.log_le_log hlog_p0_pos hlog_p0_le2
    _ = Real.log 2800 + (T0Param K : ℝ) * Real.log 2 +
          2 * C_U * (Real.log (2 * (K : ℝ))) ^ 2 := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      unfold UParam
      rw [Real.log_exp]
      ring
    _ ≤ 2800 + (2000000 * (K : ℝ)) * 1 + 2 * C_U * (8 * (K : ℝ)) := by
      have h1 : (T0Param K : ℝ) * Real.log 2 ≤ (2000000 * (K : ℝ)) * 1 := by
        rw [hT0_eq]
        exact mul_le_mul_of_nonneg_left hlog2_le_one (by positivity)
      have h2 : 2 * C_U * (Real.log (2 * (K : ℝ))) ^ 2 ≤ 2 * C_U * (8 * (K : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogsq (by positivity)
      linarith
    _ ≤ (2003000 + 16 * C_U) * (K : ℝ) := by linarith only [hK']

/-! ## Section 7 exact rational accounting inequality and telescoping -/

/-- Exact Section 7 rational accounting inequality (unconditional for all `K >= 5`):
`(1 + (lambda + sigma / 2) * K) / (1/2 + 1/(30 * K)) + 1/(100 * K) <= 2 - 1/(20 * K)`. -/
theorem endpoint_accounting_ineq {K : ℕ} (hK : 5 ≤ K) :
    (1 + (lambdaParam K + sigmaParam K / 2) * (K : ℝ)) / (1 / 2 + 1 / (30 * (K : ℝ))) +
      1 / (100 * (K : ℝ)) ≤ 2 - 1 / (20 * (K : ℝ)) := by
  have hK' : (5 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hsig_le : sigmaParam K ≤ 1 / (100 * (K : ℝ) ^ 2) := by
    unfold sigmaParam
    rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
    have hK2 : (25 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
    have hK4 : (625 : ℝ) ≤ (K : ℝ) ^ 4 := by
      have : (K : ℝ) ^ 4 = ((K : ℝ) ^ 2) ^ 2 := by ring
      rw [this]; nlinarith
    have hK18 : (100 : ℝ) ≤ (K : ℝ) ^ 18 := by
      have h1 : (K : ℝ) ^ 4 ≤ (K : ℝ) ^ 18 := pow_le_pow_right₀ (by linarith) (by omega)
      linarith
    have h20 : (K : ℝ) ^ 20 = (K : ℝ) ^ 18 * (K : ℝ) ^ 2 := by ring
    rw [h20]
    nlinarith
  have hnum_le : 1 + (lambdaParam K + sigmaParam K / 2) * (K : ℝ) ≤
      1 + 3 / (200 * (K : ℝ)) := by
    unfold lambdaParam
    have h1 : (1 / (100 * (K : ℝ) ^ 2) + sigmaParam K / 2) * (K : ℝ) ≤
        (1 / (100 * (K : ℝ) ^ 2) + (1 / (100 * (K : ℝ) ^ 2)) / 2) * (K : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hKpos.le
    have h2 : (1 / (100 * (K : ℝ) ^ 2) + (1 / (100 * (K : ℝ) ^ 2)) / 2) * (K : ℝ) =
        3 / (200 * (K : ℝ)) := by field_simp; ring
    linarith
  have hden_pos : (0 : ℝ) < 1 / 2 + 1 / (30 * (K : ℝ)) := by positivity
  have hstep : (1 + 3 / (200 * (K : ℝ))) / (1 / 2 + 1 / (30 * (K : ℝ))) +
      1 / (100 * (K : ℝ)) ≤ 2 - 1 / (20 * (K : ℝ)) := by
    have hsub : (2 - 1 / (20 * (K : ℝ))) - 1 / (100 * (K : ℝ)) = 2 - 3 / (50 * (K : ℝ)) := by
      field_simp; ring
    rw [← le_sub_iff_add_le, hsub, div_le_iff₀ hden_pos]
    have hlhs : (2 - 3 / (50 * (K : ℝ))) * (1 / 2 + 1 / (30 * (K : ℝ))) =
        1 + 11 / (300 * (K : ℝ)) - 1 / (500 * (K : ℝ) ^ 2) := by
      field_simp; ring
    rw [hlhs]
    have hdiff : 11 / (300 * (K : ℝ)) - 3 / (200 * (K : ℝ)) - 1 / (500 * (K : ℝ) ^ 2) =
        (13 * (K : ℝ) - 12 / 10) / (600 * (K : ℝ) ^ 2) := by
      field_simp; ring
    have hpos_diff : 0 ≤ 11 / (300 * (K : ℝ)) - 3 / (200 * (K : ℝ)) - 1 / (500 * (K : ℝ) ^ 2) := by
      rw [hdiff]
      exact div_nonneg (by linarith) (by positivity)
    linarith
  exact (add_le_add (div_le_div_of_nonneg_right hnum_le hden_pos.le) le_rfl).trans hstep

/-- Telescoping of the quantitative local drop (5) for any abstract descent state space:
If every valid state with `p >= p0` admits a step `(p, Phi) -> (p - b, Phi')` (`1 <= b <= p`)
satisfying Eq. (5) `Phi - Phi' + lambda * b >= 1/2 + 1/(30 * K)`, and below `p0` singletons
cover `p` in `p` blocks, then every valid state is covered in at most
`(Phi + lambda * p) / (1/2 + 1/(30 * K)) + p0` blocks! -/
theorem telescope_local_drop {S : Type*} (valid : S → Prop) (size : S → ℕ) (pot : S → ℝ)
    (covers : S → ℕ → Prop)
    {K p0 : ℕ} (hK : 1 ≤ K)
    (hpot_nn : ∀ s, 0 ≤ pot s)
    (hsingle : ∀ s, size s < p0 → covers s (size s))
    (hstep : ∀ s, valid s → p0 ≤ size s →
      ∃ s', valid s' ∧ size s' < size s ∧
        (1 / 2 + 1 / (30 * (K : ℝ)) ≤
          pot s - pot s' + lambdaParam K * ((size s - size s' : ℕ) : ℝ)) ∧
        (∀ r, covers s' r → covers s (r + 1))) :
    ∀ s, valid s → ∃ r, covers s r ∧
      (r : ℝ) ≤ (pot s + lambdaParam K * (size s : ℝ)) / (1 / 2 + 1 / (30 * (K : ℝ))) + (p0 : ℝ) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hden_pos : (0 : ℝ) < 1 / 2 + 1 / (30 * (K : ℝ)) := by positivity
  have hlam_pos : 0 < lambdaParam K := lambdaParam_pos hK
  intro s hs
  induction hn : size s using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases hsmall : size s < p0
    · refine ⟨size s, hsingle s hsmall, ?_⟩
      have h1 : (size s : ℝ) ≤ (p0 : ℝ) := by exact_mod_cast hsmall.le
      have h2 : 0 ≤ (pot s + lambdaParam K * (size s : ℝ)) / (1 / 2 + 1 / (30 * (K : ℝ))) :=
        div_nonneg (add_nonneg (hpot_nn s) (mul_nonneg hlam_pos.le (Nat.cast_nonneg _))) hden_pos.le
      rw [← hn]; exact h1.trans (le_add_of_nonneg_left h2)
    · push Not at hsmall
      obtain ⟨s', hs', hlt, hdrop, hlift⟩ := hstep s hs hsmall
      obtain ⟨r, hcov, hr_le⟩ := ih (size s') (hn ▸ hlt) s' hs' rfl
      refine ⟨r + 1, hlift r hcov, ?_⟩
      rw [Nat.cast_add, Nat.cast_one]
      have hdiff_cast : ((size s - size s' : ℕ) : ℝ) = (size s : ℝ) - (size s' : ℝ) :=
        Nat.cast_sub (le_of_lt hlt)
      rw [hdiff_cast] at hdrop
      have h1 : (1 : ℝ) ≤ (pot s - pot s' + lambdaParam K * ((size s : ℝ) - (size s' : ℝ))) /
          (1 / 2 + 1 / (30 * (K : ℝ))) := (one_le_div hden_pos).mpr hdrop
      have hadd : (pot s' + lambdaParam K * (size s' : ℝ)) / (1 / 2 + 1 / (30 * (K : ℝ))) +
          (pot s - pot s' + lambdaParam K * ((size s : ℝ) - (size s' : ℝ))) /
            (1 / 2 + 1 / (30 * (K : ℝ))) =
          (pot s + lambdaParam K * (size s : ℝ)) / (1 / 2 + 1 / (30 * (K : ℝ))) := by
        rw [← add_div]; congr 1; ring
      rw [← hn]; linarith only [hr_le, h1, hadd]

/-- Consequence of telescoping for `p <= K * d` and `p0 <= d / (100 * K)`:
if `Phi <= d + (sigma / 2) * p`, then `(r : ℝ) <= 2 * d - d / (20 * K)`. -/
theorem telescoped_budget_le {K p d p0 : ℕ} {pot r : ℝ} (hK : 5 ≤ K)
    (hp : (p : ℝ) ≤ (K : ℝ) * (d : ℝ))
    (hp0 : (p0 : ℝ) ≤ (d : ℝ) / (100 * (K : ℝ)))
    (hpot : pot ≤ (d : ℝ) + (1 / 2) * sigmaParam K * (p : ℝ))
    (hr : r ≤ (pot + lambdaParam K * (p : ℝ)) / (1 / 2 + 1 / (30 * (K : ℝ))) + (p0 : ℝ)) :
    r ≤ 2 * (d : ℝ) - (d : ℝ) / (20 * (K : ℝ)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hden_pos : (0 : ℝ) < 1 / 2 + 1 / (30 * (K : ℝ)) := by positivity
  have hnum : pot + lambdaParam K * (p : ℝ) ≤
      (1 + (lambdaParam K + sigmaParam K / 2) * (K : ℝ)) * (d : ℝ) := by
    have hcoeff_nn : 0 ≤ lambdaParam K + sigmaParam K / 2 := by
      have := lambdaParam_pos (show 1 ≤ K by omega)
      have := sigmaParam_pos (show 1 ≤ K by omega)
      linarith
    calc
      pot + lambdaParam K * (p : ℝ)
          ≤ (d : ℝ) + (lambdaParam K + sigmaParam K / 2) * (p : ℝ) := by linarith
      _ ≤ (d : ℝ) + (lambdaParam K + sigmaParam K / 2) * ((K : ℝ) * (d : ℝ)) := by
        linarith [mul_le_mul_of_nonneg_left hp hcoeff_nn]
      _ = (1 + (lambdaParam K + sigmaParam K / 2) * (K : ℝ)) * (d : ℝ) := by ring
  have hacc := endpoint_accounting_ineq hK
  calc
    r ≤ (pot + lambdaParam K * (p : ℝ)) / (1 / 2 + 1 / (30 * (K : ℝ))) + (p0 : ℝ) := hr
    _ ≤ ((1 + (lambdaParam K + sigmaParam K / 2) * (K : ℝ)) * (d : ℝ)) /
          (1 / 2 + 1 / (30 * (K : ℝ))) + (d : ℝ) / (100 * (K : ℝ)) :=
      add_le_add (div_le_div_of_nonneg_right hnum hden_pos.le) hp0
    _ = ((1 + (lambdaParam K + sigmaParam K / 2) * (K : ℝ)) /
          (1 / 2 + 1 / (30 * (K : ℝ))) + 1 / (100 * (K : ℝ))) * (d : ℝ) := by ring
    _ ≤ (2 - 1 / (20 * (K : ℝ))) * (d : ℝ) := mul_le_mul_of_nonneg_right hacc hd_nn
    _ = 2 * (d : ℝ) - (d : ℝ) / (20 * (K : ℝ)) := by ring

/-! ## Section 7 Main Theorem specialization `K = floor (c * log (log d))` (Eq. 1) -/

/-- Asymptotic specialization theorem (unconditional):
Given ANY starting-size function `p0 : ℕ -> ℕ` satisfying `log (log (p0 K)) <= C_p * K` for `K >= 5`,
and ANY worst-case cover function `W : ℕ -> ℕ -> ℕ` satisfying
`p <= K * d -> p0 K <= d / (100 * K) -> W p d <= 2 * d - d / (20 * K)` for all `K >= 5`,
there exist absolute constants `c0 > 0` and `c1 > 0` such that for all sufficiently large `d`:
whenever `r >= 2 * d - c0 * d / log (log d)` and `p <= c1 * d * log (log d)`, `W p d <= r`! -/
theorem eq1_specialization {p0 : ℕ → ℕ} {C_p : ℝ} (hCp : 0 < C_p)
    (hp0_log : ∀ K ≥ 5, Real.log (Real.log (p0 K : ℝ)) ≤ C_p * (K : ℝ))
    (hp0_ge2 : ∀ K ≥ 5, 2 ≤ p0 K)
    {W : ℕ → ℕ → ℕ}
    (hW : ∀ K : ℕ, 5 ≤ K → ∀ d p : ℕ, (p : ℝ) ≤ (K : ℝ) * (d : ℝ) →
      (p0 K : ℝ) ≤ (d : ℝ) / (100 * (K : ℝ)) →
      (W p d : ℝ) ≤ 2 * (d : ℝ) - (d : ℝ) / (20 * (K : ℝ))) :
    ∃ c0 c1 : ℝ, 0 < c0 ∧ 0 < c1 ∧
      ∀ᶠ d : ℕ in atTop, ∀ r p : ℕ,
        2 * (d : ℝ) - c0 * (d : ℝ) / Real.log (Real.log (d : ℝ)) ≤ (r : ℝ) →
        (p : ℝ) ≤ c1 * (d : ℝ) * Real.log (Real.log (d : ℝ)) →
        W p d ≤ r := by
  let c : ℝ := 1 / (2 * C_p)
  have hc_pos : 0 < c := by positivity
  refine ⟨1 / (20 * c), c / 2, by positivity, by positivity, ?_⟩
  have hlog_top : Tendsto (fun d : ℕ => Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_top : Tendsto (fun d : ℕ => Real.log (Real.log (d : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hev1 : ∀ᶠ d : ℕ in atTop, 6 / c ≤ Real.log (Real.log (d : ℝ)) :=
    hloglog_top.eventually (eventually_ge_atTop (6 / c))
  have hev2 : ∀ᶠ d : ℕ in atTop, 16 ≤ Real.log (d : ℝ) :=
    hlog_top.eventually (eventually_ge_atTop 16)
  have hev3 : ∀ᶠ d : ℕ in atTop,
      100 * c * Real.log (Real.log (d : ℝ)) ≤ Real.exp ((1 / 4) * Real.log (d : ℝ)) := by
    filter_upwards [hlog_top.eventually (eventually_ge_atTop (max 16 ((800 * c) ^ 2)))] with d hd
    have hlog16 : 16 ≤ Real.log (d : ℝ) := le_trans (le_max_left _ _) hd
    have hlog_big : (800 * c) ^ 2 ≤ Real.log (d : ℝ) := le_trans (le_max_right _ _) hd
    have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
    have hll_le : Real.log (Real.log (d : ℝ)) ≤ 2 * Real.sqrt (Real.log (d : ℝ)) := by
      have := log_sq_le_four_mul (by linarith : (1 : ℝ) ≤ Real.log (d : ℝ))
      have hll_nn : 0 ≤ Real.log (Real.log (d : ℝ)) := Real.log_nonneg (by linarith)
      have hsq : (2 * Real.sqrt (Real.log (d : ℝ))) ^ 2 = 4 * Real.log (d : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hlog_pos.le]; ring
      nlinarith [Real.sqrt_nonneg (Real.log (d : ℝ))]
    have hsqrt_le : 200 * c * Real.sqrt (Real.log (d : ℝ)) ≤ (1 / 4) * Real.log (d : ℝ) := by
      have h1 : 800 * c ≤ Real.sqrt (Real.log (d : ℝ)) := Real.le_sqrt_of_sq_le hlog_big
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (Real.log (d : ℝ)))
      rw [Real.mul_self_sqrt hlog_pos.le] at h2
      linarith
    have hexp_ge : (1 / 4) * Real.log (d : ℝ) ≤ Real.exp ((1 / 4) * Real.log (d : ℝ)) := by
      linarith [Real.add_one_le_exp ((1 / 4) * Real.log (d : ℝ))]
    nlinarith
  filter_upwards [hev1, hev2, hev3] with d h1 h2 h3
  set L := Real.log (d : ℝ)
  set LL := Real.log L
  set K : ℕ := ⌊c * LL⌋₊
  have hLL_pos : 0 < LL := by
    have : 0 < 6 / c := by positivity
    linarith
  have hcLL_ge6 : 6 ≤ c * LL := by
    have := (div_le_iff₀ hc_pos).mp h1
    linarith
  have hK_ge5 : 5 ≤ K := by
    have hfl : c * LL - 1 < (K : ℝ) := Nat.sub_one_lt_floor (c * LL)
    have h5lt : (5 : ℕ) < K := by
      have : ((5 : ℕ) : ℝ) < (K : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hK_le : (K : ℝ) ≤ c * LL := Nat.floor_le (by positivity)
  have hK_ge_half : (c / 2) * LL ≤ (K : ℝ) := by
    have hfl : c * LL - 1 < (K : ℝ) := Nat.sub_one_lt_floor (c * LL)
    linarith
  have hp0_bound : (p0 K : ℝ) ≤ (d : ℝ) / (100 * (K : ℝ)) := by
    have hloglog : Real.log (Real.log (p0 K : ℝ)) ≤ (1 / 2) * LL := by
      calc
        Real.log (Real.log (p0 K : ℝ)) ≤ C_p * (K : ℝ) := hp0_log K hK_ge5
        _ ≤ C_p * (c * LL) := mul_le_mul_of_nonneg_left hK_le hCp.le
        _ = (1 / 2) * LL := by unfold c; field_simp
    have hlog_p0_pos : 0 < Real.log (p0 K : ℝ) := by
      have h2 : (2 : ℝ) ≤ (p0 K : ℝ) := by exact_mod_cast hp0_ge2 K hK_ge5
      exact lt_of_lt_of_le (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) h2)
    have hlog_p0_le : Real.log (p0 K : ℝ) ≤ Real.sqrt L := by
      have h1 := Real.exp_le_exp.mpr hloglog
      rw [Real.exp_log hlog_p0_pos] at h1
      have h2 : Real.exp ((1 / 2) * LL) = Real.sqrt L := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith : 0 < L)]
        congr 1; ring
      rwa [h2] at h1
    have hp0_pos : (0 : ℝ) < (p0 K : ℝ) := by
      have : 2 ≤ p0 K := hp0_ge2 K hK_ge5; exact_mod_cast (show 0 < p0 K by omega)
    have hp0_le_exp : (p0 K : ℝ) ≤ Real.exp (Real.sqrt L) := by
      have h1 := Real.exp_le_exp.mpr hlog_p0_le
      rwa [Real.exp_log hp0_pos] at h1
    have h100K_le : 100 * (K : ℝ) ≤ Real.exp ((1 / 4) * L) := by
      calc
        100 * (K : ℝ) ≤ 100 * (c * LL) := by linarith
        _ = 100 * c * LL := by ring
        _ ≤ Real.exp ((1 / 4) * L) := h3
    have hsqrt_quarter : Real.sqrt L + (1 / 4) * L ≤ L := by
      have h4 : 4 ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by linarith)
      have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
      nlinarith
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 100 * (K : ℝ))]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      by_contra hle; push Not at hle
      have hd0 : d = 0 := by
        have : (d : ℝ) ≤ 0 := hle
        exact_mod_cast le_antisymm this (Nat.cast_nonneg d)
      subst hd0
      simp [L] at h2
      linarith
    calc
      (p0 K : ℝ) * (100 * (K : ℝ))
          ≤ Real.exp (Real.sqrt L) * Real.exp ((1 / 4) * L) :=
        mul_le_mul hp0_le_exp h100K_le (by positivity) (Real.exp_pos _).le
      _ = Real.exp (Real.sqrt L + (1 / 4) * L) := (Real.exp_add _ _).symm
      _ ≤ Real.exp L := Real.exp_le_exp.mpr hsqrt_quarter
      _ = (d : ℝ) := Real.exp_log hd_pos
  intro r p hr hp
  have hp_Kd : (p : ℝ) ≤ (K : ℝ) * (d : ℝ) := by
    calc
      (p : ℝ) ≤ (c / 2) * (d : ℝ) * LL := hp
      _ = ((c / 2) * LL) * (d : ℝ) := by ring
      _ ≤ (K : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_right hK_ge_half (Nat.cast_nonneg d)
  have hW_le := hW K hK_ge5 d p hp_Kd hp0_bound
  have hgap : 1 / (20 * c) * (d : ℝ) / LL ≤ (d : ℝ) / (20 * (K : ℝ)) := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have hlhs : 1 / (20 * c) * (d : ℝ) / LL = (d : ℝ) / (20 * (c * LL)) := by field_simp
    rw [hlhs]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by positivity) (by linarith)
  have hW_real : (W p d : ℝ) ≤ (r : ℝ) := by linarith
  exact_mod_cast hW_real

end SecantQuant
