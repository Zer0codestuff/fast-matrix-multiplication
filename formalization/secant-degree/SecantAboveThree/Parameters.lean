import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Parameter Arithmetic for the Above-Three Bound

Unconditional parameter definitions and real/integer bounds for Section 3,
assembling the explicit `3 * d + 6000 * p^(9/10)` budget (Eq. 1) and the
`Omega_c(d^(10/9))` degree consequence for every fixed `c > 3`.
-/

noncomputable section
namespace SecantAboveThree

def Q_param (p : ℕ) : ℕ := ⌈(p : ℝ) ^ (1 / 10 : ℝ)⌉₊
def U_param (p : ℕ) : ℕ := ⌈(p : ℝ) ^ (3 / 10 : ℝ)⌉₊
def H1_param (p : ℕ) : ℕ := ⌈(p : ℝ) ^ (9 / 10 : ℝ)⌉₊
def H2_param (p : ℕ) : ℕ := ⌈(p : ℝ) ^ (7 / 10 : ℝ)⌉₊
def w_param (p : ℕ) : ℕ := Q_param p ^ 2 + 2 * Q_param p * U_param p

private theorem ceil_le_two_mul {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  have hlt : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  linarith

private theorem one_le_rpow_of_pos {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα : 0 ≤ α) :
    (1 : ℝ) ≤ (p : ℝ) ^ α :=
  Real.one_le_rpow (by exact_mod_cast hp) hα

theorem Q_pos {p : ℕ} (hp : 1 ≤ p) : 1 ≤ Q_param p := by
  unfold Q_param
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by
    have := one_le_rpow_of_pos hp (by norm_num : (0 : ℝ) ≤ 1 / 10)
    linarith)).ne'

theorem U_pos {p : ℕ} (hp : 1 ≤ p) : 1 ≤ U_param p := by
  unfold U_param
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by
    have := one_le_rpow_of_pos hp (by norm_num : (0 : ℝ) ≤ 3 / 10)
    linarith)).ne'

theorem H1_pos {p : ℕ} (hp : 1 ≤ p) : 1 ≤ H1_param p := by
  unfold H1_param
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by
    have := one_le_rpow_of_pos hp (by norm_num : (0 : ℝ) ≤ 9 / 10)
    linarith)).ne'

theorem H2_pos {p : ℕ} (hp : 1 ≤ p) : 1 ≤ H2_param p := by
  unfold H2_param
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by
    have := one_le_rpow_of_pos hp (by norm_num : (0 : ℝ) ≤ 7 / 10)
    linarith)).ne'

theorem Q_le_U {p : ℕ} (hp : 1 ≤ p) : Q_param p ≤ U_param p := by
  unfold Q_param U_param
  exact Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) (by norm_num))

theorem Q_le_two_rpow {p : ℕ} (hp : 1 ≤ p) :
    (Q_param p : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 10 : ℝ) :=
  ceil_le_two_mul (one_le_rpow_of_pos hp (by norm_num))

theorem U_le_two_rpow {p : ℕ} (hp : 1 ≤ p) :
    (U_param p : ℝ) ≤ 2 * (p : ℝ) ^ (3 / 10 : ℝ) :=
  ceil_le_two_mul (one_le_rpow_of_pos hp (by norm_num))

theorem H1_le_two_rpow {p : ℕ} (hp : 1 ≤ p) :
    (H1_param p : ℝ) ≤ 2 * (p : ℝ) ^ (9 / 10 : ℝ) :=
  ceil_le_two_mul (one_le_rpow_of_pos hp (by norm_num))

theorem H2_le_two_rpow {p : ℕ} (hp : 1 ≤ p) :
    (H2_param p : ℝ) ≤ 2 * (p : ℝ) ^ (7 / 10 : ℝ) :=
  ceil_le_two_mul (one_le_rpow_of_pos hp (by norm_num))

/-- `w = Q^2 + 2 * Q * U <= 3 * Q * U` whenever `Q <= U`. -/
theorem w_le_three_Q_U {Q U : ℕ} (hQU : Q ≤ U) :
    Q ^ 2 + 2 * Q * U ≤ 3 * Q * U := by
  have h1 : Q ^ 2 ≤ Q * U := by
    rw [sq]
    exact Nat.mul_le_mul_left Q hQU
  linarith

/-- Pure polynomial bound `(3*Q - 1) * (3*w^2 + 1) <= 84 * Q^3 * U^2` for `1 <= Q <= U`. -/
theorem pfaffian_error_poly {Q U : ℕ} (hQ : 1 ≤ Q) (hQU : Q ≤ U) :
    (3 * Q - 1) * (3 * (Q ^ 2 + 2 * Q * U) ^ 2 + 1) ≤ 84 * Q ^ 3 * U ^ 2 := by
  have hw : Q ^ 2 + 2 * Q * U ≤ 3 * Q * U := w_le_three_Q_U hQU
  have hw2 : (Q ^ 2 + 2 * Q * U) ^ 2 ≤ (3 * Q * U) ^ 2 := Nat.pow_le_pow_left hw 2
  have hU : 1 ≤ U := le_trans hQ hQU
  have h1 : 1 ≤ Q ^ 2 * U ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hfac : 3 * (Q ^ 2 + 2 * Q * U) ^ 2 + 1 ≤ 28 * Q ^ 2 * U ^ 2 := by
    have : 3 * (3 * Q * U) ^ 2 = 27 * Q ^ 2 * U ^ 2 := by ring
    linarith
  have h3Q : 3 * Q - 1 ≤ 3 * Q := Nat.sub_le _ _
  calc
    (3 * Q - 1) * (3 * (Q ^ 2 + 2 * Q * U) ^ 2 + 1)
      ≤ (3 * Q) * (28 * Q ^ 2 * U ^ 2) := Nat.mul_le_mul h3Q hfac
    _ = 84 * Q ^ 3 * U ^ 2 := by ring

theorem pfaffian_error_rpow {p : ℕ} (hp : 1 ≤ p) :
    (((3 * Q_param p - 1) * (3 * w_param p ^ 2 + 1) : ℕ) : ℝ) ≤ 2688 * (p : ℝ) ^ (9 / 10 : ℝ) := by
  have hpoly : (((3 * Q_param p - 1) * (3 * w_param p ^ 2 + 1) : ℕ) : ℝ) ≤
      84 * (Q_param p : ℝ) ^ 3 * (U_param p : ℝ) ^ 2 := by
    exact_mod_cast pfaffian_error_poly (Q_pos hp) (Q_le_U hp)
  have hQ3 : (Q_param p : ℝ) ^ 3 ≤ 8 * (p : ℝ) ^ (3 / 10 : ℝ) := by
    have h := pow_le_pow_left₀ (by positivity) (Q_le_two_rpow hp) 3
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)] at h
    norm_num at h
    exact h
  have hU2 : (U_param p : ℝ) ^ 2 ≤ 4 * (p : ℝ) ^ (3 / 5 : ℝ) := by
    have h := pow_le_pow_left₀ (by positivity) (U_le_two_rpow hp) 2
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)] at h
    norm_num at h
    exact h
  have hprod : (Q_param p : ℝ) ^ 3 * (U_param p : ℝ) ^ 2 ≤ 32 * (p : ℝ) ^ (9 / 10 : ℝ) := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
    calc
      (Q_param p : ℝ) ^ 3 * (U_param p : ℝ) ^ 2
        ≤ (8 * (p : ℝ) ^ (3 / 10 : ℝ)) * (4 * (p : ℝ) ^ (3 / 5 : ℝ)) :=
          mul_le_mul hQ3 hU2 (by positivity) (by positivity)
      _ = 32 * ((p : ℝ) ^ (3 / 10 : ℝ) * (p : ℝ) ^ (3 / 5 : ℝ)) := by ring
      _ = 32 * (p : ℝ) ^ (9 / 10 : ℝ) := by
          rw [← Real.rpow_add hp0]
          norm_num
  linarith

theorem singleton_error_rpow {p : ℕ} (hp : 1 ≤ p) :
    (((Q_param p + U_param p) ^ 3 : ℕ) : ℝ) ≤ 64 * (p : ℝ) ^ (9 / 10 : ℝ) := by
  have hsum : (Q_param p : ℝ) + (U_param p : ℝ) ≤ 4 * (p : ℝ) ^ (3 / 10 : ℝ) := by
    have hQU : (Q_param p : ℝ) ≤ (U_param p : ℝ) := by exact_mod_cast Q_le_U hp
    have hU := U_le_two_rpow hp
    linarith
  have h3 := pow_le_pow_left₀ (by positivity) hsum 3
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)] at h3
  norm_num at h3
  simpa using h3

theorem extra_H1_rpow {p : ℕ} (hp : 1 ≤ p) :
    (2 * (H1_param p : ℝ)) ≤ 4 * (p : ℝ) ^ (9 / 10 : ℝ) := by
  linarith [H1_le_two_rpow hp]

theorem region_Y_error_rpow {p : ℕ} (hp : 1 ≤ p) :
    16 * (p : ℝ) ^ (2 / 3 : ℝ) * (H2_param p : ℝ) ^ (1 / 3 : ℝ) ≤ 21 * (p : ℝ) ^ (9 / 10 : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hH2 : (H2_param p : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 / 3 : ℝ) * (p : ℝ) ^ (7 / 30 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) (H2_le_two_rpow hp) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hp0.le] at h
    norm_num at h
    exact h
  have hconst : 16 * (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 21 := by
    have hpow : (16 * (2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 ≤ (21 : ℝ) ^ 3 := by
      rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by norm_num) hpow
  calc
    16 * (p : ℝ) ^ (2 / 3 : ℝ) * (H2_param p : ℝ) ^ (1 / 3 : ℝ)
      ≤ 16 * (p : ℝ) ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ (1 / 3 : ℝ) * (p : ℝ) ^ (7 / 30 : ℝ)) :=
        mul_le_mul_of_nonneg_left hH2 (by positivity)
    _ = (16 * (2 : ℝ) ^ (1 / 3 : ℝ)) * ((p : ℝ) ^ (2 / 3 : ℝ) * (p : ℝ) ^ (7 / 30 : ℝ)) := by ring
    _ = (16 * (2 : ℝ) ^ (1 / 3 : ℝ)) * (p : ℝ) ^ (9 / 10 : ℝ) := by
        rw [← Real.rpow_add hp0]
        norm_num
    _ ≤ 21 * (p : ℝ) ^ (9 / 10 : ℝ) := mul_le_mul_of_nonneg_right hconst (by positivity)

theorem region_Z_cost_rpow {p : ℕ} (hp : 1 ≤ p) :
    12 * ((H1_param p : ℝ) + (H2_param p : ℝ)) + 3000 * (p : ℝ) ^ (9 / 10 : ℝ) ≤
      3048 * (p : ℝ) ^ (9 / 10 : ℝ) := by
  have hH1 := H1_le_two_rpow hp
  have hH2 : (H2_param p : ℝ) ≤ 2 * (p : ℝ) ^ (9 / 10 : ℝ) := by
    refine (H2_le_two_rpow hp).trans ?_
    have := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp : (1 : ℝ) ≤ p)
      (by norm_num : (7 / 10 : ℝ) ≤ 9 / 10)
    linarith
  linarith

/-- Total Section 3 budget combining singletons, Region X (Eq. 2), Region Y (Eq. 3),
and Region Z (S (11)) yields `<= 3 * d + 6000 * p^(9/10)`. -/
theorem total_above_three_budget {p : ℕ} (hp : 1 ≤ p) (d : ℕ) :
    (((Q_param p + U_param p) ^ 3 : ℕ) : ℝ) +
      (2 * ((d : ℝ) + (H1_param p : ℝ)) +
        (((3 * Q_param p - 1) * (3 * w_param p ^ 2 + 1) : ℕ) : ℝ)) +
      ((d : ℝ) + 16 * (p : ℝ) ^ (2 / 3 : ℝ) * (H2_param p : ℝ) ^ (1 / 3 : ℝ)) +
      (12 * ((H1_param p : ℝ) + (H2_param p : ℝ)) + 3000 * (p : ℝ) ^ (9 / 10 : ℝ)) ≤
      3 * (d : ℝ) + 6000 * (p : ℝ) ^ (9 / 10 : ℝ) := by
  have h1 := singleton_error_rpow hp
  have h2 := extra_H1_rpow hp
  have h3 := pfaffian_error_rpow hp
  have h4 := region_Y_error_rpow hp
  have h5 := region_Z_cost_rpow hp
  have hnn : 0 ≤ (p : ℝ) ^ (9 / 10 : ℝ) := by positivity
  linarith

/-- Excluded degrees whenever `r > 3 * d`: every `p <= ((r - 3*d)/6000)^(10/9)`
satisfies `3*d + 6000*p^(9/10) <= r`. -/
theorem excluded_degree_bound {d r p : ℕ} (hr : 3 * d < r)
    (hp : (p : ℝ) ≤ (((r : ℝ) - 3 * (d : ℝ)) / 6000) ^ (10 / 9 : ℝ)) :
    3 * (d : ℝ) + 6000 * (p : ℝ) ^ (9 / 10 : ℝ) ≤ (r : ℝ) := by
  have hdiff : 0 ≤ ((r : ℝ) - 3 * (d : ℝ)) / 6000 := by
    have : (3 * d : ℝ) < (r : ℝ) := by exact_mod_cast hr
    linarith
  have h := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 9 / 10)
  rw [← Real.rpow_mul hdiff, show (10 / 9 : ℝ) * (9 / 10) = 1 by norm_num, Real.rpow_one] at h
  linarith

/-- Asymptotic `Omega_c(d^(10/9))` degree consequence for every fixed `c > 3`. -/
theorem omega_ten_ninths_budget {c : ℝ} (hc : 3 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ p : ℕ,
      (p : ℝ) ≤ δ * (d : ℝ) ^ (10 / 9 : ℝ) →
      3 * (d : ℝ) + 6000 * (p : ℝ) ^ (9 / 10 : ℝ) ≤ (⌊c * (d : ℝ)⌋₊ : ℝ) := by
  let δ : ℝ := ((c - 3) / 12000) ^ (10 / 9 : ℝ)
  have hδ : 0 < δ := by
    unfold δ
    have : 0 < (c - 3) / 12000 := by linarith
    exact Real.rpow_pos_of_pos this _
  let d₀ : ℕ := ⌈2 / (c - 3)⌉₊ + 1
  refine ⟨δ, hδ, d₀, fun d hd p hp => ?_⟩
  have hd_ge : 2 / (c - 3) ≤ (d : ℝ) := by
    have h1 : (⌈2 / (c - 3)⌉₊ : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (show ⌈2 / (c - 3)⌉₊ ≤ d by omega)
    exact (Nat.le_ceil _).trans h1
  have hcd_gap : 1 ≤ ((c - 3) / 2) * (d : ℝ) := by
    have hcm : 0 < c - 3 := by linarith
    have hmul := (div_le_iff₀ hcm).mp hd_ge
    linarith
  have hfloor : c * (d : ℝ) - 1 < (⌊c * (d : ℝ)⌋₊ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (c * (d : ℝ))
    linarith
  have hpow : (p : ℝ) ^ (9 / 10 : ℝ) ≤ ((c - 3) / 12000) * (d : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 9 / 10)
    rw [Real.mul_rpow hδ.le (by positivity), ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ d)] at h
    have hδp : δ ^ (9 / 10 : ℝ) = (c - 3) / 12000 := by
      unfold δ
      rw [← Real.rpow_mul (by linarith : 0 ≤ (c - 3) / 12000)]
      norm_num
    rw [hδp, show (10 / 9 : ℝ) * (9 / 10) = 1 by norm_num, Real.rpow_one] at h
    exact h
  linarith

end SecantAboveThree
