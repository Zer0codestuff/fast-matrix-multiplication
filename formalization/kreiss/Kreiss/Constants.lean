import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Kreiss

def Cstar (n : ℕ) : ℝ := (n : ℝ)^n / ((n - 1 : ℕ) : ℝ)^(n - 1)
def F (n : ℕ) : ℝ := Cstar n / (n - 1/2 : ℝ)
def LambdaStar (n N : ℕ) : ℝ := n - 1/2 - (N - 1/2 : ℝ) * Cstar n / Cstar N

@[simp] theorem Cstar_one : Cstar 1 = 1 := by norm_num [Cstar]
@[simp] theorem Cstar_two : Cstar 2 = 4 := by norm_num [Cstar]

theorem Cstar_succ (k : ℕ) : Cstar (k+1) = ((k:ℝ)+1)^(k+1) / (k:ℝ)^k := by
  simp [Cstar]

theorem Cstar_pos (k : ℕ) : 0 < Cstar k := by
  match k with
  | 0 => norm_num [Cstar]
  | 1 => simp
  | k+2 => rw [Cstar_succ]; positivity

theorem radius_eq (k : ℕ) (hk : k ≠ 0) :
    (((k:ℝ)+1)/k - 1) * (((k:ℝ)+1)/k)⁻¹ ^ (k+1) = 1 / Cstar (k+1) := by
  have hp : (0:ℝ) < k := by positivity
  rw [Cstar_succ, inv_div, div_pow, pow_succ (k:ℝ)]
  field_simp
  ring

/-- The weighted maximum in (9.1), in the exterior coordinate. -/
theorem radius_bound (k : ℕ) {r : ℝ} (hr : 1 < r) :
    (r-1) * r⁻¹ ^ (k+1) ≤ 1 / Cstar (k+1) := by
  have hr0 : 0 < r := by linarith
  by_cases hk : k = 0
  · subst k
    simp only [zero_add, Cstar_one, pow_one, div_one]
    rw [← div_eq_mul_inv, div_le_iff₀ hr0]
    linarith
  have hp : (0:ℝ) < k := by positivity
  have h := one_add_mul_le_pow (a := (k:ℝ) * r / (k+1) - 1)
    (by have : 0 < (k:ℝ) * r / (k+1) := by positivity
        linarith) (k+1)
  rw [add_sub_cancel, Nat.cast_add, Nat.cast_one, div_pow, mul_pow, pow_succ (k:ℝ)] at h
  rw [Cstar_succ, inv_pow]
  field_simp at h ⊢
  nlinarith
end Kreiss
