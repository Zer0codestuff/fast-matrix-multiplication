import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Charging and Discrete Sum Bounds for One-Odd Slots

Unconditional analytic and inductive charging estimates for Section 2 (Eq. 3)
and the one-tall-bank charging sum of S (7).
-/

noncomputable section
namespace SecantAboveThree
open Finset

/-- Per-slot charge `(3 / sqrt 2) * (H / s)^(1/3)` at residual size `s` and even height `H`. -/
def oneOddCharge (H s : ℕ) : ℝ :=
  (3 / Real.sqrt 2) * ((H : ℝ) / (s : ℝ)) ^ (1 / 3 : ℝ)

/-- Discrete sum of the decreasing majorant through `p` slots. -/
def oneOddBudget (H p : ℕ) : ℝ :=
  ∑ i ∈ range p, oneOddCharge H (i + 1)

theorem cube_root_step (x : ℝ) (hx : 0 ≤ x) :
    1 / (x + 1) ^ (1 / 3 : ℝ) ≤ (3 / 2 : ℝ) * ((x + 1) ^ (2 / 3 : ℝ) - x ^ (2 / 3 : ℝ)) := by
  have hp : 0 < x + 1 := by positivity
  have hb := rpow_one_add_le_one_add_mul_self
    (show (-1 : ℝ) ≤ -(1 / (x + 1)) by
      rw [neg_le_neg_iff, div_le_iff₀ hp]
      linarith)
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
  rw [show 1 + -(1 / (x + 1)) = x / (x + 1) by field_simp; ring,
    Real.div_rpow hx hp.le, div_le_iff₀ (by positivity)] at hb
  have he : (x + 1) ^ (2 / 3 : ℝ) / (x + 1) = 1 / (x + 1) ^ (1 / 3 : ℝ) := by
    rw [div_eq_div_iff hp.ne' (by positivity), ← Real.rpow_add hp]
    norm_num
  linarith [show x ^ (2 / 3 : ℝ) ≤ (x + 1) ^ (2 / 3 : ℝ) - (2 / 3 : ℝ) * (1 / (x + 1) ^ (1 / 3 : ℝ)) by
    rw [← he]
    convert hb using 1
    ring]

theorem cube_root_sum_bound (p : ℕ) :
    ∑ i ∈ range p, 1 / ((i : ℝ) + 1) ^ (1 / 3 : ℝ) ≤ (3 / 2 : ℝ) * (p : ℝ) ^ (2 / 3 : ℝ) := by
  induction p with
  | zero => simp [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
  | succ p ih =>
    rw [sum_range_succ, Nat.cast_succ]
    linarith [cube_root_step p (by positivity)]

theorem one_odd_const_lt_four : (3 / Real.sqrt 2) * (3 / 2 : ℝ) < 4 := by
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [show (3 / Real.sqrt 2) * (3 / 2 : ℝ) = 9 / (2 * Real.sqrt 2) by ring]
  rw [div_lt_iff₀ (by positivity)]
  have h1 : (9 : ℝ) ^ 2 < (4 * (2 * Real.sqrt 2)) ^ 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  nlinarith [sq_nonneg (9 - 4 * (2 * Real.sqrt 2))]

/-- Strict discrete sum bound `< 4 * p^(2/3) * H^(1/3)` for positive `p` and `H`. -/
theorem one_odd_budget_lt {p H : ℕ} (hp : 0 < p) (hH : 0 < H) :
    oneOddBudget H p < 4 * (p : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) := by
  have he (i : ℕ) :
      oneOddCharge H (i + 1) =
        ((3 / Real.sqrt 2) * (H : ℝ) ^ (1 / 3 : ℝ)) * (1 / ((i : ℝ) + 1) ^ (1 / 3 : ℝ)) := by
    unfold oneOddCharge
    rw [Nat.cast_add, Nat.cast_one, Real.div_rpow (by positivity) (by positivity)]
    ring
  unfold oneOddBudget
  simp_rw [he, ← mul_sum]
  have hpos : 0 < (p : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) := by
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hH' : (0 : ℝ) < H := by exact_mod_cast hH
    positivity
  calc
    (3 / Real.sqrt 2) * (H : ℝ) ^ (1 / 3 : ℝ) * ∑ i ∈ range p, 1 / ((i : ℝ) + 1) ^ (1 / 3 : ℝ)
      ≤ (3 / Real.sqrt 2) * (H : ℝ) ^ (1 / 3 : ℝ) * ((3 / 2 : ℝ) * (p : ℝ) ^ (2 / 3 : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (cube_root_sum_bound p) (by positivity)
    _ = ((3 / Real.sqrt 2) * (3 / 2 : ℝ)) * ((p : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ)) := by ring
    _ < 4 * ((p : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ)) :=
        mul_lt_mul_of_pos_right one_odd_const_lt_four hpos
    _ = 4 * (p : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) := by ring

theorem one_odd_budget_le (H p : ℕ) :
    oneOddBudget H p ≤ 4 * (p : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [oneOddBudget, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp [oneOddBudget, oneOddCharge]
  exact (one_odd_budget_lt hp hH).le

theorem one_odd_budget_mono {H s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    oneOddBudget H s₁ ≤ oneOddBudget H s₂ := by
  unfold oneOddBudget
  apply sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
  intro i _ _
  unfold oneOddCharge
  positivity

/-- Low-height tail finish: if `M <= s^(2/3) * H^(1/3)` and the three species have counts
summing to `s`, then applying S (7) successively costs at most `12 * s^(2/3) * H^(1/3)`. -/
theorem low_height_tail_cost {M s H : ℕ} {p : Fin 3 → ℕ}
    (hsum : ∑ a : Fin 3, p a = s)
    (hM : (M : ℝ) ≤ (s : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ)) :
    3 * (M : ℝ) + 3 * ∑ a : Fin 3, (p a : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) ≤
      12 * (s : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) := by
  have hpa : ∀ a : Fin 3, (p a : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) ≤
      (s : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) := by
    intro a
    have hle : p a ≤ s := by
      rw [← hsum]
      exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) (by norm_num)) (by positivity)
  have hsp : ∑ a : Fin 3, (p a : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) ≤
      3 * ((s : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ)) := by
    calc
      ∑ a : Fin 3, (p a : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ)
        ≤ ∑ _a : Fin 3, ((s : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ)) := sum_le_sum fun a _ => hpa a
      _ = 3 * ((s : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ)) := by simp
  linarith

/-- Greedy charging step: when `M > s^(2/3) * H^(1/3)` and no height drop gives
`M <= (9/2) * b^2 * H`, each of the `b` removed slots is charged at most `oneOddCharge H s`. -/
theorem greedy_slot_charge {b s H M : ℕ} (hb : 0 < b) (hs : 0 < s) (hH : 0 < H)
    (hgt : (s : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) < (M : ℝ))
    (hle : (M : ℝ) ≤ (9 / 2 : ℝ) * (b : ℝ) ^ 2 * (H : ℝ)) :
    1 ≤ (b : ℝ) * oneOddCharge H s := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcomb : (s : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) < (9 / 2 : ℝ) * (b : ℝ) ^ 2 * (H : ℝ) :=
    lt_of_lt_of_le hgt hle
  have hHsplit : (H : ℝ) = (H : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hH']
    norm_num
  have hdiv : (s : ℝ) ^ (2 / 3 : ℝ) < (9 / 2 : ℝ) * (b : ℝ) ^ 2 * (H : ℝ) ^ (2 / 3 : ℝ) := by
    have hH13 : 0 < (H : ℝ) ^ (1 / 3 : ℝ) := by positivity
    rw [hHsplit] at hcomb
    nlinarith
  have hsq : ((s : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
      ((3 / Real.sqrt 2) * (b : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
    have hs23 : ((s : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (s : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs'.le]
      norm_num
    have hH23 : ((H : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (H : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hH'.le]
      norm_num
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hs23]
    calc
      (s : ℝ) ^ (2 / 3 : ℝ) < (9 / 2 : ℝ) * (b : ℝ) ^ 2 * (H : ℝ) ^ (2 / 3 : ℝ) := hdiv
      _ = ((3 / Real.sqrt 2) * (b : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, div_pow, h2, hH23]
        ring
  have hlin : (s : ℝ) ^ (1 / 3 : ℝ) < (3 / Real.sqrt 2) * (b : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) := by
    have hnonneg : 0 ≤ (3 / Real.sqrt 2) * (b : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) := by positivity
    nlinarith [sq_nonneg ((s : ℝ) ^ (1 / 3 : ℝ) - (3 / Real.sqrt 2) * (b : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ))]
  unfold oneOddCharge
  rw [Real.div_rpow hH'.le hs'.le]
  have hs13 : 0 < (s : ℝ) ^ (1 / 3 : ℝ) := by positivity
  rw [show (b : ℝ) * ((3 / Real.sqrt 2) * ((H : ℝ) ^ (1 / 3 : ℝ) / (s : ℝ) ^ (1 / 3 : ℝ))) =
      ((3 / Real.sqrt 2) * (b : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ)) / (s : ℝ) ^ (1 / 3 : ℝ) by ring]
  rw [one_le_div hs13]
  exact hlin.le

/-- Removing a block of size `b` with no height drop reduces `oneOddBudget H s` by at least `1`. -/
theorem one_odd_budget_step {b s H M : ℕ} (hb : 0 < b) (hbs : b ≤ s) (hH : 0 < H)
    (hgt : (s : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) < (M : ℝ))
    (hle : (M : ℝ) ≤ (9 / 2 : ℝ) * (b : ℝ) ^ 2 * (H : ℝ)) :
    oneOddBudget H (s - b) + 1 ≤ oneOddBudget H s := by
  have hs : 0 < s := lt_of_lt_of_le hb hbs
  have heq := sum_range_add (fun i => oneOddCharge H (i + 1)) (s - b) b
  rw [Nat.sub_add_cancel hbs] at heq
  unfold oneOddBudget
  rw [heq]
  apply add_le_add_right
  refine (greedy_slot_charge hb hs hH hgt hle).trans ?_
  have e : (b : ℝ) * oneOddCharge H s = ∑ _i ∈ range b, oneOddCharge H s := by simp
  rw [e]
  apply sum_le_sum
  intro i hi
  have hi' : s - b + i + 1 ≤ s := by
    have := mem_range.mp hi
    omega
  have le : ((s - b + i + 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast hi'
  unfold oneOddCharge
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) le

/-- Full Section 2 Eq. (3) induction: any reduction process with low-height tail finish
and height-drop / missed-column step dichotomy costs at most `D + 16 * p^(2/3) * H^(1/3)`. -/
theorem one_odd_charging_telescope {σ : Type*} (H : ℕ) (hH : 0 < H)
    (slots : σ → ℕ) (maxOdd : σ → ℕ) (valid : σ → Prop) (witness : σ → ℕ → Prop)
    (htail : ∀ x, valid x → (maxOdd x : ℝ) ≤ (slots x : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) →
      ∃ r, witness x r ∧ (r : ℝ) ≤ 12 * (slots x : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ))
    (hstep : ∀ x, valid x → (slots x : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) < (maxOdd x : ℝ) →
      ∃ b y, 0 < b ∧ b ≤ slots x ∧ slots y = slots x - b ∧ maxOdd y ≤ maxOdd x ∧ valid y ∧
        (maxOdd y < maxOdd x ∨ (maxOdd x : ℝ) ≤ (9 / 2 : ℝ) * (b : ℝ) ^ 2 * (H : ℝ)) ∧
        (∀ r, witness y r → witness x (r + 1)))
    {x : σ} (hx : valid x) {D : ℕ} (hD : maxOdd x ≤ D) :
    ∃ r, witness x r ∧
      (r : ℝ) ≤ (D : ℝ) + 16 * (slots x : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) := by
  have hmain : ∀ z, valid z → ∃ r, witness z r ∧
      (r : ℝ) ≤ (maxOdd z : ℝ) + oneOddBudget H (slots z) +
        12 * (slots z : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) := by
    intro z
    induction z using WellFounded.induction (measure slots).wf with
    | h z ih =>
      intro hz
      by_cases hlow : (maxOdd z : ℝ) ≤ (slots z : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ)
      · obtain ⟨r, hr, hle⟩ := htail z hz hlow
        have hnn : 0 ≤ (maxOdd z : ℝ) + oneOddBudget H (slots z) := by
          unfold oneOddBudget oneOddCharge
          have : 0 ≤ ∑ i ∈ range (slots z), (3 / Real.sqrt 2) * ((H : ℝ) / ((i + 1 : ℕ) : ℝ)) ^ (1 / 3 : ℝ) :=
            sum_nonneg fun _ _ => by positivity
          linarith [Nat.cast_nonneg (α := ℝ) (maxOdd z)]
        exact ⟨r, hr, by linarith⟩
      · push Not at hlow
        obtain ⟨b, y, hb, hbs, hsy, hmy, hvy, hdich, hlift⟩ := hstep z hz hlow
        have hlt : slots y < slots z := by omega
        obtain ⟨r, hry, hle⟩ := ih y hlt hvy
        refine ⟨r + 1, hlift r hry, ?_⟩
        rw [Nat.cast_add, Nat.cast_one]
        have htail_mono :
            12 * (slots y : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) ≤
            12 * (slots z : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) := by
          have : (slots y : ℝ) ≤ (slots z : ℝ) := by exact_mod_cast hlt.le
          gcongr
        rcases hdich with hdrop | hmiss
        · have hdropR : (maxOdd y : ℝ) + 1 ≤ (maxOdd z : ℝ) := by exact_mod_cast hdrop
          have hbud := one_odd_budget_mono (H := H) hlt.le
          linarith
        · have hmyR : (maxOdd y : ℝ) ≤ (maxOdd z : ℝ) := by exact_mod_cast hmy
          have hstepB := one_odd_budget_step hb hbs hH hlow hmiss
          rw [← hsy] at hstepB
          linarith
  obtain ⟨r, hr, hle⟩ := hmain x hx
  have hbud := one_odd_budget_le H (slots x)
  have hDR : (maxOdd x : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  exact ⟨r, hr, by linarith⟩

/-- Discrete charging sum for S (7) (one tall bank):
`sum_{i=1}^p (4 * H / i)^(1/3) <= 3 * p^(2/3) * H^(1/3)`. -/
theorem one_tall_bank_budget_le (H p : ℕ) :
    ∑ i ∈ range p, (4 * (H : ℝ) / ((i : ℝ) + 1)) ^ (1 / 3 : ℝ) ≤
      3 * (p : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) := by
  have he (i : ℕ) :
      (4 * (H : ℝ) / ((i : ℝ) + 1)) ^ (1 / 3 : ℝ) =
        ((4 : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ)) * (1 / ((i : ℝ) + 1) ^ (1 / 3 : ℝ)) := by
    rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity)]
    ring
  simp_rw [he, ← mul_sum]
  have hconst : (4 : ℝ) ^ (1 / 3 : ℝ) * (3 / 2 : ℝ) ≤ 3 := by
    have hpow : ((4 : ℝ) ^ (1 / 3 : ℝ) * (3 / 2 : ℝ)) ^ 3 ≤ (3 : ℝ) ^ 3 := by
      rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by norm_num) hpow
  calc
    (4 : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) * ∑ i ∈ range p, 1 / ((i : ℝ) + 1) ^ (1 / 3 : ℝ)
      ≤ (4 : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) * ((3 / 2 : ℝ) * (p : ℝ) ^ (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left (cube_root_sum_bound p) (by positivity)
    _ = ((4 : ℝ) ^ (1 / 3 : ℝ) * (3 / 2 : ℝ)) * ((p : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ)) := by ring
    _ ≤ 3 * ((p : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = 3 * (p : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) := by ring

/-- Per-slot charge `(4 * H / s)^(1/3)` for S (7) (one tall bank). -/
def oneTallBankCharge (H s : ℕ) : ℝ :=
  (4 * (H : ℝ) / (s : ℝ)) ^ (1 / 3 : ℝ)

/-- Discrete sum of the one-tall-bank charging majorant through `p` slots. -/
def oneTallBankBudget (H p : ℕ) : ℝ :=
  ∑ i ∈ range p, oneTallBankCharge H (i + 1)

theorem one_tall_bank_budget_le' (H p : ℕ) :
    oneTallBankBudget H p ≤ 3 * (p : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) := by
  simpa [oneTallBankBudget, oneTallBankCharge, Nat.cast_add, Nat.cast_one] using
    one_tall_bank_budget_le H p

theorem one_tall_bank_budget_mono {H s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    oneTallBankBudget H s₁ ≤ oneTallBankBudget H s₂ := by
  unfold oneTallBankBudget
  apply sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
  intro i _ _
  unfold oneTallBankCharge
  positivity

theorem one_tall_bank_slot_charge {b s H : ℕ} (hb : 0 < b) (hs : 0 < s)
    (hle : s ≤ 4 * b ^ 3 * H) :
    1 ≤ (b : ℝ) * oneTallBankCharge H s := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hleR : (s : ℝ) ≤ 4 * (b : ℝ) ^ 3 * (H : ℝ) := by exact_mod_cast hle
  have hpow : (1 : ℝ) ^ 3 ≤ ((b : ℝ) * oneTallBankCharge H s) ^ 3 := by
    unfold oneTallBankCharge
    rw [one_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity)]
    norm_num
    rw [mul_div_assoc', one_le_div hs']
    linarith
  exact le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by unfold oneTallBankCharge; positivity) hpow

theorem one_tall_bank_budget_step {b s H : ℕ} (hb : 0 < b) (hbs : b ≤ s)
    (hle : s ≤ 4 * b ^ 3 * H) :
    oneTallBankBudget H (s - b) + 1 ≤ oneTallBankBudget H s := by
  have hs : 0 < s := lt_of_lt_of_le hb hbs
  have heq := sum_range_add (fun i => oneTallBankCharge H (i + 1)) (s - b) b
  rw [Nat.sub_add_cancel hbs] at heq
  unfold oneTallBankBudget
  rw [heq]
  apply add_le_add_right
  refine (one_tall_bank_slot_charge hb hs hle).trans ?_
  have e : (b : ℝ) * oneTallBankCharge H s = ∑ _i ∈ range b, oneTallBankCharge H s := by simp
  rw [e]
  apply sum_le_sum
  intro i hi
  have hi' : s - b + i + 1 ≤ s := by
    have := mem_range.mp hi
    omega
  have le : ((s - b + i + 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast hi'
  unfold oneTallBankCharge
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) le

/-- Full S (7) one-tall-bank charging telescope: any reduction process where each step
either drops `tallHeight` or removes a block of size `b` with `slots <= 4 * b^3 * H`
costs at most `D + 3 * p^(2/3) * H^(1/3)`. -/
theorem one_tall_bank_charging_telescope {σ : Type*} (H : ℕ)
    (slots : σ → ℕ) (tallHeight : σ → ℕ) (valid : σ → Prop) (witness : σ → ℕ → Prop)
    (hzero : ∀ x, valid x → slots x = 0 → witness x 0)
    (hstep : ∀ x, valid x → 0 < slots x →
      ∃ b y, 0 < b ∧ b ≤ slots x ∧ slots y = slots x - b ∧ tallHeight y ≤ tallHeight x ∧ valid y ∧
        (tallHeight y < tallHeight x ∨ slots x ≤ 4 * b ^ 3 * H) ∧
        (∀ r, witness y r → witness x (r + 1)))
    {x : σ} (hx : valid x) {D : ℕ} (hD : tallHeight x ≤ D) :
    ∃ r, witness x r ∧
      (r : ℝ) ≤ (D : ℝ) + 3 * (slots x : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 3 : ℝ) := by
  have hmain : ∀ z, valid z → ∃ r, witness z r ∧
      (r : ℝ) ≤ (tallHeight z : ℝ) + oneTallBankBudget H (slots z) := by
    intro z
    induction z using WellFounded.induction (measure slots).wf with
    | h z ih =>
      intro hz
      rcases Nat.eq_zero_or_pos (slots z) with hs0 | hspos
      · refine ⟨0, hzero z hz hs0, ?_⟩
        simp [hs0, oneTallBankBudget]
      · obtain ⟨b, y, hb, hbs, hsy, hmy, hvy, hdich, hlift⟩ := hstep z hz hspos
        have hlt : slots y < slots z := by omega
        obtain ⟨r, hry, hle⟩ := ih y hlt hvy
        refine ⟨r + 1, hlift r hry, ?_⟩
        rw [Nat.cast_add, Nat.cast_one]
        rcases hdich with hdrop | hmiss
        · have hdropR : (tallHeight y : ℝ) + 1 ≤ (tallHeight z : ℝ) := by exact_mod_cast hdrop
          have hbud := one_tall_bank_budget_mono (H := H) hlt.le
          linarith
        · have hmyR : (tallHeight y : ℝ) ≤ (tallHeight z : ℝ) := by exact_mod_cast hmy
          have hstepB := one_tall_bank_budget_step hb hbs hmiss
          rw [← hsy] at hstepB
          linarith
  obtain ⟨r, hr, hle⟩ := hmain x hx
  have hbud := one_tall_bank_budget_le' H (slots x)
  have hDR : (tallHeight x : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  exact ⟨r, hr, by linarith⟩

end SecantAboveThree
