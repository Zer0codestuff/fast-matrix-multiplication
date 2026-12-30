import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Choose.Sum
import SecantThreshold.Annihilator

/-!
# Section 11: Quantitative Barrier in All Multidegrees

Unconditional formalization of the all-multidegree quantitative barrier (Eqs. 21 and 22)
from Section 11 of the manuscript:
- For any total order `k >= 3` with `m = floor(k/2)` and `s = ceil(k/2)`, define
  `C_k = 2 * (1 + (1 + k)^k)`, `gamma = (s - 1) / s`, and `c_k = (gamma^s / C_k)^(1 / (s - 1))`.
- Exact summand bound (`allOrder_summand_bound`) and total Eq. (22) growth bound
  (`allOrder_growth_sufficient`): for `1 <= b <= d`,
  `b + sum_{j=1}^k choose k j * choose (k*b) j * d^(min j (k-j)) < C_k * d^m * b^s`.
- Concavity drop inequality `gamma * h * x^(gamma - 1) <= x^gamma - (x - h)^gamma`
  (`rpow_concavity_drop`).
- Concavity telescoping (`allOrder_W_bound`): any block-count function `W` satisfying the
  Eq. (22) coset growth step obeys `W(p, d) <= gamma⁻¹ * (C_k * d^m)^(1/s) * p^gamma`
  for all `p <= d^k`.
- Exact inversion Eq. (21) (`allOrder_barrier_eq21`): for `1 <= r <= d^(k - 1)`,
  every degree `p < c_k * (r^s / d^m)^(1 / (s - 1))` satisfies `W(p, d) < r` (hence no
  nonzero degree-`p` equation vanishes on `sigma_r`).
- Dense parameter-counting annihilator (`allOrder_dense_annihilator`): whenever the ambient
  degree-`p` monomial count exceeds the parameter-substitution image dimension, a nonzero
  homogeneous equation exists.
-/

noncomputable section

namespace SecantCubic

open Finset

section AllOrderConstants

/-- Section 11 constant `C_k = 2 * (1 + (1 + k)^k)`. -/
def allOrderC (k : ℕ) : ℕ := 2 * (1 + (1 + k) ^ k)

/-- Half-order floor `m = floor(k / 2)`. -/
def halfFloor (k : ℕ) : ℕ := k / 2

/-- Half-order ceiling `s = ceil(k / 2)`. -/
def halfCeil (k : ℕ) : ℕ := (k + 1) / 2

/-- Concavity exponent `gamma = (s - 1) / s` for `s = ceil(k / 2)`. -/
def allOrderGamma (k : ℕ) : ℝ := ((halfCeil k : ℝ) - 1) / (halfCeil k : ℝ)

/-- Explicit positive constant `c_k = (gamma^s / C_k)^(1 / (s - 1))` in Eq. (21). -/
def allOrderConst (k : ℕ) : ℝ :=
  (allOrderGamma k ^ halfCeil k / (allOrderC k : ℝ)) ^ (1 / ((halfCeil k : ℝ) - 1))

theorem halfFloor_add_halfCeil (k : ℕ) : halfFloor k + halfCeil k = k := by
  unfold halfFloor halfCeil; omega

theorem halfCeil_ge_two {k : ℕ} (hk : 3 ≤ k) : 2 ≤ halfCeil k := by
  unfold halfCeil; omega

theorem allOrderC_pos (k : ℕ) : 0 < allOrderC k := by
  unfold allOrderC; positivity

theorem allOrderGamma_pos {k : ℕ} (hk : 3 ≤ k) : 0 < allOrderGamma k := by
  unfold allOrderGamma
  have hs : (2 : ℝ) ≤ halfCeil k := by exact_mod_cast halfCeil_ge_two hk
  exact div_pos (by linarith) (by linarith)

theorem allOrderGamma_lt_one {k : ℕ} (hk : 3 ≤ k) : allOrderGamma k < 1 := by
  unfold allOrderGamma
  have hs : (2 : ℝ) ≤ halfCeil k := by exact_mod_cast halfCeil_ge_two hk
  rw [div_lt_one (by linarith)]
  linarith

theorem allOrderConst_pos {k : ℕ} (hk : 3 ≤ k) : 0 < allOrderConst k := by
  unfold allOrderConst
  have hγ := allOrderGamma_pos hk
  have hC : (0 : ℝ) < allOrderC k := by exact_mod_cast allOrderC_pos k
  exact Real.rpow_pos_of_pos (div_pos (pow_pos hγ _) hC) _

theorem allOrderConst_lt_one {k : ℕ} (hk : 3 ≤ k) : allOrderConst k < 1 := by
  unfold allOrderConst
  have hγ_pos := allOrderGamma_pos hk
  have hγ_lt := allOrderGamma_lt_one hk
  have hC_ge : (2 : ℝ) ≤ allOrderC k := by
    have : 2 ≤ allOrderC k := by unfold allOrderC; omega
    exact_mod_cast this
  have hbase_lt : allOrderGamma k ^ halfCeil k / (allOrderC k : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]
    have hpow : allOrderGamma k ^ halfCeil k ≤ 1 :=
      pow_le_one₀ hγ_pos.le hγ_lt.le
    linarith
  have hs : (2 : ℝ) ≤ halfCeil k := by exact_mod_cast halfCeil_ge_two hk
  have hexp : 0 < 1 / ((halfCeil k : ℝ) - 1) := div_pos one_pos (by linarith)
  exact Real.rpow_lt_one (by positivity) hbase_lt hexp

end AllOrderConstants

section GrowthBoundEq22

/-- Elementary binomial upper bound `n.choose j <= n ^ j`. -/
private theorem choose_le_pow_nat (n j : ℕ) : n.choose j ≤ n ^ j := by
  have hmul : n.choose j * j.factorial = n.descFactorial j := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  have h1 : n.choose j ≤ n.choose j * j.factorial :=
    Nat.le_mul_of_pos_right _ (Nat.factorial_pos j)
  exact h1.trans (hmul.le.trans (Nat.descFactorial_le_pow n j))

/-- Section 11 Eq. (22) summand bound:
for `1 <= j <= k` and `1 <= b <= d`,
`k.choose j * (k*b).choose j * d^(min j (k-j)) <= k.choose j * k^j * d^m * b^s`. -/
theorem allOrder_summand_bound {k j b d : ℕ} (hj : j ≤ k) (hb : 1 ≤ b) (hbd : b ≤ d) :
    k.choose j * (k * b).choose j * d ^ min j (k - j) ≤
      k.choose j * k ^ j * d ^ halfFloor k * b ^ halfCeil k := by
  have hch : (k * b).choose j ≤ k ^ j * b ^ j := by
    rw [← mul_pow]; exact choose_le_pow_nat (k * b) j
  have hd1 : 1 ≤ d := hb.trans hbd
  have hbd_pow : b ^ j * d ^ min j (k - j) ≤ d ^ halfFloor k * b ^ halfCeil k := by
    by_cases hjs : j ≤ halfCeil k
    · have hb_le : b ^ j ≤ b ^ halfCeil k := Nat.pow_le_pow_right hb hjs
      have hmin : min j (k - j) ≤ halfFloor k := by
        unfold halfFloor
        omega
      have hd_le : d ^ min j (k - j) ≤ d ^ halfFloor k := Nat.pow_le_pow_right hd1 hmin
      calc
        b ^ j * d ^ min j (k - j) ≤ b ^ halfCeil k * d ^ halfFloor k := Nat.mul_le_mul hb_le hd_le
        _ = d ^ halfFloor k * b ^ halfCeil k := mul_comm _ _
    · push Not at hjs
      have hmin : min j (k - j) = k - j := by
        unfold halfCeil at hjs; omega
      rw [hmin]
      have hsplit : b ^ j = b ^ halfCeil k * b ^ (j - halfCeil k) := by
        rw [← pow_add, Nat.add_sub_cancel' hjs.le]
      have hpow_bd : b ^ (j - halfCeil k) ≤ d ^ (j - halfCeil k) := Nat.pow_le_pow_left hbd _
      have hexp : (j - halfCeil k) + (k - j) = halfFloor k := by
        unfold halfFloor halfCeil at *; omega
      calc
        b ^ j * d ^ (k - j)
          = b ^ halfCeil k * (b ^ (j - halfCeil k) * d ^ (k - j)) := by rw [hsplit, mul_assoc]
        _ ≤ b ^ halfCeil k * (d ^ (j - halfCeil k) * d ^ (k - j)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow_bd)
        _ = b ^ halfCeil k * d ^ halfFloor k := by rw [← pow_add, hexp]
        _ = d ^ halfFloor k * b ^ halfCeil k := mul_comm _ _
  calc
    k.choose j * (k * b).choose j * d ^ min j (k - j)
      ≤ k.choose j * (k ^ j * b ^ j) * d ^ min j (k - j) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hch)
    _ = (k.choose j * k ^ j) * (b ^ j * d ^ min j (k - j)) := by ring
    _ ≤ (k.choose j * k ^ j) * (d ^ halfFloor k * b ^ halfCeil k) :=
        Nat.mul_le_mul_left _ hbd_pow
    _ = k.choose j * k ^ j * d ^ halfFloor k * b ^ halfCeil k := by ring

/-- Section 11 Eq. (22) total coset growth bound:
for `k >= 3` and `1 <= b <= d`,
`b + sum_{j=1}^k choose k j * choose (k*b) j * d^(min j (k-j)) < C_k * d^m * b^s`. -/
theorem allOrder_growth_sufficient {k b d : ℕ} (hk : 3 ≤ k) (hb : 1 ≤ b) (hbd : b ≤ d) :
    b + ∑ j ∈ Finset.Icc 1 k, k.choose j * (k * b).choose j * d ^ min j (k - j) <
      allOrderC k * d ^ halfFloor k * b ^ halfCeil k := by
  have hd1 : 1 ≤ d := hb.trans hbd
  have hsum_le :
      (∑ j ∈ Finset.Icc 1 k, k.choose j * (k * b).choose j * d ^ min j (k - j)) ≤
      (1 + k) ^ k * d ^ halfFloor k * b ^ halfCeil k := by
    have h1 : (∑ j ∈ Finset.Icc 1 k, k.choose j * (k * b).choose j * d ^ min j (k - j)) ≤
        ∑ j ∈ Finset.Icc 1 k, k.choose j * k ^ j * d ^ halfFloor k * b ^ halfCeil k :=
      Finset.sum_le_sum fun j hj => allOrder_summand_bound (mem_Icc.mp hj).2 hb hbd
    have h2 : (∑ j ∈ Finset.Icc 1 k, k.choose j * k ^ j * d ^ halfFloor k * b ^ halfCeil k) =
        (∑ j ∈ Finset.Icc 1 k, k.choose j * k ^ j) * (d ^ halfFloor k * b ^ halfCeil k) := by
      rw [Finset.sum_mul]
      refine sum_congr rfl fun j _ => by ring
    have h3 : (∑ j ∈ Finset.Icc 1 k, k.choose j * k ^ j) ≤ (1 + k) ^ k := by
      have hsub : Finset.Icc 1 k ⊆ Finset.range (k + 1) := by
        intro j hj; exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2)
      refine (Finset.sum_le_sum_of_subset hsub).trans_eq ?_
      rw [add_comm 1 k, add_pow]
      refine sum_congr rfl fun j _ => by simp [mul_comm]
    calc
      _ ≤ (∑ j ∈ Finset.Icc 1 k, k.choose j * k ^ j) * (d ^ halfFloor k * b ^ halfCeil k) :=
        h1.trans_eq h2
      _ ≤ (1 + k) ^ k * (d ^ halfFloor k * b ^ halfCeil k) := Nat.mul_le_mul_right _ h3
      _ = (1 + k) ^ k * d ^ halfFloor k * b ^ halfCeil k := by ring
  have hb_le : b ≤ d ^ halfFloor k * b ^ halfCeil k := by
    have h1 : 1 ≤ d ^ halfFloor k := Nat.one_le_pow _ _ hd1
    have h2 : b ≤ b ^ halfCeil k := Nat.le_self_pow (by have := halfCeil_ge_two hk; omega) b
    nlinarith
  have hpos : 0 < d ^ halfFloor k * b ^ halfCeil k :=
    Nat.mul_pos (Nat.pow_pos hd1) (Nat.pow_pos hb)
  have hsum_le' : (∑ j ∈ Finset.Icc 1 k, k.choose j * (k * b).choose j * d ^ min j (k - j)) ≤
      (1 + k) ^ k * (d ^ halfFloor k * b ^ halfCeil k) := by
    simpa only [mul_assoc] using hsum_le
  have htot : b + ∑ j ∈ Finset.Icc 1 k, k.choose j * (k * b).choose j * d ^ min j (k - j) ≤
      (1 + (1 + k) ^ k) * (d ^ halfFloor k * b ^ halfCeil k) := by
    nlinarith
  have hpos2 : 0 < (1 + (1 + k) ^ k) * (d ^ halfFloor k * b ^ halfCeil k) :=
    Nat.mul_pos (by omega) hpos
  unfold allOrderC
  have hmul : 2 * (1 + (1 + k) ^ k) * d ^ halfFloor k * b ^ halfCeil k =
      2 * ((1 + (1 + k) ^ k) * (d ^ halfFloor k * b ^ halfCeil k)) := by ring
  rw [hmul]
  omega

end GrowthBoundEq22

section ConcavityAndBarrier

/-- Concavity drop inequality for `x ↦ x^gamma` (`0 < gamma < 1`):
for `0 < x` and `0 <= h <= x`, `gamma * h * x^(gamma - 1) <= x^gamma - (x - h)^gamma`. -/
theorem rpow_concavity_drop {γ x h : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hx : 0 < x) (hh0 : 0 ≤ h) (hhx : h ≤ x) :
    γ * h * x ^ (γ - 1) ≤ x ^ γ - (x - h) ^ γ := by
  rcases eq_or_lt_of_le hh0 with rfl | hh_pos
  · simp
  rcases eq_or_lt_of_le hhx with rfl | hh_lt
  · rw [sub_self, Real.zero_rpow hγ0.ne', sub_zero]
    have hh_eq : h * h ^ (γ - 1) = h ^ γ := by
      rw [Real.rpow_sub_one hh_pos.ne', mul_div_cancel₀ _ hh_pos.ne']
    have hmul : γ * h * h ^ (γ - 1) = γ * h ^ γ := by rw [mul_assoc, hh_eq]
    rw [hmul]
    nlinarith [Real.rpow_pos_of_pos hh_pos γ]
  · have hxh_pos : 0 < x - h := by linarith
    have hcont : ContinuousOn (fun t : ℝ => t ^ γ) (Set.Icc (x - h) x) :=
      fun t ht => (Real.continuousAt_rpow_const t γ (Or.inl (by linarith [ht.1]))).continuousWithinAt
    have hdiff : DifferentiableOn ℝ (fun t : ℝ => t ^ γ) (Set.Ioo (x - h) x) :=
      fun t ht => (Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t : ℝ => t ^ γ) (by linarith : x - h < x) hcont hdiff
    have hc_pos : 0 < c := by linarith [hc.1]
    have hderiv : deriv (fun t : ℝ => t ^ γ) c = γ * c ^ (γ - 1) :=
      (Real.hasDerivAt_rpow_const (Or.inl hc_pos.ne')).deriv
    rw [hderiv, show x - (x - h) = h by ring, eq_div_iff hh_pos.ne'] at hslope
    have hpow_le : x ^ (γ - 1) ≤ c ^ (γ - 1) := by
      rw [show γ - 1 = -(1 - γ) by ring, Real.rpow_neg hx.le, Real.rpow_neg hc_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos _)
        (Real.rpow_le_rpow hc_pos.le hc.2.le (by linarith))
    nlinarith [mul_pos hγ0 hh_pos]

/-- Abstract Section 11 Eq. (22) growth step hypothesis for a block-count function `W`. -/
def SatisfiesAllOrderGrowth (k : ℕ) (W : ℕ → ℕ → ℕ) : Prop :=
  (∀ d, W 0 d = 0) ∧
  (∀ p d, 1 ≤ p → W p d ≤ 1 + W (p - 1) d) ∧
  (∀ p d b, 1 ≤ p → b + 1 ≤ p →
    b + ∑ j ∈ Finset.Icc 1 k, k.choose j * (k * b).choose j * d ^ min j (k - j) < p →
    W p d ≤ 1 + W (p - (b + 1)) d)

/-- Section 11 concavity telescoping bound:
for every `k >= 3`, `d >= 1`, and `p <= d^k`,
`W(p, d) <= gamma⁻¹ * (C_k * d^m)^(1/s) * p^gamma`. -/
theorem allOrder_W_bound {k : ℕ} (hk : 3 ≤ k) {W : ℕ → ℕ → ℕ}
    (hW : SatisfiesAllOrderGrowth k W) {d p : ℕ} (hd : 1 ≤ d) (hp : p ≤ d ^ k) :
    (W p d : ℝ) ≤
      (allOrderGamma k)⁻¹ *
        ((allOrderC k : ℝ) * (d : ℝ) ^ halfFloor k) ^ ((halfCeil k : ℝ)⁻¹) *
        (p : ℝ) ^ allOrderGamma k := by
  let m := halfFloor k
  let s := halfCeil k
  let γ := allOrderGamma k
  let C := allOrderC k
  have hs2 : 2 ≤ s := halfCeil_ge_two hk
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hγ0 : 0 < γ := allOrderGamma_pos hk
  have hγ1 : γ < 1 := allOrderGamma_lt_one hk
  have hC_pos : (0 : ℝ) < C := by exact_mod_cast allOrderC_pos k
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let K : ℝ := (C : ℝ) * (d : ℝ) ^ m
  have hK_pos : 0 < K := by unfold K; positivity
  let A : ℝ := γ⁻¹ * K ^ ((s : ℝ)⁻¹)
  have hA_pos : 0 < A := by unfold A; positivity
  have hγ_sub : γ - 1 = -((s : ℝ)⁻¹) := by
    dsimp only [γ, s, allOrderGamma]
    have h1 : (halfCeil k : ℝ) ≠ 0 := hs_pos.ne'
    field_simp [h1]
    ring
  change (W p d : ℝ) ≤ A * (p : ℝ) ^ γ
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    rcases Nat.eq_zero_or_pos p with rfl | hp_pos
    · rw [hW.1 d]; simp [Real.zero_rpow hγ0.ne']
    · have hpR : (0 : ℝ) < p := by exact_mod_cast hp_pos
      let x : ℝ := ((p : ℝ) / K) ^ ((s : ℝ)⁻¹)
      have hx_pos : 0 < x := Real.rpow_pos_of_pos (div_pos hpR hK_pos) _
      let b : ℕ := ⌊x⌋₊
      have hxb_lt : x < (b : ℝ) + 1 := Nat.lt_floor_add_one x
      -- Show `A * ((p : ℝ)^γ - (p - step)^γ) >= 1` for `step = b + 1`!
      have hdrop : ∀ step : ℕ, 1 ≤ step → step ≤ p → x ≤ (step : ℝ) →
          1 ≤ A * ((p : ℝ) ^ γ - ((p - step : ℕ) : ℝ) ^ γ) := by
        intro step hst1 hstp hstx
        have hcast : ((p - step : ℕ) : ℝ) = (p : ℝ) - (step : ℝ) := Nat.cast_sub hstp
        rw [hcast]
        have hconc := rpow_concavity_drop hγ0 hγ1 hpR (Nat.cast_nonneg step) (Nat.cast_le.mpr hstp)
        have hmul_x : x * (p : ℝ) ^ (γ - 1) = K ^ (-((s : ℝ)⁻¹)) := by
          rw [hγ_sub]
          dsimp only [x]
          rw [Real.div_rpow hpR.le hK_pos.le, Real.rpow_neg hpR.le, Real.rpow_neg hK_pos.le]
          have hne : (p : ℝ) ^ ((s : ℝ)⁻¹) ≠ 0 := (Real.rpow_pos_of_pos hpR _).ne'
          field_simp [hne]
        have hstep_ge : K ^ (-((s : ℝ)⁻¹)) ≤ (step : ℝ) * (p : ℝ) ^ (γ - 1) := by
          rw [← hmul_x]
          exact mul_le_mul_of_nonneg_right hstx (Real.rpow_pos_of_pos hpR _).le
        have h1 : γ * K ^ (-((s : ℝ)⁻¹)) ≤ (p : ℝ) ^ γ - ((p : ℝ) - (step : ℝ)) ^ γ := by
          calc
            γ * K ^ (-((s : ℝ)⁻¹)) ≤ γ * ((step : ℝ) * (p : ℝ) ^ (γ - 1)) :=
              mul_le_mul_of_nonneg_left hstep_ge hγ0.le
            _ = γ * (step : ℝ) * (p : ℝ) ^ (γ - 1) := by ring
            _ ≤ (p : ℝ) ^ γ - ((p : ℝ) - (step : ℝ)) ^ γ := hconc
        have hAK : A * (γ * K ^ (-((s : ℝ)⁻¹))) = 1 := by
          dsimp only [A]
          rw [Real.rpow_neg hK_pos.le]
          have hK_ne : K ^ ((s : ℝ)⁻¹) ≠ 0 := (Real.rpow_pos_of_pos hK_pos _).ne'
          field_simp [hγ0.ne', hK_ne]
        calc
          (1 : ℝ) = A * (γ * K ^ (-((s : ℝ)⁻¹))) := hAK.symm
          _ ≤ A * ((p : ℝ) ^ γ - ((p : ℝ) - (step : ℝ)) ^ γ) := mul_le_mul_of_nonneg_left h1 hA_pos.le
      rcases Nat.eq_zero_or_pos b with hb0 | hb_pos
      · -- `b = 0`: take singleton step `step = 1`.
        have hx1 : x ≤ 1 := by
          have : (b : ℝ) + 1 = 1 := by simp [hb0]
          linarith
        have hstep1 := hdrop 1 le_rfl hp_pos (by simpa using hx1)
        have hW_step : (W p d : ℝ) ≤ 1 + (W (p - 1) d : ℝ) := by
          exact_mod_cast hW.2.1 p d hp_pos
        have hih := ih (p - 1) (by omega) (by omega)
        linarith
      · -- `b >= 1`: verify `b <= d`, `b + 1 <= p`, and Eq. (22) growth threshold!
        have hb_pow_real : (b : ℝ) ^ s ≤ (p : ℝ) / K := by
          have hfl : (b : ℝ) ≤ x := Nat.floor_le hx_pos.le
          have h1 := pow_le_pow_left₀ (Nat.cast_nonneg b) hfl s
          have hx_pow : x ^ s = (p : ℝ) / K := by
            dsimp only [x]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hpR.le hK_pos.le),
              inv_mul_cancel₀ hs_pos.ne', Real.rpow_one]
          rwa [hx_pow] at h1
        have hC_b_le_p : C * d ^ m * b ^ s ≤ p := by
          have hmul : (b : ℝ) ^ s * K ≤ (p : ℝ) := (le_div_iff₀ hK_pos).mp hb_pow_real
          have heq : ((C * d ^ m * b ^ s : ℕ) : ℝ) = (b : ℝ) ^ s * K := by
            dsimp only [K]; push_cast; ring
          rw [← heq] at hmul
          exact_mod_cast hmul
        have hbd : b ≤ d := by
          have hC1 : 1 ≤ C := allOrderC_pos k
          have hdk : d ^ k = d ^ m * d ^ s := by
            rw [← pow_add, halfFloor_add_halfCeil]
          have h1 : d ^ m * b ^ s ≤ d ^ m * d ^ s := by
            have : d ^ m * b ^ s ≤ C * d ^ m * b ^ s := by
              rw [mul_assoc]
              exact Nat.le_mul_of_pos_left _ hC1
            omega
          have h2 : b ^ s ≤ d ^ s := Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos hd)
          by_contra hgt
          push Not at hgt
          have h3 : d ^ s < b ^ s := Nat.pow_lt_pow_left hgt (by omega)
          omega
        have hb1_le_p : b + 1 ≤ p := by
          have hC2 : 2 ≤ C := by dsimp only [C]; unfold allOrderC; omega
          have hdm : 1 ≤ d ^ m := Nat.one_le_pow _ _ hd
          have hbs : b ≤ b ^ s := Nat.le_self_pow (by omega) b
          have hCd : 2 ≤ C * d ^ m := by nlinarith
          have h2b : 2 * b ≤ C * d ^ m * b ^ s := Nat.mul_le_mul hCd hbs
          omega
        have hgrow : b + ∑ j ∈ Finset.Icc 1 k, k.choose j * (k * b).choose j * d ^ min j (k - j) < p :=
          lt_of_lt_of_le (allOrder_growth_sufficient hk hb_pos hbd) hC_b_le_p
        have hW_step : (W p d : ℝ) ≤ 1 + (W (p - (b + 1)) d : ℝ) := by
          exact_mod_cast hW.2.2 p d b hp_pos hb1_le_p hgrow
        have hstep_drop := hdrop (b + 1) (by omega) hb1_le_p (by push_cast; linarith)
        have hih := ih (p - (b + 1)) (by omega) (by omega)
        linarith

/-- **Section 11 Eq. (21) quantitative barrier**:
for every `k >= 3`, `d >= 1`, `1 <= r <= d^(k - 1)`, and any block-count function `W`
satisfying Eq. (22), every degree `p < c_k * (r^s / d^m)^(1 / (s - 1))` obeys `W(p, d) < r`. -/
theorem allOrder_barrier_eq21 {k : ℕ} (hk : 3 ≤ k) {W : ℕ → ℕ → ℕ}
    (hW : SatisfiesAllOrderGrowth k W) {d r p : ℕ}
    (hd : 1 ≤ d) (hr1 : 1 ≤ r) (hr : r ≤ d ^ (k - 1))
    (hp : (p : ℝ) <
      allOrderConst k *
        ((r : ℝ) ^ halfCeil k / (d : ℝ) ^ halfFloor k) ^ (1 / ((halfCeil k : ℝ) - 1))) :
    W p d < r := by
  let m := halfFloor k
  let s := halfCeil k
  let γ := allOrderGamma k
  let C := allOrderC k
  have hs2 : 2 ≤ s := halfCeil_ge_two hk
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs2
    linarith
  have hγ0 : 0 < γ := allOrderGamma_pos hk
  have hC_pos : (0 : ℝ) < C := by exact_mod_cast allOrderC_pos k
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
  -- First show `p <= d^k` because `r <= d^(k - 1)` and `c_k < 1`!
  have hp_le_dk : p ≤ d ^ k := by
    have hpow_nat : r ^ s ≤ d ^ (k * (s - 1) + m) := by
      have h1 : r ^ s ≤ (d ^ (k - 1)) ^ s := Nat.pow_le_pow_left hr s
      rw [← pow_mul] at h1
      have hexp : (k - 1) * s = k * (s - 1) + m := by
        have hms : m + s = k := halfFloor_add_halfCeil k
        zify [show 1 ≤ k by omega, show 1 ≤ s by omega]
        linarith
      rwa [hexp] at h1
    have hdiv_le : (r : ℝ) ^ s / (d : ℝ) ^ m ≤ ((d : ℝ) ^ k) ^ ((s : ℝ) - 1) := by
      rw [div_le_iff₀ (pow_pos hd_pos m)]
      have h1 : (r : ℝ) ^ s ≤ (d : ℝ) ^ (k * (s - 1) + m) := by exact_mod_cast hpow_nat
      have h2 : (d : ℝ) ^ (k * (s - 1) + m) = ((d : ℝ) ^ k) ^ ((s : ℝ) - 1) * (d : ℝ) ^ m := by
        rw [pow_add, pow_mul, ← Real.rpow_natCast ((d : ℝ) ^ k) (s - 1),
          Nat.cast_sub (show 1 ≤ s by omega), Nat.cast_one]
      linarith
    have hrpow_le : ((r : ℝ) ^ s / (d : ℝ) ^ m) ^ (1 / ((s : ℝ) - 1)) ≤ (d : ℝ) ^ k := by
      have h1 := Real.rpow_le_rpow (by positivity) hdiv_le (by positivity : 0 ≤ 1 / ((s : ℝ) - 1))
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hs1_pos.ne', Real.rpow_one] at h1
      exact h1
    have hck1 := allOrderConst_lt_one hk
    have hp_lt_dk : (p : ℝ) < (d : ℝ) ^ k := by
      have h1 : allOrderConst k * ((r : ℝ) ^ s / (d : ℝ) ^ m) ^ (1 / ((s : ℝ) - 1)) ≤
          allOrderConst k * (d : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left hrpow_le (allOrderConst_pos hk).le
      have h2 : allOrderConst k * (d : ℝ) ^ k < (d : ℝ) ^ k := by
        nlinarith [pow_pos hd_pos k]
      linarith
    exact_mod_cast hp_lt_dk.le
  -- Apply `allOrder_W_bound` and invert!
  have hWb := allOrder_W_bound hk hW hd hp_le_dk
  have hW_lt : (W p d : ℝ) < (r : ℝ) := by
    have hp_pow : (p : ℝ) ^ γ <
        (allOrderConst k * ((r : ℝ) ^ s / (d : ℝ) ^ m) ^ (1 / ((s : ℝ) - 1))) ^ γ :=
      Real.rpow_lt_rpow (Nat.cast_nonneg p) hp hγ0
    have hcoef_pos : 0 < γ⁻¹ * ((C : ℝ) * (d : ℝ) ^ m) ^ ((s : ℝ)⁻¹) := by positivity
    have hmul := mul_lt_mul_of_pos_left hp_pow hcoef_pos
    have hident : γ⁻¹ * ((C : ℝ) * (d : ℝ) ^ m) ^ ((s : ℝ)⁻¹) *
        (allOrderConst k * ((r : ℝ) ^ s / (d : ℝ) ^ m) ^ (1 / ((s : ℝ) - 1))) ^ γ = (r : ℝ) := by
      have hγ_div : (1 / ((s : ℝ) - 1)) * γ = (s : ℝ)⁻¹ := by
        dsimp only [γ, s, allOrderGamma]
        have h1 : (halfCeil k : ℝ) ≠ 0 := hs_pos.ne'
        have h2 : (halfCeil k : ℝ) - 1 ≠ 0 := hs1_pos.ne'
        field_simp [h1, h2]
      rw [Real.mul_rpow (allOrderConst_pos hk).le (by positivity)]
      dsimp only [allOrderConst]
      rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), hγ_div]
      rw [Real.div_rpow (pow_nonneg hγ0.le s) hC_pos.le,
        Real.div_rpow (pow_nonneg hr_pos.le s) (pow_nonneg hd_pos.le m),
        Real.mul_rpow hC_pos.le (pow_nonneg hd_pos.le m)]
      have hγs : (γ ^ s) ^ ((s : ℝ)⁻¹) = γ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hγ0.le, mul_inv_cancel₀ hs_pos.ne', Real.rpow_one]
      have hrs : ((r : ℝ) ^ s) ^ ((s : ℝ)⁻¹) = (r : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, mul_inv_cancel₀ hs_pos.ne', Real.rpow_one]
      rw [hγs, hrs]
      have hCs_ne : (C : ℝ) ^ ((s : ℝ)⁻¹) ≠ 0 := (Real.rpow_pos_of_pos hC_pos _).ne'
      have hds_ne : ((d : ℝ) ^ m) ^ ((s : ℝ)⁻¹) ≠ 0 := (Real.rpow_pos_of_pos (pow_pos hd_pos m) _).ne'
      field_simp [hγ0.ne', hCs_ne, hds_ne]
    linarith
  exact_mod_cast hW_lt

/-- Dense parameter-counting equation existence (Section 11):
whenever a linear substitution map from a finite-dimensional degree-`p` polynomial space `V`
into a parameter polynomial space `W` satisfies `dim W < dim V`, there exists a nonzero
element in its kernel. -/
theorem allOrder_dense_annihilator {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (φ : V →ₗ[ℂ] W) (hdim : Module.finrank ℂ W < Module.finrank ℂ V) :
    ∃ P : V, P ≠ 0 ∧ φ P = 0 := by
  obtain ⟨P, hPmem, hPne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt hdim)
  exact ⟨P, hPne, LinearMap.mem_ker.mp hPmem⟩

end ConcavityAndBarrier

end SecantCubic
