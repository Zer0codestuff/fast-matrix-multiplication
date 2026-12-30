import SecantQuant.Potential
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace SecantQuant
open Finset Matrix
open scoped Classical ComplexOrder

/-! ## Section 4 prefix summation (Eq. 9) and AM-GM success threshold -/

section PrefixAndAMGM

/-- Discarded-weight and retained-trace bounds (Section 4):
If `w` is a probability distribution on `I`, `0 <= d i <= 1`, and `sum w_i d_i >= 1 - 2 * eps`,
then the subset `R = {i | 1/2 <= d i}` discards weight at most `4 * eps` and retains weighted
normalized trace at least `1 - 6 * eps` (in fact `>= 1 - 4 * eps`). -/
theorem retained_rows_trace {I : Type*} [Fintype I] {w d : I → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hw : InSimplex w) (hd0 : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ 1)
    (htr : 1 - 2 * ε ≤ ∑ i, w i * d i) :
    let R := Finset.univ.filter fun i : I => (1 / 2 : ℝ) ≤ d i
    (∑ i ∈ Rᶜ, w i ≤ 4 * ε) ∧ (1 - 6 * ε ≤ ∑ i ∈ R, w i * d i) := by
  intro R
  have hsplit_w : ∑ i ∈ R, w i + ∑ i ∈ Rᶜ, w i = 1 := by
    rw [Finset.sum_add_sum_compl, hw.2]
  have hsplit_wd : ∑ i ∈ R, w i * d i + ∑ i ∈ Rᶜ, w i * d i = ∑ i, w i * d i :=
    Finset.sum_add_sum_compl R _
  have hR_le : ∑ i ∈ R, w i * d i ≤ ∑ i ∈ R, w i :=
    Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hw.1 i) (hd1 i)
  have hRc_le : ∑ i ∈ Rᶜ, w i * d i ≤ (1 / 2) * ∑ i ∈ Rᶜ, w i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hlt : d i < 1 / 2 := by
      have hnot : i ∉ R := Finset.mem_compl.mp hi
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      exact hnot
    have := hw.1 i
    nlinarith
  have hdisc : ∑ i ∈ Rᶜ, w i ≤ 4 * ε := by linarith
  have hret : 1 - 6 * ε ≤ ∑ i ∈ R, w i * d i := by linarith
  exact ⟨hdisc, hret⟩

/-- Successive weight differences `Delta w_k = w_k - w_{k+1}` (with `w_m = 0`) on a finite
descending weight list `w : Fin m -> ℝ`. -/
def weightDiff {m : ℕ} (w : Fin m → ℝ) (k : Fin m) : ℝ :=
  if h : k.val + 1 < m then w k - w ⟨k.val + 1, h⟩ else w k

/-- Abel summation by parts for `weightDiff`:
1. `sum_k Delta w_k = w 0` (for `m >= 1`).
2. `sum_k Delta w_k * (sum_{i <= k} d i) = sum_i w_i * d_i`. -/
lemma sum_weightDiff {m : ℕ} (hm : 0 < m) (w : Fin m → ℝ) :
    ∑ k : Fin m, weightDiff w k = w ⟨0, hm⟩ := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp [weightDiff]
    | succ m =>
      rw [Fin.sum_univ_succ]
      have h0 : weightDiff w 0 = w 0 - w 1 := by
        unfold weightDiff
        have hlt : (0 : Fin (m + 2)).val + 1 < m + 2 := by simp
        rw [dif_pos hlt]
        rfl
      have htail : ∑ k : Fin (m + 1), weightDiff w k.succ =
          ∑ k : Fin (m + 1), weightDiff (fun j : Fin (m + 1) => w j.succ) k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold weightDiff
        by_cases hk : k.val + 1 < m + 1
        · have hk' : k.succ.val + 1 < m + 2 := by simp; omega
          rw [dif_pos hk', dif_pos hk]
          rfl
        · have hk' : ¬ (k.succ.val + 1 < m + 2) := by simp; omega
          rw [dif_neg hk', dif_neg hk]
      rw [h0, htail, ih (Nat.succ_pos m) (fun j => w j.succ)]
      change w 0 - w 1 + w 1 = w 0
      exact sub_add_cancel _ _

lemma abel_prefix_sum {m : ℕ} (w d : Fin m → ℝ) :
    ∑ k : Fin m, weightDiff w k *
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≤ k.val), d i) =
      ∑ i : Fin m, w i * d i := by
  simp_rw [Finset.mul_sum]
  have hswap :
      ∑ k : Fin m, ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≤ k.val),
        weightDiff w k * d i =
      ∑ i : Fin m, (∑ k ∈ Finset.univ.filter (fun k : Fin m => i.val ≤ k.val),
        weightDiff w k) * d i := by
    simp_rw [Finset.sum_filter, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
      split_ifs <;> ring
  rw [hswap]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  -- Telescoping sum_{k >= i} weightDiff w k = w i
  have htele : ∀ (n : ℕ) (f : Fin n → ℝ) (i : Fin n),
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val ≤ k.val), weightDiff f k = f i := by
    intro n
    induction n with
    | zero => intro f i; exact i.elim0
    | succ n ih =>
      intro f i
      cases i using Fin.cases with
      | zero =>
        have hall : Finset.univ.filter (fun k : Fin (n + 1) => (0 : Fin (n + 1)).val ≤ k.val) =
            Finset.univ := by ext k; simp
        rw [hall]
        exact sum_weightDiff (Nat.succ_pos n) f
      | succ i =>
        have hbi : ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => i.succ.val ≤ k.val),
              weightDiff f k =
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val ≤ k.val),
              weightDiff (fun j : Fin n => f j.succ) k := by
          refine Finset.sum_bij (fun k hk => k.pred (by
              have := (Finset.mem_filter.mp hk).2
              intro h0; subst h0; simp at this))
            (fun k hk => by
              have hle := (Finset.mem_filter.mp hk).2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_pred, Fin.val_succ] at hle ⊢
              omega)
            (fun k₁ hk₁ k₂ hk₂ h => by
              have h1 : k₁ ≠ 0 := by
                have := (Finset.mem_filter.mp hk₁).2; intro h0; subst h0; simp at this
              have h2 : k₂ ≠ 0 := by
                have := (Finset.mem_filter.mp hk₂).2; intro h0; subst h0; simp at this
              exact Fin.pred_inj.mp h)
            (fun j hj => ⟨j.succ, by
              have := (Finset.mem_filter.mp hj).2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
              omega, by simp⟩)
            (fun k hk => by
              have hne : k ≠ 0 := by
                have := (Finset.mem_filter.mp hk).2; intro h0; subst h0; simp at this
              set j := k.pred hne
              have hkj : k = j.succ := (Fin.succ_pred k hne).symm
              rw [hkj]
              unfold weightDiff
              by_cases hj : j.val + 1 < n
              · have hj' : j.succ.val + 1 < n + 1 := by simp; omega
                rw [dif_pos hj', dif_pos hj]; rfl
              · have hj' : ¬ (j.succ.val + 1 < n + 1) := by simp; omega
                rw [dif_neg hj', dif_neg hj])
        rw [hbi]
        exact ih (fun j => f j.succ) i
  exact htele m w i

/-- Section 4 prefix summation inequality (Eq. 9, unconditional):
If `w : Fin m -> ℝ` is antitone and nonnegative with `m >= 1` and `a = w 0`, `d : Fin m -> ℝ`
satisfies `sum w_i d_i >= 1 - 6 * eps`, and each prefix rank `r k` satisfies the Section 1 bound
`sum_{i <= k} d_i <= 2 * r k - 1 + r k / (10 * H)` with `r k <= H`, then
`sum_k Delta w_k * r_k >= 1/2 - 3 * eps + 0.45 * a`. -/
theorem prefix_summation_eq9 {m : ℕ} (hm : 0 < m) (w d : Fin m → ℝ) (r : Fin m → ℝ)
    {ε H : ℝ} (hH : 0 < H)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_anti : Antitone w)
    (htr : 1 - 6 * ε ≤ ∑ i, w i * d i)
    (hr_le : ∀ k, r k ≤ H)
    (hsec1 : ∀ k : Fin m,
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≤ k.val), d i ≤
        2 * r k - 1 + r k / (10 * H)) :
    (1 / 2 : ℝ) - 3 * ε + (45 / 100 : ℝ) * w ⟨0, hm⟩ ≤
      ∑ k : Fin m, weightDiff w k * r k := by
  have hdw_nn : ∀ k : Fin m, 0 ≤ weightDiff w k := by
    intro k
    unfold weightDiff
    split_ifs with h
    · exact sub_nonneg.mpr (hw_anti (Fin.le_iff_val_le_val.mpr (Nat.le_succ k.val)))
    · exact hw_nn k
  have hr_lower : ∀ k : Fin m,
      ((∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≤ k.val), d i) + (9 / 10 : ℝ)) / 2 ≤
        r k := by
    intro k
    have h1 := hsec1 k
    have h2 : r k / (10 * H) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [hr_le k]
    linarith
  calc
    (1 / 2 : ℝ) - 3 * ε + (45 / 100 : ℝ) * w ⟨0, hm⟩
        ≤ (1 / 2 : ℝ) * (∑ i : Fin m, w i * d i) + (45 / 100 : ℝ) * w ⟨0, hm⟩ := by linarith
    _ = ∑ k : Fin m, weightDiff w k *
          (((∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≤ k.val), d i) + (9 / 10 : ℝ)) / 2) := by
      have h1 : ∀ k : Fin m,
          weightDiff w k *
            (((∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≤ k.val), d i) + (9 / 10 : ℝ)) / 2) =
          (1 / 2 : ℝ) * (weightDiff w k *
              ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≤ k.val), d i) +
          (45 / 100 : ℝ) * weightDiff w k := fun k => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, abel_prefix_sum, sum_weightDiff hm]
    _ ≤ ∑ k : Fin m, weightDiff w k * r k :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hr_lower k) (hdw_nn k)

/-- Section 4 AM-GM success threshold (unconditional for all `K >= 5`):
Whenever `W_J >= 1/2 - 3 * eps + 0.45 * a`, `0 < a`, `0.49 <= W_J`, and `W_J <= |J| * a`,
every superset of size `2 * b >= |J|` satisfies
`W_J + lambda * b >= W_J + lambda * |J| / 2 >= 1/2 + 1 / (20 * K)`. -/
theorem amgm_success_threshold {K : ℕ} (hK : 5 ≤ K) {W_J a cardJ : ℝ}
    (ha : 0 < a) (hW_eq9 : (1 / 2 : ℝ) - 3 * epsParam K + (45 / 100 : ℝ) * a ≤ W_J)
    (hW49 : (49 / 100 : ℝ) ≤ W_J) (hcard : W_J ≤ cardJ * a) :
    (1 / 2 : ℝ) + 1 / (20 * (K : ℝ)) ≤ W_J + lambdaParam K * cardJ / 2 := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hlam : lambdaParam K = 1 / (100 * (K : ℝ) ^ 2) := rfl
  have heps : epsParam K = 1 / (10 ^ 4 * (K : ℝ)) := rfl
  have hcard_ge : (49 / 100 : ℝ) / a ≤ cardJ := by
    rw [div_le_iff₀ ha]; linarith
  have hlam_pos : 0 < lambdaParam K := lambdaParam_pos (by omega)
  have hstep1 : (1 / 2 : ℝ) - 3 * epsParam K + (45 / 100 : ℝ) * a +
      (245 / 1000 : ℝ) * lambdaParam K / a ≤ W_J + lambdaParam K * cardJ / 2 := by
    have hmul : (245 / 1000 : ℝ) * lambdaParam K / a ≤ lambdaParam K * cardJ / 2 := by
      have : lambdaParam K * ((49 / 100 : ℝ) / a) ≤ lambdaParam K * cardJ :=
        mul_le_mul_of_nonneg_left hcard_ge hlam_pos.le
      linarith [show (245 / 1000 : ℝ) * lambdaParam K / a = lambdaParam K * ((49 / 100 : ℝ) / a) / 2 by ring]
    linarith
  have hamgm : 3 * epsParam K + 1 / (20 * (K : ℝ)) ≤
      (45 / 100 : ℝ) * a + (245 / 1000 : ℝ) * lambdaParam K / a := by
    have hLHS_nn : 0 ≤ 3 * epsParam K + 1 / (20 * (K : ℝ)) := by
      rw [heps]; positivity
    have hRHS_nn : 0 ≤ (45 / 100 : ℝ) * a + (245 / 1000 : ℝ) * lambdaParam K / a := by positivity
    have hsq_ineq : (3 * epsParam K + 1 / (20 * (K : ℝ))) ^ 2 ≤
        4 * ((45 / 100 : ℝ) * a) * ((245 / 1000 : ℝ) * lambdaParam K / a) := by
      have hcancel : 4 * ((45 / 100 : ℝ) * a) * ((245 / 1000 : ℝ) * lambdaParam K / a) =
          (441 / 100000 : ℝ) / (K : ℝ) ^ 2 := by
        rw [hlam]; field_simp; ring
      have hlhs : (3 * epsParam K + 1 / (20 * (K : ℝ))) ^ 2 =
          (503 / 10000 : ℝ) ^ 2 / (K : ℝ) ^ 2 := by
        rw [heps]; field_simp; ring
      rw [hcancel, hlhs]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      norm_num
    have hsq_rhs : 4 * ((45 / 100 : ℝ) * a) * ((245 / 1000 : ℝ) * lambdaParam K / a) ≤
        ((45 / 100 : ℝ) * a + (245 / 1000 : ℝ) * lambdaParam K / a) ^ 2 := by
      nlinarith [sq_nonneg ((45 / 100 : ℝ) * a - (245 / 1000 : ℝ) * lambdaParam K / a)]
    nlinarith
  linarith

end PrefixAndAMGM

end SecantQuant
