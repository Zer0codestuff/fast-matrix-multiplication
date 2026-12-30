import SecantQuant.ExteriorProduct
import Mathlib.Data.Nat.Choose.Sum

noncomputable section
namespace SecantQuant
open Finset Matrix
open scoped Classical ComplexOrder

/-- Degree-`k` exterior power `x^{\wedge k}`. -/
def extPow {N : ℕ} (x : ExtAlg N) : ℕ → ExtAlg N
  | 0 => extOne
  | k + 1 => wedge (extPow x k) x

lemma extPow_add {N : ℕ} (x : ExtAlg N) (m k : ℕ) :
    extPow x (m + k) = wedge (extPow x m) (extPow x k) := by
  induction k with
  | zero => simp [extPow, wedge_one_right]
  | succ k ih =>
    rw [← Nat.add_assoc, extPow, ih, extPow, wedge_assoc]

lemma extPow_comm_of_comm {N : ℕ} {x y : ExtAlg N} (hxy : wedge x y = wedge y x) :
    ∀ k, wedge (extPow x k) y = wedge y (extPow x k)
  | 0 => by simp [extPow, wedge_one_left, wedge_one_right]
  | k + 1 => by rw [extPow, wedge_assoc, hxy, ← wedge_assoc, extPow_comm_of_comm hxy k, wedge_assoc]

lemma extPow_add_binomial {N : ℕ} {x y : ExtAlg N} (hxy : wedge x y = wedge y x) :
    ∀ n : ℕ, extPow (x + y) n =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℕ) : ℂ) • wedge (extPow x k) (extPow y (n - k))
  | 0 => by simp [extPow, wedge_one_left]
  | n + 1 => by
    rw [extPow, extPow_add_binomial hxy n, wedge_add_right]
    have hsum_wedge : ∀ (f : ℕ → ExtAlg N) (z : ExtAlg N) (s : Finset ℕ),
        wedge (∑ k ∈ s, f k) z = ∑ k ∈ s, wedge (f k) z := by
      intro f z s
      induction s using Finset.induction_on with
      | empty => simp [wedge_zero_left]
      | insert a s ha ih => simp [Finset.sum_insert ha, wedge_add_left, ih]
    rw [hsum_wedge, hsum_wedge]
    -- Standard Pascal identity
    have h1 : ∑ k ∈ Finset.range (n + 1),
        wedge (((n.choose k : ℕ) : ℂ) • wedge (extPow x k) (extPow y (n - k))) x =
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℕ) : ℂ) • wedge (extPow x (k + 1)) (extPow y (n - k)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [wedge_smul_left, wedge_assoc, extPow_comm_of_comm hxy.symm (n - k), ← wedge_assoc]
      rfl
    have h2 : ∑ k ∈ Finset.range (n + 1),
        wedge (((n.choose k : ℕ) : ℂ) • wedge (extPow x k) (extPow y (n - k))) y =
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℕ) : ℂ) • wedge (extPow x k) (extPow y (n + 1 - k)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [wedge_smul_left, wedge_assoc, show n + 1 - k = (n - k) + 1 by omega]
      rfl
    rw [h1, h2]
    funext C
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [add_comm]
    exact (Finset.sum_choose_succ_mul (fun a b => wedge (extPow x a) (extPow y b) C) n).symm

/-- Positive-degree elements (`x ∅ = 0`) vanish on all sets of size `< k` in `extPow x k`. -/
lemma extPow_eq_zero_of_card_lt {N : ℕ} {x : ExtAlg N} (hx0 : x ∅ = 0) :
    ∀ (k : ℕ) (C : Finset (Fin N)), C.card < k → extPow x k C = 0
  | 0, _, h => (Nat.not_lt_zero _ h).elim
  | k + 1, C, h => by
    rw [extPow]
    unfold wedge
    refine Finset.sum_eq_zero fun A hA => ?_
    have hsub := Finset.mem_powerset.mp hA
    by_cases hCA : C \ A = ∅
    · rw [hCA, hx0, mul_zero]
    · have hpos : 0 < (C \ A).card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hCA)
      have hcard := Finset.card_sdiff_add_card_eq_card hsub
      have hlt : A.card < k := by omega
      rw [extPow_eq_zero_of_card_lt hx0 k A hlt, mul_zero, zero_mul]

lemma extPow_eq_zero_of_gt_N {N : ℕ} {x : ExtAlg N} (hx0 : x ∅ = 0) {k : ℕ} (hk : N < k) :
    extPow x k = 0 := by
  funext C
  have hle : C.card ≤ N := by simpa using Finset.card_le_univ C
  exact extPow_eq_zero_of_card_lt hx0 k C (lt_of_le_of_lt hle hk)

/-- Exterior exponential `exp_∧(x) = sum_{k=0}^N (1/k!) x^{\wedge k}`. -/
def extExp {N : ℕ} (x : ExtAlg N) : ExtAlg N :=
  ∑ k ∈ Finset.range (N + 1), (((k.factorial : ℕ) : ℂ)⁻¹) • extPow x k

/-- Exponential homomorphism law: for commuting positive-degree exterior elements `x, y`,
`extExp (x + y) = wedge (extExp x) (extExp y)`. -/
theorem extExp_add {N : ℕ} {x y : ExtAlg N} (hx0 : x ∅ = 0) (hy0 : y ∅ = 0)
    (hxy : wedge x y = wedge y x) :
    extExp (x + y) = wedge (extExp x) (extExp y) := by
  unfold extExp
  have hsum_wedge_l : ∀ (f : ℕ → ExtAlg N) (z : ExtAlg N) (s : Finset ℕ),
      wedge (∑ k ∈ s, f k) z = ∑ k ∈ s, wedge (f k) z := by
    intro f z s
    induction s using Finset.induction_on with
    | empty => simp [wedge_zero_left]
    | insert a s ha ih => simp [Finset.sum_insert ha, wedge_add_left, ih]
  have hsum_wedge_r : ∀ (z : ExtAlg N) (f : ℕ → ExtAlg N) (s : Finset ℕ),
      wedge z (∑ k ∈ s, f k) = ∑ k ∈ s, wedge z (f k) := by
    intro z f s
    induction s using Finset.induction_on with
    | empty => simp [wedge_zero_right]
    | insert a s ha ih => simp [Finset.sum_insert ha, wedge_add_right, ih]
  rw [hsum_wedge_l]
  simp_rw [hsum_wedge_r, wedge_smul_left, wedge_smul_right, smul_smul]
  -- Expand LHS by binomial theorem
  have hlhs : ∑ n ∈ Finset.range (N + 1), (((n.factorial : ℕ) : ℂ)⁻¹) • extPow (x + y) n =
      ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (n + 1),
        ((((k.factorial : ℕ) : ℂ)⁻¹) * ((((n - k).factorial : ℕ) : ℂ)⁻¹)) •
          wedge (extPow x k) (extPow y (n - k)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [extPow_add_binomial hxy n, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [smul_smul]
    congr 1
    have hch : n.choose k * (k.factorial * (n - k).factorial) = n.factorial :=
      by rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hkn
    have hch' : ((n.choose k : ℕ) : ℂ) * (((k.factorial : ℕ) : ℂ) * (((n - k).factorial : ℕ) : ℂ)) =
        ((n.factorial : ℕ) : ℂ) := by exact_mod_cast hch
    have hf1 : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((k.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf3 : (((n - k).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    linear_combination hch'
  rw [hlhs]
  -- On RHS, terms with a + b > N vanish because every subset C has card <= N < a + b!
  have hvanish : ∀ a b : ℕ, N < a + b → wedge (extPow x a) (extPow y b) = 0 := by
    intro a b hab
    funext C
    unfold wedge
    refine Finset.sum_eq_zero fun A hA => ?_
    have hsub := Finset.mem_powerset.mp hA
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    have hle : C.card ≤ N := by simpa using Finset.card_le_univ C
    by_cases ha : A.card < a
    · rw [extPow_eq_zero_of_card_lt hx0 a A ha, mul_zero, zero_mul]
    · have hb : (C \ A).card < b := by omega
      rw [extPow_eq_zero_of_card_lt hy0 b (C \ A) hb, mul_zero]
  -- Reindex sum over (a, b) with a + b <= N to sum over n <= N, k <= n
  let T := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun p => p.1 + p.2 ≤ N
  have hrhs_T :
      ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        ((((a.factorial : ℕ) : ℂ)⁻¹) * (((b.factorial : ℕ) : ℂ)⁻¹)) •
          wedge (extPow x a) (extPow y b) =
      ∑ p ∈ T, ((((p.1.factorial : ℕ) : ℂ)⁻¹) * (((p.2.factorial : ℕ) : ℂ)⁻¹)) •
          wedge (extPow x p.1) (extPow y p.2) := by
    rw [← Finset.sum_product']
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun ⟨a, b⟩ hab hnot => ?_).symm
    have hgt : N < a + b := by
      simp only [Finset.mem_filter, hab, true_and, not_le] at hnot
      exact hnot
    rw [hvanish a b hgt, smul_zero]
  rw [hrhs_T, Finset.sum_sigma']
  refine Finset.sum_bij (fun q _ => (q.2, q.1 - q.2)) ?_ ?_ ?_ ?_
  · intro ⟨n, k⟩ hq
    have hn : n < N + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp hq).1
    have hk : k < n + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp hq).2
    change (k, n - k) ∈ T
    simp only [T, mem_filter, mem_product, mem_range]
    omega
  · intro ⟨n₁, k₁⟩ hq₁ ⟨n₂, k₂⟩ hq₂ h
    have hk₁ : k₁ ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hq₁).2)
    have hk₂ : k₂ ≤ n₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hq₂).2)
    have h1 : k₁ = k₂ := congrArg Prod.fst h
    have h2 : n₁ - k₁ = n₂ - k₂ := congrArg Prod.snd h
    exact Sigma.ext (show n₁ = n₂ by omega) (heq_of_eq h1)
  · intro ⟨a, b⟩ hp
    have h : a + b ≤ N := (Finset.mem_filter.mp hp).2
    exact ⟨⟨a + b, a⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr (show a + b < N + 1 by omega),
        Finset.mem_range.mpr (show a < a + b + 1 by omega)⟩, by simp⟩
  · intro ⟨n, k⟩ _; rfl

end SecantQuant
