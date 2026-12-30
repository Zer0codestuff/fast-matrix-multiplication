module
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! A finite-difference proof of the coefficient form of Combinatorial Nullstellensatz. -/
@[expose] public section
noncomputable section
namespace StrongListColoring

open Finset MvPolynomial
variable {K V : Type*} [Field K]

/-- Weights on a finite set extracting the top coefficient up to degree n. -/
theorem gridWeights (s : Finset K) (n : ℕ) (hn : n < s.card) :
    ∃ w : K → K, ∀ k ≤ n, ∑ x ∈ s, w x * x ^ k = if k = n then 1 else 0 := by
  classical
  induction n generalizing s with
  | zero =>
    obtain ⟨a, ha⟩ := card_pos.mp hn
    refine ⟨fun x => if x = a then 1 else 0, ?_⟩
    intro k hk
    simp [Nat.eq_zero_of_le_zero hk, ha]
  | succ n ih =>
    obtain ⟨a, ha⟩ := card_pos.mp (Nat.zero_lt_of_lt hn)
    obtain ⟨v, hv⟩ := ih (s.erase a) (by rw [card_erase_of_mem ha]; omega)
    let w := fun x => if x = a then -(∑ y ∈ s.erase a, v y / (y - a)) else v x / (x - a)
    have hzero : (∑ x ∈ s, w x) = 0 := by
      rw [← add_sum_erase s w ha]
      simp only [w, ite_true]
      apply neg_add_eq_zero.mpr
      exact sum_congr rfl fun x hx => by rw [ite_eq_right (mem_erase.mp hx).1]
    have step (k : ℕ) :
        (∑ x ∈ s, w x * x ^ (k + 1)) - a * (∑ x ∈ s, w x * x ^ k) =
        ∑ x ∈ s.erase a, v x * x ^ k := by
      rw [mul_sum, ← sum_sub_distrib, ← add_sum_erase s _ ha,
        pow_succ, show w a * (a ^ k * a) - a * (w a * a ^ k) = 0 by ring, zero_add]
      refine sum_congr rfl fun x hx => ?_
      have h := (mem_erase.mp hx).1
      rw [show w x = v x / (x - a) by simp [w, h], pow_succ]
      have hne := sub_ne_zero.mpr h
      field_simp
    refine ⟨w, ?_⟩
    intro k
    induction k with
    | zero => simp [hzero]
    | succ k hk =>
      intro h
      have hh := step k
      rw [hk (by omega), ite_eq_right (by omega : k ≠ n + 1), mul_zero, sub_zero, hv k (by omega)] at hh
      simpa using hh

variable [Fintype V]

/-- Grid interpolation by products of one-dimensional finite differences. -/
theorem combinatorialNullstellensatz (f : MvPolynomial V K) (t : V →₀ ℕ)
    (ht : f.coeff t ≠ 0) (hd : f.totalDegree ≤ t.degree)
    (s : V → Finset K) (hs : ∀ i, t i < (s i).card) :
    ∃ x : V → K, (∀ i, x i ∈ s i) ∧ eval x f ≠ 0 := by
  classical
  choose w hw using fun i => gridWeights (s i) (t i) (hs i)
  let A (d : V →₀ ℕ) := ∏ i, ∑ x ∈ s i, w i x * x ^ d i
  have ha : A t = 1 := prod_eq_one fun i _ => by rw [hw i _ le_rfl, ite_eq_left rfl]
  have hz (d : V →₀ ℕ) (hd' : d ∈ f.support) (hne : d ≠ t) : A d = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, d i < t i := by
      by_contra! h
      have hlt : t.degree < d.degree := by
        rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
        apply sum_lt_sum (fun i _ => h i)
        by_contra! hn
        exact hne (Finsupp.ext fun i => le_antisymm (hn i (mem_univ i)) (h i))
      exact hlt.not_ge ((show d.degree ≤ f.totalDegree from le_totalDegree hd').trans hd)
    exact prod_eq_zero (mem_univ i) (by rw [hw i _ hi.le, ite_eq_right hi.ne])
  have hex : (∑ d ∈ f.support, f.coeff d * A d) = f.coeff t := by
    rw [sum_eq_single_of_mem t (mem_support_iff.mpr ht) (by
      intro d h hne
      rw [hz d h hne, mul_zero]), ha, mul_one]
  have hexp (d : V →₀ ℕ) :
      A d = ∑ x : ∀ i, ↥(s i), (∏ i, w i (x i)) * ∏ i, (x i : K) ^ d i := by
    simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i (x : ↥(s i)) => w i x * (x : K) ^ d i)]
    exact prod_congr rfl fun i _ => sum_subtype (s i) (fun _ => Iff.rfl) _
  by_contra! h
  apply ht
  rw [← hex]
  simp_rw [hexp, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  have hx := h (fun i => (x i : K)) (fun i => (x i).property)
  rw [eval_eq'] at hx
  simp_rw [mul_left_comm (f.coeff _) (∏ i, w i (x i)), ← mul_sum, hx, mul_zero]

end StrongListColoring
