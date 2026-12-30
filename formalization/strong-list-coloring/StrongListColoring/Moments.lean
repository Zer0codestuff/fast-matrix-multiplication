module
public import StrongListColoring.Vandermonde
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A moment proof of independence for the explicitly translated monomials. -/
@[expose] public section
noncomputable section
namespace StrongListColoring
open Polynomial Finset
variable {p : ℕ} [Fact p.Prime]

theorem powers_moments (a : ZMod p → ZMod p)
    (h : ∀ y, ∑ s, a s * (y+s)^(p-2) = 0) (j : ℕ) (hj : j ≤ p-2) :
    ∑ s, a s * s^j = 0 := by
  let Q : (ZMod p)[X] := ∑ s, C (a s) * (X + C s) ^ (p-2)
  have hp := (Fact.out : p.Prime).two_le
  have hd : Q.natDegree ≤ p-2 := by
    apply natDegree_sum_le_of_forall_le
    exact fun s _ => (natDegree_C_mul_le _ _).trans (by simp [natDegree_pow])
  have hz : Q = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q univ
    · intro y _; simpa [Q, eval_finsetSum] using h y
    · rw [card_univ,ZMod.card]; omega
  have hc := congrArg (fun q : (ZMod p)[X] => q.coeff (p-2-j)) hz
  simp only [Q,finsetSum_coeff,coeff_C_mul,coeff_X_add_C_pow,coeff_zero,
    show p-2-(p-2-j) = j by omega, ← mul_assoc, ← sum_mul] at hc
  have hn : (((p-2).choose (p-2-j) : ℕ) : ZMod p) ≠ 0 := by
    have he := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le (p-2) j)
    intro hzero
    apply factorial_ne_zero (p-2) (p := p) (by omega)
    rw [← he,Nat.cast_mul,Nat.cast_mul,hzero,zero_mul,zero_mul]
  exact (mul_eq_zero.mp hc).resolve_right hn

theorem powers_constant (a : ZMod p → ZMod p)
    (h : ∀ y, ∑ s, a s * (y+s)^(p-2) = 0) (x y : ZMod p) : a x = a y := by
  have ht (z : ZMod p) :
      ∑ s, a s * (s-z)^(p-1) = ∑ s, a s * s^(p-1) := by
    simp_rw [sub_eq_add_neg,add_pow,mul_sum]
    rw [sum_comm, sum_range_succ]
    have hz : ∑ j ∈ range (p-1), ∑ s, a s * (s^j * (-z)^(p-1-j) *
        ((p-1).choose j : ZMod p)) = 0 := by
      apply sum_eq_zero
      intro j hj
      simp only [← mul_assoc, ← sum_mul, powers_moments a h j (by simp at hj; omega), zero_mul]
    rw [hz, zero_add]
    simp
  have he (z : ZMod p) :
      ∑ s, a s * (s-z)^(p-1) = (∑ s, a s) - a z := by
    have hh (s : ZMod p) : a s * (s-z)^(p-1) = a s - if s = z then a s else 0 := by
      by_cases hs : s = z <;> simp [ZMod.pow_card_sub_one,hs,sub_ne_zero]
    simp_rw [hh,sum_sub_distrib]
    simp
  have hh := (ht x).trans (ht y).symm
  rw [he,he] at hh
  exact sub_right_injective hh

theorem positive_powers (a : Fin (p-2) → ZMod p) (c : ZMod p)
    (h : ∀ z : ZMod p, z ≠ 0 → ∑ r, a r * z^(r.val+1) = c) :
    c = 0 ∧ ∀ r, a r = 0 := by
  let Q : (ZMod p)[X] := (∑ r, C (a r) * X^(r.val+1)) - C c
  have hp := (Fact.out : p.Prime).two_le
  have hd : Q.natDegree ≤ p-2 := by
    apply (natDegree_sub_le ..).trans
    apply max_le
    · apply natDegree_sum_le_of_forall_le
      intro r _
      exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
    · simp
  have hz : Q = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q (univ.erase 0)
    · intro z hz
      simp [Q,eval_finsetSum,h z (mem_erase.mp hz).1]
    · rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]; omega
  constructor
  · have he := congrArg (Polynomial.eval 0) hz
    simpa [Q,eval_finsetSum] using he
  · intro r
    have he := congrArg (fun q : (ZMod p)[X] => q.coeff (r.val+1)) hz
    simpa [Q,finsetSum_coeff,coeff_C_mul,coeff_X_pow,Fin.val_inj,mul_ite] using he

/-- Independence on the full affine grid. The second-slot translate coefficients
are constant. The missing value in the first slot then fixes that constant. -/
theorem cyclic_independence (a : Fin (p-2) → ZMod p → ZMod p) (c : ZMod p)
    (h : ∀ x y, c * (x-y)^(p-2) +
      (∑ r, ∑ s, a r s * ((x+s)^(r.val+1) * (y+s)^(p-2))) = 0) :
    c = 0 ∧ ∀ r s, a r s = 0 := by
  let F (s z : ZMod p) := ∑ r, a r s * z^(r.val+1)
  let b (x s : ZMod p) := (if s = -x then c * (-1)^(p-2) else 0) + F s (x+s)
  have hb (x y : ZMod p) : ∑ s, b x s * (y+s)^(p-2) = 0 := by
    simp only [b,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,
      F,sum_mul]
    rw [sum_comm, mul_assoc c, ← mul_pow, show -1 * (y + -x) = x-y by ring]
    simpa only [mul_assoc] using h x y
  have he (s z : ZMod p) (hz : z ≠ 0) : F s z = c * (-1)^(p-2) := by
    have hh := powers_constant (b (z-s)) (hb (z-s)) s (-(z-s))
    have hn : s ≠ -(z-s) := by
      intro h'
      apply hz
      calc
        z = s + (z-s) := by ring
        _ = 0 := by nth_rw 1 [h']; ring
    simp only [b,ite_eq_right hn, ite_true,sub_add_cancel,add_neg_cancel,zero_add] at hh
    simpa [F] using hh
  have hall (s : ZMod p) := positive_powers (fun r => a r s) _ (he s)
  exact ⟨(mul_eq_zero.mp (hall 0).1).resolve_right (pow_ne_zero _ (by simp)),
    fun r s => (hall s).2 r⟩

end StrongListColoring
