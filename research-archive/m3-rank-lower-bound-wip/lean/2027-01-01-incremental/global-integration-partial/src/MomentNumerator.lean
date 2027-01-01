import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
/-! Rational moment numerator degree, without rational-function or
Lagrange interpolation infrastructure. Vanishing m moments implies
R_m=X^m R_0. All moment arguments with ordinary/exceptional nodes use
this exact polynomial identity. -/
open scoped BigOperators Polynomial
namespace M3Atoms
open Polynomial
variable {K J : Type*} [Field K] [Fintype J] [DecidableEq J]

noncomputable def nodePolynomial (t : J→K) : K[X] := ∏ j:J, (X-C (t j))
noncomputable def excludedNodePolynomial (t : J→K) (i : J) : K[X] := ∏ j ∈ (Finset.univ.erase i), (X-C (t j))
noncomputable def momentNumerator (t w : J→K) (k : ℕ) : K[X] :=
    ∑ i:J, C (w i*t i^k)*excludedNodePolynomial t i

/-- Multiplication by the excluded factor fills the full node product. -/
theorem excludedNodePolynomial_mul (t : J→K) (i : J) :
    (X-C (t i))*excludedNodePolynomial t i=nodePolynomial t := by
  simpa [excludedNodePolynomial,nodePolynomial] using Finset.mul_prod_erase Finset.univ (fun j:J=>X-C (t j)) (Finset.mem_univ i)

/-- A single moment is precisely the error of one multiplication by X. -/
theorem momentNumerator_recurrence (t w : J→K) (k : ℕ) :
    X*momentNumerator t w k-momentNumerator t w (k+1)=C (∑ i,w i*t i^k)*nodePolynomial t := by
  unfold momentNumerator
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  rw [map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← excludedNodePolynomial_mul t i,pow_succ]
  simp only [map_mul]
  ring

/-- Vanishing m initial moments implies exact divisibility of the
higher numerator by X^m with quotient the original numerator. -/
theorem momentNumerator_shift (t w : J→K) (m : ℕ)
    (hm : ∀ k<m,∑ i,w i*t i^k=0) : momentNumerator t w m=X^m*momentNumerator t w 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he := momentNumerator_recurrence t w m
    rw [hm m (Nat.lt_succ_self m),map_zero,zero_mul,sub_eq_zero] at he
    rw [← he,ih (fun k hk=>hm k (hk.trans (Nat.lt_succ_self m))),pow_succ]
    ring

/-- A numerator over n nodes has degree at most n−1. -/
theorem momentNumerator_natDegree_le (t w : J→K) (k : ℕ) :
    (momentNumerator t w k).natDegree≤Fintype.card J-1 := by
  classical
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  have hh := Polynomial.natDegree_prod_le (Finset.univ.erase i) (fun j:J=>X-C (t j))
  simp only [Polynomial.natDegree_X_sub_C,Finset.sum_const_nat,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ] at hh
  simpa [excludedNodePolynomial] using hh

/-- The nonzero numerator loses one degree per vanishing moment. -/
theorem momentNumerator_degree_drop (t w : J→K) (m : ℕ)
    (hm : ∀ k<m,∑ i,w i*t i^k=0) (hn : momentNumerator t w 0≠0) :
    (momentNumerator t w 0).natDegree+m≤Fintype.card J-1 := by
  have hh := momentNumerator_natDegree_le t w m
  rw [momentNumerator_shift t w m hm,Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hn,Polynomial.natDegree_X_pow] at hh
  omega

/-- The numerator value at a node is its weight times the nonzero
product of all other node differences. -/
theorem momentNumerator_eval_node (t w : J→K) (k : ℕ) (i : J) :
    (momentNumerator t w k).eval (t i)=w i*t i^k*(∏ j∈Finset.univ.erase i,(t i-t j)) := by
  classical
  unfold momentNumerator
  change (Polynomial.evalRingHom (t i)) (∑ j,C (w j*t j^k)*excludedNodePolynomial t j)=_
  rw [map_sum,Finset.sum_eq_single i]
  · change (C (w i*t i^k)*excludedNodePolynomial t i).eval (t i)=_
    rw [Polynomial.eval_mul,Polynomial.eval_C,excludedNodePolynomial,Polynomial.eval_prod]
    simp [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  · intro j hj hji
    change (C (w j*t j^k)*excludedNodePolynomial t j).eval (t i)=0
    rw [Polynomial.eval_mul,Polynomial.eval_C,excludedNodePolynomial,Polynomial.eval_prod]
    have hz : (∏ l∈Finset.univ.erase j,(X-C (t l)).eval (t i))=0 := by
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm,Finset.mem_univ i⟩)
      simp
    rw [hz,mul_zero]
  · simp

/-- Nonzero node weights force nonzero numerator since the nodes are
distinct, so the degree drop applies to every nonzero scalar coordinate
of a vector-valued moment relation. -/
theorem momentNumerator_nonzero (t w : J→K) (ht : Function.Injective t)
    (i : J) (hw : w i≠0) : momentNumerator t w 0≠0 := by
  intro hz
  have hh := momentNumerator_eval_node t w 0 i
  rw [hz,Polynomial.eval_zero,pow_zero,mul_one] at hh
  have hp : (∏ j∈Finset.univ.erase i,(t i-t j))≠0 := Finset.prod_ne_zero_iff.mpr (by
    intro j hj
    exact sub_ne_zero.mpr (fun he=> (Finset.mem_erase.mp hj).1 (ht he).symm))
  exact mul_ne_zero hw hp hh.symm

#print axioms excludedNodePolynomial_mul
#print axioms momentNumerator_recurrence
#print axioms momentNumerator_shift
#print axioms momentNumerator_natDegree_le
#print axioms momentNumerator_degree_drop
#print axioms momentNumerator_eval_node
#print axioms momentNumerator_nonzero
end M3Atoms
