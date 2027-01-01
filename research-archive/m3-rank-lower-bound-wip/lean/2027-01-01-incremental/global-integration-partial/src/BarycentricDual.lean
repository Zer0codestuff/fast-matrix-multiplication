import MomentNumerator
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
/-! Weighted Vandermonde duality via the exact moment numerator. No
separability, rational curves, or projective geometry prerequisites. -/
open scoped BigOperators Polynomial
namespace M3Atoms
open Polynomial
variable {K J : Type*} [Field K] [Fintype J] [DecidableEq J]

noncomputable def baryWeight (t : J→K) (i : J) : K := (∏ j∈Finset.univ.erase i,(t i-t j))⁻¹

theorem baryWeight_nonzero (t : J→K) (ht : Function.Injective t) (i : J) : baryWeight t i≠0 := by
  apply inv_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun he=>(Finset.mem_erase.mp hj).1 (ht he).symm)

/-- Interpolation of monomials at the distinct nodes, directly by the
node count and the degree bound of the rational numerator. -/
theorem baryNumerator_eq_X_pow (t : J→K) (ht : Function.Injective t) (k : ℕ) (hk : k<Fintype.card J) :
    momentNumerator t (baryWeight t) k=X^k := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ ht
  · intro j
    rw [momentNumerator_eval_node,Polynomial.eval_pow,Polynomial.eval_X]
    have hp : (∏ l∈Finset.univ.erase j,(t j-t l))≠0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro l hl
      exact sub_ne_zero.mpr (fun he=>(Finset.mem_erase.mp hl).1 (ht he).symm)
    unfold baryWeight
    field_simp [hp]
  · rw [Polynomial.natDegree_X_pow,max_lt_iff]
    exact ⟨lt_of_le_of_lt (momentNumerator_natDegree_le t (baryWeight t) k) (by omega),hk⟩

/-- The barycentric weights annihilate all powers below n−1. -/
theorem baryWeight_moment_zero (t : J→K) (ht : Function.Injective t) (k : ℕ) (hk : k+1<Fintype.card J) :
    (∑ i,baryWeight t i*t i^k)=0 := by
  have hh := momentNumerator_recurrence t (baryWeight t) k
  rw [baryNumerator_eq_X_pow t ht k (by omega),baryNumerator_eq_X_pow t ht (k+1) hk] at hh
  have hD : nodePolynomial t≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact Polynomial.X_sub_C_ne_zero _
  have he : X*X^k-(X^ (k+1) : K[X])=0 := by rw [pow_succ]; ring
  rw [he] at hh
  exact Polynomial.C_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right hD)

#print axioms baryWeight_nonzero
#print axioms baryNumerator_eq_X_pow
#print axioms baryWeight_moment_zero
end M3Atoms
