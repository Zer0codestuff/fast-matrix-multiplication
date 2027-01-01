import PolynomialLowRankFactor
import QuadraticPolynomial
import AdjugateEntryForm
import Mathlib.Tactic.LinearCombination
set_option maxHeartbeats 1000000

/-! Exact adjugate and primitive factor of a generically rank-two
quadratic polynomial matrix. Works in every characteristic. -/
open scoped Matrix BigOperators
namespace M3Integration
open Polynomial

variable {K:Type*} [Field K]

theorem quadratic_adjugate_degree (M:Matrix (Fin 3) (Fin 3) K[X])
    (hM:∀ p q,(M p q).natDegree≤2) : ∀ i j,(M.adjugate i j).natDegree≤4 := by
  intro i j
  obtain ⟨a,b,c,d,e,f,g,h,he⟩:=adjugate_entry_difference M i j
  rw [he]
  exact natDegree_sub_le_of_le
    (natDegree_mul_le_of_le (hM a b) (hM c d))
    (natDegree_mul_le_of_le (hM e f) (hM g h))

theorem quadratic_adjugate_factor (M:Matrix (Fin 3) (Fin 3) K[X])
    (hs:M.det=0) (hn:¬∀ p q i j,M p i*M q j=M p j*M q i)
    (hM:∀ p q,(M p q).natDegree≤2) :
    ∃ (g:K[X]) (u c v d:Fin 3→K[X]),g≠0 ∧
      (∑ i,c i*u i=1) ∧ (∑ i,d i*v i=1) ∧
      (∀ i j,M.adjugate i j=g*u i*v j) ∧
      (∀ i j,(g*u i*v j).natDegree≤4) := by
  classical
  have hnA:M.adjugate≠0:=fun he=>hn (adjugate_zero_minors M he)
  have he:M.adjugate.adjugate=0 := by
    rw [Matrix.adjugate_adjugate _ (by decide),hs]
    simp
  obtain ⟨g,u,c,v,d,hg,hu,hv,hf⟩:=primitive_rankone_matrix_three_square M.adjugate hnA
    (adjugate_zero_minors _ he)
  exact ⟨g,u,c,v,d,hg,hu,hv,hf,fun i j=>by rw [←hf];exact quadratic_adjugate_degree M hM i j⟩

set_option pp.fullNames true
#print axioms quadratic_adjugate_degree
#print axioms quadratic_adjugate_factor
end M3Integration
