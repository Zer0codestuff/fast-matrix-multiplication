import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
/-! The polynomial-window lemma in the critical-growth-one argument.
Its finite distinct-node and window hypotheses are explicit. -/
namespace M3Pointcap
open Polynomial
variable {K I : Type*} [Field K] [Fintype I]

/-- A multiplier represented by degree ≤ell on more than ell+1 distinct
nodes must be affine if multiplying each of the first ell powers is still
represented by degree ≤ell. -/
theorem affine_multiplier_degree (nodes : I → K) (hnodesInjective : Function.Injective nodes)
    (ell : ℕ) (hell : 0 < ell) (hnodes : ell+1 < Fintype.card I)
    (p : K[X]) (hp : p.natDegree ≤ ell)
    (hwindow : ∀ j < ell, ∃ q : K[X], q.natDegree ≤ ell ∧
      ∀ i, (p * X^j).eval (nodes i) = q.eval (nodes i)) :
    p.natDegree ≤ 1 := by
  by_contra! hd
  have hp0 : p ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hd
    omega
  let j := ell + 1 - p.natDegree
  have hj : j < ell := by dsimp [j]; omega
  obtain ⟨q,hq,heval⟩ := hwindow j hj
  have hm : (p * X^j).natDegree = ell+1 := by
    rw [natDegree_mul_X_pow j hp0]
    dsimp [j]
    omega
  have heq := eq_of_natDegree_lt_card_of_eval_eq
    (p * X^j) q hnodesInjective heval (by rw [hm]; omega)
  have hdeg : (p * X^j).natDegree = q.natDegree := congrArg natDegree heq
  omega

theorem affine_multiplier_values (nodes : I → K) (hnodesInjective : Function.Injective nodes)
    (ell : ℕ) (hell : 0 < ell) (hnodes : ell+1 < Fintype.card I)
    (p : K[X]) (hp : p.natDegree ≤ ell)
    (hwindow : ∀ j < ell, ∃ q : K[X], q.natDegree ≤ ell ∧
      ∀ i, (p * X^j).eval (nodes i) = q.eval (nodes i)) :
    ∃ a b : K, ∀ i, p.eval (nodes i) = a * nodes i + b := by
  have hd := affine_multiplier_degree nodes hnodesInjective ell hell hnodes p hp hwindow
  obtain ⟨a,b,he⟩ := exists_eq_X_add_C_of_natDegree_le_one hd
  exact ⟨a,b,fun i => by rw [he]; simp⟩

#print axioms affine_multiplier_degree
#print axioms affine_multiplier_values
end M3Pointcap
