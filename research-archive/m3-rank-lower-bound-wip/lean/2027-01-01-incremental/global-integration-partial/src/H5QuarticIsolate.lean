import Mathlib.Algebra.Polynomial.BigOperators
import RationalSevenGroupExclusion

/-! Isolate a prescribed node while killing at most four others,
without specializing the generic source defining the native bank. -/
noncomputable section
namespace M3Integration
open Classical Polynomial
open scoped BigOperators
variable {F:Type*} [Field F]

theorem quartic_isolate_node {n:Nat} (t:Fin n→F) (ht:Function.Injective t)
    (G:Finset (Fin n)) (hG:G.card≤4) (j:Fin n) (hj:j∉G):
    ∃q:Fin 5→F,fieldQuarticEval t q j≠0∧∀k∈G,fieldQuarticEval t q k=0 := by
  let P:F[X]:=∏k∈G,(X-C (t k))
  have hDeg:P.natDegree<5:=by
    have hh:=Polynomial.natDegree_prod_le G (fun k=>X-C (t k))
    change P.natDegree≤∑k∈G,(X-C (t k)).natDegree at hh
    simp [Polynomial.natDegree_X_sub_C] at hh
    omega
  let q:Fin 5→F:=fun k=>P.coeff k.val
  have he(k:Fin n):fieldQuarticEval t q k=P.eval (t k):=by
    unfold fieldQuarticEval
    rw [Polynomial.eval_eq_sum_range' hDeg (t k),←Fin.sum_univ_eq_sum_range]
  refine ⟨q,?_ ,?_⟩
  · rw [he,show P=∏k∈G,(X-C (t k)) from rfl,eval_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun k hk=>by
      simp only [eval_sub,eval_X,eval_C]
      exact sub_ne_zero.mpr (fun h=>hj (ht h ▸ hk)))
  · intro k hk
    rw [he,show P=∏l∈G,(X-C (t l)) from rfl,eval_prod]
    exact Finset.prod_eq_zero hk (by simp)

set_option pp.fullNames true
#print axioms quartic_isolate_node
end M3Integration
