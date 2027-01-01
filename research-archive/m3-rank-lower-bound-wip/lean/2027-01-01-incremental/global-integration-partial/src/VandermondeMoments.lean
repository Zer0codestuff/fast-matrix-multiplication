import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Exact vector-valued moment elimination over arbitrary fields.
If the first n moments of n distinct nodes lie in a submodule,
each group itself lies in that submodule. No scalar choice or
characteristic restriction; useful for native Hankel group release. -/
open scoped BigOperators
namespace M3Integration
variable {K X:Type*} [Field K] [AddCommGroup X] [Module K X]
variable {n:Nat}

theorem powers_rows_independent (t:Fin n→K) (ht:Function.Injective t) :
    LinearIndependent K (fun k:Fin n=>fun j:Fin n=>t j^k.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hh (j:Fin n):∑ i:Fin n,c i*t j^i.val=0 := by
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hc j
  exact congrFun (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero ht hh) k

theorem powers_rows_span (t:Fin n→K) (ht:Function.Injective t) :
    Submodule.span K (Set.range fun k:Fin n=>fun j:Fin n=>t j^k.val)=⊤ := by
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_span_eq_card (powers_rows_independent t ht),finrank_top,
    Module.finrank_fintype_fun_eq_card]

theorem vector_moments_in_submodule (t:Fin n→K) (ht:Function.Injective t)
    (v:Fin n→X) (L:Submodule K X)
    (h:∀ k:Fin n,(∑ j:Fin n,(t j)^k.val • v j)∈L) :
    ∀ j:Fin n,v j∈L := by
  classical
  let F:=Fintype.linearCombination K v
  have hspan:Submodule.span K (Set.range fun k:Fin n=>fun j:Fin n=>t j^k.val)≤L.comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact h k
  rw [powers_rows_span t ht] at hspan
  intro j
  have hh:Pi.single j (1:K)∈L.comap F:=hspan Submodule.mem_top
  change F (Pi.single j 1)∈L at hh
  simpa [F] using hh

theorem vector_moments_zero (t:Fin n→K) (ht:Function.Injective t)
    (v:Fin n→X)
    (h:∀ k:Fin n,(∑ j:Fin n,(t j)^k.val • v j)=0) :
    ∀ j:Fin n,v j=0 := by
  intro j
  simpa using (vector_moments_in_submodule t ht v (⊥ : Submodule K X)
    (fun k=>by simpa using h k) j)

#print axioms powers_rows_independent
#print axioms powers_rows_span
#print axioms vector_moments_in_submodule
#print axioms vector_moments_zero
end M3Integration
