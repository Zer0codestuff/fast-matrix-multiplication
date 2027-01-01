import RegularI5HalfPureDirection
/-! The two-dimensional station response of a direct three-dyad half
frame has at least two distinct right directions. A single pure
basis member lying in the station kernel leaves the other two as
independent right directions. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K:Type*} [Field K]

theorem rankTwo_common_left_right_span (l:Fin 2→K) (a b:Fin 3→Fin 2→K)
    (hA:∀ j,a j∈K∙l) (hR:2≤Module.finrank K (selectorDyadMap a b).range):
    ∃ j k:Fin 3,b k∉K∙b j :=by
  by_contra! h
  let L:=K∙Matrix.vecMulVec l (b 0)
  have he:(selectorDyadMap a b).range≤L:=by
    rintro M ⟨x,rfl⟩
    change (∑ j,x j•Matrix.vecMulVec (a j) (b j))∈L
    apply Submodule.sum_mem
    intro j hj
    obtain ⟨s,hs⟩:=Submodule.mem_span_singleton.mp (hA j)
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp (h 0 j)
    rw [←hs,←ht]
    exact Submodule.smul_mem _ _ (by
      have hh:Matrix.vecMulVec (s•l) (t•b 0)=(s*t)•Matrix.vecMulVec l (b 0):=by
        ext p q;simp [Matrix.vecMulVec_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul];ring
      rw [hh];exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hr:=Submodule.finrank_mono he
  have hn:Module.finrank K L≤1:=(finrank_span_le_card _).trans (by simp)
  omega

theorem rankTwo_after_zero_dyad (l:Fin 2→K) (a b:Fin 3→Fin 2→K)
    (hA:∀ j,a j∈K∙l) (hR:2≤Module.finrank K (selectorDyadMap a b).range)
    (j0:Fin 3) (hz:a j0=0):
    ∃ j1 j2:Fin 3,j1≠j0∧j2≠j0∧b j2∉K∙b j1:=by
  classical
  by_contra! h
  obtain ⟨j1,hj1,hb1⟩:∃ j1:Fin 3,j1≠j0∧b j1≠0:=by
    by_contra! hn
    have he:selectorDyadMap a b=0:=by
      apply LinearMap.ext
      intro x
      ext p q
      simp only [selectorDyadMap,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.zero_apply,Matrix.zero_apply,Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul]
      apply Finset.sum_eq_zero
      intro j hj
      by_cases hj0:j=j0
      · simp [hj0,hz]
      · simp [hn j hj0]
    rw [he,LinearMap.range_zero,finrank_bot] at hR
    omega
  let L:=K∙Matrix.vecMulVec l (b j1)
  have he:(selectorDyadMap a b).range≤L:=by
    rintro M ⟨x,rfl⟩
    change (∑ j,x j•Matrix.vecMulVec (a j) (b j))∈L
    apply Submodule.sum_mem
    intro j hj
    by_cases hj0:j=j0
    · simp [hj0,hz]
    · obtain ⟨s,hs⟩:=Submodule.mem_span_singleton.mp (hA j)
      obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp (h j1 j hj1 hj0)
      rw [←hs,←ht]
      exact Submodule.smul_mem _ _ (by
        have hh:Matrix.vecMulVec (s•l) (t•b j1)=(s*t)•Matrix.vecMulVec l (b j1):=by
          ext p q;simp [Matrix.vecMulVec_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul];ring
        rw [hh];exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hr:=Submodule.finrank_mono he
  have hn:Module.finrank K L≤1:=(finrank_span_le_card _).trans (by simp)
  omega
#print axioms rankTwo_common_left_right_span
#print axioms rankTwo_after_zero_dyad
end M3Atoms
