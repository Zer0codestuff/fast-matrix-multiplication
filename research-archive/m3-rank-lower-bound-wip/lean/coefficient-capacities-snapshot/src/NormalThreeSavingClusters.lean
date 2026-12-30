import NormalSavingRowBasis
/-! A rank-one normal in a three-row basis belongs to one column
cluster. Distinct basis columns admit only three saving row lines;
exactly one repeated pair admits one row plane and one offpoint. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K:Type*} [Field K]

theorem normal_rankone_expansion_some_column
    (a b:Fin 3→K) (ha:a≠0) (hb:b≠0)
    (t r:Fin 3→Fin 3→K) (ht:∀ j,t j≠0) (hr:LinearIndependent K r)
    (c:Fin 3→K) (he:∑ j,c j • Matrix.vecMulVec (t j) (r j)=Matrix.vecMulVec a b):
    ∃ i:Fin 3,K∙t i=K∙a := by
  have hC:∃ i:Fin 3,c i≠0:=by
    by_contra! h
    have he0:Matrix.vecMulVec a b=0:=by rw [← he];simp [h]
    obtain ⟨i,hi⟩:=exists_nonzero_coord ha
    obtain ⟨j,hj⟩:=exists_nonzero_coord hb
    have hh:=congrFun (congrFun he0 i) j
    exact mul_ne_zero hi hj hh
  obtain ⟨i,hi⟩:=hC
  exact ⟨i,normal_rankone_expansion_columns a b ha hb t r ht hr c he i hi⟩

theorem normal_distinct_basis_any_row
    (a b:Fin 3→K) (ha:a≠0) (hb:b≠0)
    (t r:Fin 3→Fin 3→K) (ht:∀ j,t j≠0) (hr:LinearIndependent K r)
    (htr:Pairwise (fun i j=>K∙t i≠K∙t j))
    (c:Fin 3→K) (he:∑ j,c j • Matrix.vecMulVec (t j) (r j)=Matrix.vecMulVec a b):
    ∃ i:Fin 3,K∙b=K∙r i := by
  obtain ⟨i,hi⟩:=normal_rankone_expansion_some_column a b ha hb t r ht hr c he
  have hR(j:Fin 3) (hj:K∙t j=K∙a):r j∈K∙r i:=by
    have heq:j=i:=by by_contra hn;exact htr hn (hj.trans hi.symm)
    subst j
    exact Submodule.mem_span_singleton_self _
  have hmem:=normal_rankone_expansion_row_cluster a b ha hb t r ht hr c he (K∙r i) hR
  have hle:K∙b≤K∙r i:=(Submodule.span_singleton_le_iff_mem _ _).mpr hmem
  have hri:r i≠0:=hr.ne_zero i
  exact ⟨i,Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_span_singleton hb,finrank_span_singleton hri])⟩

theorem normal_three_basis_two_clusters
    (a b:Fin 3→K) (ha:a≠0) (hb:b≠0)
    (t r:Fin 3→Fin 3→K) (ht:∀ j,t j≠0) (hr:LinearIndependent K r)
    (i j k:Fin 3) (hij:i≠j) (hik:i≠k) (hjk:j≠k)
    (hijCol:K∙t i=K∙t j) (hikCol:K∙t i≠K∙t k)
    (c:Fin 3→K) (he:∑ l,c l • Matrix.vecMulVec (t l) (r l)=Matrix.vecMulVec a b):
    (K∙a=K∙t i∧b∈Submodule.span K ({r i,r j}:Set (Fin 3→K)))∨
    (K∙a=K∙t k∧K∙b=K∙r k) := by
  obtain ⟨l,hl⟩:=normal_rankone_expansion_some_column a b ha hb t r ht hr c he
  have hAll(m:Fin 3):m=i∨m=j∨m=k:=by omega
  have hcase:K∙a=K∙t i∨K∙a=K∙t k:=by
    rcases hAll l with rfl|rfl|rfl
    · exact Or.inl hl.symm
    · exact Or.inl (hl.symm.trans hijCol.symm)
    · exact Or.inr hl.symm
  rcases hcase with ha0|ha1
  · left
    refine ⟨ha0,?_⟩
    apply normal_rankone_expansion_row_cluster a b ha hb t r ht hr c he
    intro m hm
    rcases hAll m with rfl|rfl|rfl
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · exact (hikCol (ha0.symm.trans hm.symm)).elim
  · right
    refine ⟨ha1,?_⟩
    have hmem: b∈K∙r k:=by
      apply normal_rankone_expansion_row_cluster a b ha hb t r ht hr c he
      intro m hm
      rcases hAll m with rfl|rfl|rfl
      · exact (hikCol (hm.trans ha1)).elim
      · exact (hikCol (hijCol.trans (hm.trans ha1))).elim
      · exact Submodule.mem_span_singleton_self _
    exact Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)
      (by rw [finrank_span_singleton hb,finrank_span_singleton (hr.ne_zero k)])

#print axioms normal_distinct_basis_any_row
#print axioms normal_three_basis_two_clusters
end M3Foundation
