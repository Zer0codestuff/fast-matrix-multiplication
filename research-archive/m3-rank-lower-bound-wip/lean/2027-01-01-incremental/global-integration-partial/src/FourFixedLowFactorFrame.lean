import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.LinearCombination

/-! Four fixed low directions give the conic pencil
Y(X-Z), Z(X-Y). Its common reduced factors force either a fixed
2D source-row bank or one of four projective literal matrices.
This file isolates the field-linear part from UFD extraction. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped BigOperators
variable {F V:Type*} [Field F] [AddCommGroup V] [Module F V]

def confluentFourFrame (X Y Z:V):Fin 4→V:=![Y,X-Z,Z,X-Y]

def confluentFourSigns (F:Type*) [Field F]:Fin 4→F:=![1,-1,-1,1]

theorem confluentFourFrame_relation (X Y Z:V):
    ∑j:Fin 4,confluentFourSigns F j • confluentFourFrame X Y Z j=0 := by
  simp [confluentFourSigns,confluentFourFrame,Fin.sum_univ_succ]
  abel

theorem confluentFourFrame_row_span (X Y Z:V) (S:Submodule F V)
    (h:∀j,confluentFourFrame X Y Z j∈S):X∈S∧Y∈S∧Z∈S := by
  have hy:Y∈S:=h 0
  have hz:Z∈S:=h 2
  have hxz:X-Z∈S:=h 1
  exact ⟨by simpa using S.add_mem hxz hz,hy,hz⟩

theorem shared_linear_factor_frame (P Q L X Y Z:V)
    (hPQ:LinearIndependent F (![P,Q]:Fin 2→V))
    (a b c d:F) (ha:a≠0) (hb:b≠0) (hc:c≠0) (hd:d≠0)
    (hP:(Y=a • P∧X-Z=b • L)∨(Y=b • L∧X-Z=a • P))
    (hQ:(Z=c • Q∧X-Y=d • L)∨(Z=d • L∧X-Y=c • Q)):
    X∈F∙P⊔F∙Q∧Y∈F∙P⊔F∙Q∧Z∈F∙P⊔F∙Q := by
  let S:=F∙P⊔F∙Q
  have hp:P∈S:=Submodule.mem_sup_left (Submodule.mem_span_singleton_self P)
  have hq:Q∈S:=Submodule.mem_sup_right (Submodule.mem_span_singleton_self Q)
  have hnon (r s:F) (hr:r≠0) (hs:s≠0):r • P+s • Q≠0:=by
    intro h
    have e:∑j:Fin 2,(![r,s]:Fin 2→F) j • (![P,Q]:Fin 2→V) j=0:=by
      simpa [Fin.sum_univ_two] using h
    exact hr (Fintype.linearIndependent_iff.mp hPQ ![r,s] e 0)
  have hL:L∈S:=by
    have he:Y+(X-Y)-Z-(X-Z)=0:=by abel
    rcases hP with ⟨h0,h1⟩|⟨h0,h1⟩ <;> rcases hQ with ⟨h2,h3⟩|⟨h2,h3⟩ <;>
      rw [h1,h3,h0,h2] at he
    · have h:(d-b) • L=(-a) • P+c • Q:=by
        apply sub_eq_zero.mp
        convert he using 1 <;> simp only [sub_smul,add_smul,neg_smul] <;> abel
      have hn:d-b≠0:=by intro hz;rw [hz,zero_smul] at h;exact hnon (-a) c (neg_ne_zero.mpr ha) hc h.symm
      exact (S.smul_mem_iff hn).mp (h.symm ▸ S.add_mem (S.smul_mem (-a) hp) (S.smul_mem c hq))
    · have h:(-(d+b)) • L=(-a) • P+(-c) • Q:=by
        apply sub_eq_zero.mp
        convert he using 1 <;> simp only [sub_smul,add_smul,neg_smul] <;> abel
      have hn:-(d+b)≠0:=by intro hz;rw [hz,zero_smul] at h;exact hnon (-a) (-c) (neg_ne_zero.mpr ha) (neg_ne_zero.mpr hc) h.symm
      exact (S.smul_mem_iff hn).mp (h.symm ▸ S.add_mem (S.smul_mem (-a) hp) (S.smul_mem (-c) hq))
    · have h:(b+d) • L=a • P+c • Q:=by
        apply sub_eq_zero.mp
        convert he using 1 <;> simp only [sub_smul,add_smul,neg_smul] <;> abel
      have hn:b+d≠0:=by intro hz;rw [hz,zero_smul] at h;exact hnon a c ha hc h.symm
      exact (S.smul_mem_iff hn).mp (h.symm ▸ S.add_mem (S.smul_mem a hp) (S.smul_mem c hq))
    · have h:(b-d) • L=a • P+(-c) • Q:=by
        apply sub_eq_zero.mp
        convert he using 1 <;> simp only [sub_smul,add_smul,neg_smul] <;> abel
      have hn:b-d≠0:=by intro hz;rw [hz,zero_smul] at h;exact hnon a (-c) ha (neg_ne_zero.mpr hc) h.symm
      exact (S.smul_mem_iff hn).mp (h.symm ▸ S.add_mem (S.smul_mem a hp) (S.smul_mem (-c) hq))
  apply confluentFourFrame_row_span X Y Z S
  intro j
  fin_cases j <;> simp only [confluentFourFrame,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.tail_cons]
  · rcases hP with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> exact S.smul_mem _ (by assumption)
  · rcases hP with ⟨_,h⟩|⟨_,h⟩ <;> rw [h] <;> exact S.smul_mem _ (by assumption)
  · rcases hQ with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> exact S.smul_mem _ (by assumption)
  · rcases hQ with ⟨_,h⟩|⟨_,h⟩ <;> rw [h] <;> exact S.smul_mem _ (by assumption)

/-- For four fixed factor slots of rank three, their relation line is
one-dimensional. Hence every proportional-slot reconstruction of
(X,Y,Z) gives the same projective matrix for that assignment. -/
theorem four_factor_same_assignment
    (p:Fin 4→V) (hp:Module.finrank F (Submodule.span F (Set.range p))=3)
    (X Y Z X' Y' Z':V) (a b:Fin 4→F) (ha:∀j,a j≠0)
    (hA:∀j,confluentFourFrame X Y Z j=a j • p j)
    (hB:∀j,confluentFourFrame X' Y' Z' j=b j • p j):
    ∃ c:F,X'=c • X∧Y'=c • Y∧Z'=c • Z := by
  let L:(Fin 4→F)→ₗ[F]V:=
    { toFun:=fun x=>∑j:Fin 4,x j • p j
      map_add':=by intro u v;simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul':=by intro c u;simp [Pi.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum] }
  have hR:L.range=Submodule.span F (Set.range p):=by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      change (∑j:Fin 4,x j • p j)∈Submodule.span F (Set.range p)
      exact Submodule.sum_mem _ (fun j _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      refine ⟨Pi.single j 1,?_⟩
      simp [L,Pi.single_apply,ite_smul]
  have hk:Module.finrank F L.ker=1:=by
    have hh:=L.finrank_range_add_finrank_ker
    rw [hR,hp,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    omega
  let A:Fin 4→F:=fun j=>confluentFourSigns F j*a j
  let B:Fin 4→F:=fun j=>confluentFourSigns F j*b j
  have hkerA:A∈L.ker:=by
    apply LinearMap.mem_ker.mpr
    change (∑j:Fin 4,(confluentFourSigns F j*a j) • p j)=0
    simp_rw [←smul_smul,←hA]
    exact confluentFourFrame_relation X Y Z
  have hkerB:B∈L.ker:=by
    apply LinearMap.mem_ker.mpr
    change (∑j:Fin 4,(confluentFourSigns F j*b j) • p j)=0
    simp_rw [←smul_smul,←hB]
    exact confluentFourFrame_relation X' Y' Z'
  have hA0:A≠0:=by intro hz;exact ha 0 (by simpa [A,confluentFourSigns] using congrFun hz 0)
  have hline:F∙A=L.ker:=by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hkerA)
    rw [finrank_span_singleton hA0,hk]
  rw [←hline] at hkerB
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hkerB
  have he:∀j,b j=c*a j:=by
    intro j
    have hh:=congrFun hc j
    change c*(confluentFourSigns F j*a j)=confluentFourSigns F j*b j at hh
    have hs:confluentFourSigns F j≠0:=by fin_cases j <;> simp [confluentFourSigns]
    apply mul_right_cancel₀ hs
    rw [mul_comm (b j),←hh]
    ring
  have hframe:∀j,confluentFourFrame X' Y' Z' j=c • confluentFourFrame X Y Z j:=by
    intro j
    rw [hA,hB,he,smul_smul]
  have hY:Y'=c • Y:=hframe 0
  have hZ:Z'=c • Z:=hframe 2
  have hXZ:X'-Z'=c • (X-Z):=hframe 1
  refine ⟨c,?_,hY,hZ⟩
  rw [smul_sub,hZ] at hXZ
  exact sub_left_inj.mp hXZ

set_option pp.fullNames true
#print axioms confluentFourFrame_relation
#print axioms confluentFourFrame_row_span
#print axioms shared_linear_factor_frame
#print axioms four_factor_same_assignment
end M3Integration
