import RegularQ5CommonRowCharts
/-! Elementary two-dimensional relation plane and annihilator. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem pair_span_finrank_two (u v:Fin 3→K) (hu:u≠0) (hv:v∉K∙u) :
    Module.finrank K ↥((K∙u)⊔(K∙v))=2:=by
  have hLI:LinearIndependent K ![u,v]:=by rw [LinearIndependent.pair_iff' hu];intro t ht;exact hv (Submodule.mem_span_singleton.mpr ⟨t,ht⟩)
  have he:Submodule.span K (Set.range ![u,v])=(K∙u)⊔(K∙v):=by rw [←Submodule.span_union];congr 1;ext x;simp
  rw [←he,finrank_span_eq_card hLI,Fintype.card_fin]

theorem pair_span_eq_ann (u v x:Fin 3→K) (hu:u≠0) (hv:v∉K∙u) (hx:x≠0)
    (hux:dotProduct u x=0) (hvx:dotProduct v x=0): (K∙u)⊔(K∙v)=(dotLin x).ker:=by
  apply Submodule.eq_of_le_of_finrank_le
  · apply sup_le <;> apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    · change dotProduct x u=0;rwa [dotProduct_comm]
    · change dotProduct x v=0;rwa [dotProduct_comm]
  · rw [dotLin_kernel_finrank_two x hx,pair_span_finrank_two u v hu hv]

theorem nonzero_input_into_relation_plane (a u v:Fin 3→K) (ha:a≠0) (hu:u≠0) (hv:v∉K∙u)
    (L:(dotLin a).ker→ₗ[K](Fin 3→K)) :
    ∃ x:(dotLin a).ker,x≠0∧L x∈(K∙u)⊔(K∙v):=by
  let H:Submodule K (Fin 3→K):=(K∙u)⊔(K∙v)
  have hd:=laneAnnihilator_finrank H
  rw [Fintype.card_fin] at hd
  have hH:Module.finrank K H=2:=pair_span_finrank_two u v hu hv
  have hnon:laneAnnihilator H≠⊥:=by intro he;rw [he,finrank_bot,hH] at hd;omega
  obtain ⟨s,hs,hs0⟩:=(Submodule.ne_bot_iff _).mp hnon
  have H_eq:H=(dotLin s).ker:=by
    apply Submodule.eq_of_le_of_finrank_le (fun w hw=>(Submodule.mem_dualAnnihilator (dotLin s)).mp hs w hw)
    rw [dotLin_kernel_finrank_two s hs0,hH]
  let F:=(dotLin s).comp L
  have hF:Module.finrank K F.range≤1:=by simpa using Submodule.finrank_le F.range
  have hdim:=F.finrank_range_add_finrank_ker
  rw [dotLin_kernel_finrank_two a ha] at hdim
  have hne:F.ker≠⊥:=by intro he;rw [he,finrank_bot] at hdim;omega
  obtain ⟨x,hx,hx0⟩:=(Submodule.ne_bot_iff _).mp hne
  refine ⟨x,hx0,?_⟩
  change L x∈H
  rw [H_eq]
  exact hx

theorem outer_row_vec_ne_zero (a v:Fin 3→K) (ha:a≠0) (hv:v≠0):Matrix.vecMulVec a v≠0:=by
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord ha
  obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord hv
  intro he
  exact mul_ne_zero hp hq (congrFun (congrFun he p) q)

#print axioms nonzero_input_into_relation_plane
#print axioms pair_span_eq_ann
end M3Atoms
