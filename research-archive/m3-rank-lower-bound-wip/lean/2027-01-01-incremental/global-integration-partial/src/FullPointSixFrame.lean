import FullPointSixBasis

/-! A three-dimensional native test space with rank-one evaluations
on an independent three-column frame is exactly the span of the
three outer matrices formed by those images and the dual frame. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Native Module
variable {K:Type*} [Field K]

theorem dot_dual_frame (v:Fin 3→Fin 3→K) (hv:LinearIndependent K v) :
    ∃ r:Fin 3→Fin 3→K, (∀ j k,dotProduct (r j) (v k)=if j=k then 1 else 0)∧
      LinearIndependent K r := by
  have ht:Submodule.span K (Set.range v)=⊤:=Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hv,Module.finrank_fintype_fun_eq_card])
  let B:=Basis.mk hv (by rw [ht])
  have hB(j:Fin 3):B j=v j:=Basis.mk_apply _ _ _
  have hr(j:Fin 3):∃ r:Fin 3→K,dotLin r=B.coord j:=dotLin_surjective (B.coord j)
  choose r hr using hr
  have hdual(j k:Fin 3):dotProduct (r j) (v k)=if j=k then 1 else 0:=by
    calc _=dotLin (r j) (B k):=by rw [hB];rfl
         _=B.coord j (B k):=by rw [hr]
         _=_:=by
           by_cases h:j=k
           · subst k;simp [Basis.coord_apply,Basis.repr_self]
           · simp [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,h,Ne.symm h]
  refine ⟨r,hdual,?_⟩
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have hh:=congrArg (dotLin (v j)) hc
  rw [map_zero] at hh
  change dotProduct (v j) (∑ k,c k • r k)=0 at hh
  rw [dotProduct_comm,sum_dotProduct] at hh
  simp only [smul_dotProduct,hdual,smul_eq_mul,mul_ite,mul_zero] at hh
  simpa using hh

theorem matrix_eq_of_eval_frame
    (v:Fin 3→Fin 3→K) (hv:LinearIndependent K v)
    (C D:FullPointMat K) (h:∀ j,C.mulVec (v j)=D.mulVec (v j)) : C=D := by
  have ht:Submodule.span K (Set.range v)=⊤:=Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hv,Module.finrank_fintype_fun_eq_card])
  have hle:Submodule.span K (Set.range v)≤(C.mulVecLin-D.mulVecLin).ker:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    change C.mulVec (v j)-D.mulVec (v j)=0
    rw [h,sub_self]
  apply Matrix.mulVecLin_injective
  apply sub_eq_zero.mp
  apply LinearMap.ker_eq_top.mp
  exact top_unique (ht ▸ hle)

theorem native_three_outer_frame
    (E:Submodule K (FullPointMat K)) (he:Module.finrank K E=3)
    (v u:Fin 3→Fin 3→K) (hv:LinearIndependent K v) (hu:∀ j,u j≠0)
    (hEval:∀ B∈E,∀ j,B.mulVec (v j)∈K∙u j) :
    ∃ r:Fin 3→Fin 3→K,LinearIndependent K r∧
      (∀ j k,dotProduct (r j) (v k)=if j=k then 1 else 0)∧
      E=Submodule.span K (Set.range fun j=>Matrix.vecMulVec (u j) (r j)) := by
  obtain ⟨r,hr,hri⟩:=dot_dual_frame v hv
  let B:Fin 3→FullPointMat K:=fun j=>Matrix.vecMulVec (u j) (r j)
  let S:=Submodule.span K (Set.range B)
  have hB(j k:Fin 3):(B j).mulVec (v k)=if j=k then u j else 0:=by
    rw [show B j=Matrix.vecMulVec (u j) (r j) from rfl,Matrix.vecMulVec_mulVec,hr]
    by_cases h:j=k <;> simp [h]
  have hI:LinearIndependent K B:=by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have hh:=congrArg (fun M:FullPointMat K=>M.mulVec (v j)) hc
    simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,Matrix.zero_mulVec,hB,smul_ite,smul_zero] at hh
    have hz:c j • u j=0:=by simpa using hh
    exact (smul_eq_zero.mp hz).resolve_right (hu j)
  have hs:Module.finrank K S=3:=by rw [finrank_span_eq_card hI,Fintype.card_fin]
  have hES:E≤S:=by
    intro C hC
    have hh(j:Fin 3):∃ c:K,C.mulVec (v j)=c • u j:=by
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hEval C hC j)
      exact ⟨c,hc.symm⟩
    choose c hc using hh
    have heq:C=∑ j,c j • B j := by
      apply matrix_eq_of_eval_frame v hv
      intro j
      rw [hc,Matrix.sum_mulVec]
      simp only [Matrix.smul_mulVec,hB,smul_ite,smul_zero]
      simp
    rw [heq]
    exact S.sum_mem (fun j _=>S.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩))
  exact ⟨r,hri,hr,Submodule.eq_of_le_of_finrank_le hES (by change Module.finrank K S≤Module.finrank K E;omega)⟩

theorem outer_subset_rowAggregate
    (u r:Fin 3→Fin 3→K) (hu:∀ j,u j≠0) (J:Finset (Fin 3)) :
    let E:=Submodule.span K (Set.range fun j:↥J=>Matrix.vecMulVec (u j.val) (r j.val))
    Submodule.span K (Set.range fun j:↥J=>r j.val)≤rowAggregate E := by
  intro E
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord (hu j.val)
  have hB:Matrix.vecMulVec (u j.val) (r j.val)∈E:=Submodule.subset_span ⟨j,rfl⟩
  have hcol:(u j.val p) • r j.val∈rowAggregate E:=by
    apply Submodule.subset_span
    refine ⟨(Matrix.vecMulVec (u j.val) (r j.val)).transpose,⟨_,hB,rfl⟩,p,?_⟩
    funext q
    rfl
  have hh:=(rowAggregate E).smul_mem (u j.val p)⁻¹ hcol
  rwa [smul_smul,inv_mul_cancel₀ hp,one_smul] at hh

set_option pp.fullNames true
#print axioms dot_dual_frame
#print axioms matrix_eq_of_eval_frame
#print axioms native_three_outer_frame
#print axioms outer_subset_rowAggregate
end M3Integration
