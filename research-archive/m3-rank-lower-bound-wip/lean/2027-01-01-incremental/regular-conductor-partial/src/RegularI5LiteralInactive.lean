import RegularI5ProjectedBank
import RegularJActualRelation
/-! At projected bank rank six, at most one literal responder can
vanish. The retained physical alpha bank has dimension nine and
its intersection with the inactive coordinate space is zero by
native multiplication with arbitrary B=k⊗s. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

noncomputable def inactiveLiteralLabels (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G:Finset I) (k:Fin 3→K):Finset I:=by
  classical
  exact G.filter (fun i=>(T.V i).mulVec k=0)

theorem literal_alpha_supported_inactive_zero
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G J:Finset I) (k:Fin 3→K) (hk:k≠0)
    (hV:∀ i∉G,(T.V i).mulVec k=0) (hJ:∀ i∈J,(T.V i).mulVec k=0)
    (A:Matrix (Fin 3) (Fin 3) K) (hA:∀ i∈G,i∉J→T.alpha A i=0):A=0:=by
  have hz(r:Fin 3→K):Matrix.vecMul r A=0:=by
    have hh:=literal_alpha_native_outer h G k r hV A
    have hsum:(∑ i:G,(T.alpha A i.val*dotProduct r ((T.V i.val).mulVec k))•T.W i.val)=0:=by
      apply Finset.sum_eq_zero
      intro i hi
      by_cases hI:i.val∈J
      · rw [hJ i.val hI,dotProduct_zero,mul_zero,zero_smul]
      · rw [hA i.val i.property hI,zero_mul,zero_smul]
    rw [hsum] at hh
    apply outer_left_injective k hk
    rw [Matrix.vecMulVec_zero]
    exact hh.symm
  ext p q
  have hh:=congrFun (hz (unitVec p)) q
  simpa [unitVec,Matrix.vecMul,dotProduct_single_one] using hh

theorem I5_literal_inactive_budget
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G:Finset I) (hG:G.card=16) (k:Fin 3→K) (hk:k≠0) (axes:Fin 2→Fin 3)
    (haxes:∀ j,k (axes j)=0) (hV:∀ i∉G,(T.V i).mulVec k=0)
    (hD:6≤Module.finrank K (literalDMap T G axes k).range):
    Module.finrank K (literalDMap T G axes k).range+(inactiveLiteralLabels T G k).card≤7:=by
  classical
  let J:=inactiveLiteralLabels T G k
  let A:=retainedAlphaLin T G
  let D:=literalDMap T G axes k
  let E:=extendJToG (K:=K) G J
  have hJG:J⊆G:=by change inactiveLiteralLabels T G k⊆G;unfold inactiveLiteralLabels;exact Finset.filter_subset _ _
  have hJ(i:I)(hi:i∈J):(T.V i).mulVec k=0:=(Finset.mem_filter.mp hi).2
  have hAr:Module.finrank K A.range=9:=by
    rw [LinearMap.finrank_range_of_inj (retainedAlpha_injective_of_omitted_V_kernel h G k hk hV),Module.finrank_matrix,Fintype.card_fin,Module.finrank_self]
  have hEr:Module.finrank K E.range=J.card:=by
    rw [LinearMap.finrank_range_of_inj (extendJToG_injective G J hJG),Module.finrank_fintype_fun_eq_card,Fintype.card_coe]
  have hER:E.range≤D.ker:=by
    rintro _ ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (∑ i:G,(E x i)•Matrix.vecMulVec (dropResponseRows axes (T.W i.val)) ((T.V i.val).mulVec k))=0
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hz:i.val∈J
    · rw [hJ i.val hz,Matrix.vecMulVec_zero,smul_zero]
    · rw [show E x i=0 by simp [E,extendJToG,hz],zero_smul]
  have hArD:A.range≤D.ker:=retained_alpha_literalD_kernel h G axes k haxes hV
  have hDis:Disjoint A.range E.range:=by
    apply Submodule.disjoint_def.mpr
    intro w hwA hwE
    obtain ⟨C,hC⟩:=hwA
    obtain ⟨x,hx⟩:=hwE
    have hC0:C=0:=by
      apply literal_alpha_supported_inactive_zero h G J k hk hV hJ
      intro i hi hn
      have hh:=congrFun (hC.trans hx.symm) (⟨i,hi⟩:G)
      change T.alpha C i=E x ⟨i,hi⟩ at hh
      simpa [E,extendJToG,hn] using hh
    rw [←hC,hC0,map_zero]
  have hsup:=Submodule.finrank_sup_add_finrank_inf_eq A.range E.range
  rw [hDis.eq_bot,finrank_bot,add_zero,hAr,hEr] at hsup
  have hm:=Submodule.finrank_mono (sup_le hArD hER)
  have hr:=D.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,hG] at hr
  change Module.finrank K D.range+J.card≤7
  omega

#print axioms literal_alpha_supported_inactive_zero
#print axioms I5_literal_inactive_budget
end M3Atoms
