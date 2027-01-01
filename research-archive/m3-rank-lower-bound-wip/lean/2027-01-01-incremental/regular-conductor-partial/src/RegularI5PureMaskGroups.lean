import RegularI5HalfD6
import RegularI5ZeroMomentSpecial
/-! Exact pure right-group masks in the selected two-word frame.
The true word vanishes on the whole group including inactive
labels. The common-row relation forces the first input evaluation
zero on every nonzero-v group member, and any other first-input
zero label must lie in this group, in the inactive set, or in the
single common-zero evalpoint. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.semi_pure_group_word_masks
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G)) (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec 2) wf).val=Matrix.vecMulVec (unitVec 2) c.f)
    (hg:(PartialRep T eta G hB (unitVec 2) wg).val=Matrix.vecMulVec (unitVec 2) c.g)
    (R:RegularCommonRowRelation T eta G hB wf wg c.f)
    (v:Fin 3→K) (hF:dotProduct c.f v≠0) (hG:dotProduct c.g v=0)
    (hm:∀ i∈G,T.maskLin eta (unitVec 2) i≠0):
    (∀ i∈semiRightGroup T G v,T.maskLin eta R.u i=0) ∧
    (∀ i∈G,(T.V i).mulVec (unitVec 2)∈K∙v→
      T.beta (Matrix.vecMulVec R.u c.f) i=0∧T.beta (Matrix.vecMulVec R.v c.f) i=0):=by
  classical
  let k:=unitVec (K:=K) 2
  have hWord0(i:G)(hi:(T.V i.val).mulVec k∈K∙v):wg.val i=0:=by
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hi
    have hh:=partialRep_beta T eta G hB k wg i
    rw [hg,beta_outer_column_eval,←ht,dotProduct_smul,hG,smul_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (hm i.val i.property)
  have hWordNZ(i:G)(hi:(T.V i.val).mulVec k∈K∙v)(hn:(T.V i.val).mulVec k≠0):wf.val i≠0:=by
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hi
    have ht0:t≠0:=fun he=>hn (by rw [←ht,he,zero_smul])
    intro hz
    have hh:=partialRep_beta T eta G hB k wf i
    rw [hf,beta_outer_column_eval,←ht,dotProduct_smul,hz,mul_zero,smul_eq_mul] at hh
    exact mul_ne_zero ht0 hF hh
  constructor
  · intro i hi
    have hh:=(mem_semiRightGroup T G v i).mp hi
    let j:G:=⟨i,hh.1⟩
    have hRel:=common_row_word_relation_at T eta G hB wf wg c.f R j
    rw [hWord0 j hh.2.2,mul_zero] at hRel
    exact (mul_eq_zero.mp hRel).resolve_right (hWordNZ j hh.2.2 hh.2.1)
  · intro i hi hDir
    let j:G:=⟨i,hi⟩
    have hZ:=hWord0 j hDir
    constructor
    · rw [←R.hU,partialRep_beta T eta G hB R.u wg j,hZ,mul_zero]
    · rw [←R.hV,partialRep_beta T eta G hB R.v wg j,hZ,mul_zero]

noncomputable def regularMaskZeroSet (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I) (u:Fin 3→K):Finset I:=by
  classical
  exact G.filter (fun i=>T.maskLin eta u i=0)

theorem RegularResponseRows.semi_fzero_zero_set_covered
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit) (heta:eta≠0)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G)) (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec 2) wf).val=Matrix.vecMulVec (unitVec 2) c.f)
    (hg:(PartialRep T eta G hB (unitVec 2) wg).val=Matrix.vecMulVec (unitVec 2) c.g)
    (R:RegularCommonRowRelation T eta G hB wf wg c.f)
    (i0:I) (hF:dotProduct c.f ((T.V i0).mulVec (unitVec 2))≠0)
    (hG:dotProduct c.g ((T.V i0).mulVec (unitVec 2))=0)
    (hm:∀ i∈G,T.maskLin eta (unitVec 2) i≠0)
    (a:Fin 3→K) (hGen:FixedResponderMomentGeneric T eta a (unitVec 2)):
    regularMaskZeroSet T eta G R.u⊆
      (semiRightGroup T G ((T.V i0).mulVec (unitVec 2))∪inactiveLiteralLabels T G (unitVec 2))∪commonZeroLabels T eta G R.u R.v:=by
  classical
  let k:=unitVec (K:=K) 2
  let v:=(T.V i0).mulVec k
  intro i hi
  change i∈G.filter (fun i=>T.maskLin eta R.u i=0) at hi
  have hI:i∈G:=(Finset.mem_filter.mp hi).1
  have hU:T.maskLin eta R.u i=0:=(Finset.mem_filter.mp hi).2
  by_cases hz:(T.V i).mulVec k=0
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI,hz⟩))
  by_cases hV:T.maskLin eta R.v i=0
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI,hU,hV⟩)
  let j:G:=⟨i,hI⟩
  have hRel:=common_row_word_relation_at T eta G hB wf wg c.f R j
  rw [hU,zero_mul] at hRel
  have hwg:wg.val j=0:=(mul_eq_zero.mp hRel.symm).resolve_left hV
  have hh:=partialRep_beta T eta G hB k wg j
  rw [hg,beta_outer_column_eval,hwg,mul_zero] at hh
  have hp:c.project ((T.V i).mulVec k)∈K∙c.project v:=by
    refine Submodule.mem_span_singleton.mpr ⟨dotProduct c.f ((T.V i).mulVec k)/dotProduct c.f v,?_⟩
    funext l
    fin_cases l
    · change _*dotProduct c.f v=dotProduct c.f ((T.V i).mulVec k)
      have hv:dotProduct c.f v≠0:=hF
      exact div_mul_cancel₀ _ hv
    · change _*dotProduct c.g v=dotProduct c.g ((T.V i).mulVec k)
      rw [hG,mul_zero,hh]
  have hLit:=c.projective_lift_of_avoidance heta _ _ (hGen.1 i i0) hp
  exact Finset.mem_union_left _ (Finset.mem_union_left _ ((mem_semiRightGroup T G v i).mpr ⟨hI,hz,hLit⟩))

#print axioms RegularResponseRows.semi_pure_group_word_masks
#print axioms RegularResponseRows.semi_fzero_zero_set_covered
end M3Atoms
