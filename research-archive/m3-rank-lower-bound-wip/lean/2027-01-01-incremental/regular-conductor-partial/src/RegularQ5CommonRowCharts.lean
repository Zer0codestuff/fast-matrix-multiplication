import RegularQ5CommonRowRelation
/-! Physical chart forms of the q5 common-row relation. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.semi_common_row_relation
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta}
    (c : RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (heta:eta≠0) (he:Module.finrank K (T.conductorE eta)=4) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (a:Fin 3→K) (ha2:a 2=0) (hc:PartialCompatModulo h eta G hB a)
    (wf:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec 2) wf).val=Matrix.vecMulVec (unitVec 2) c.f)
    (hinj:∀ w:partialSecondConductor T eta G,w≠0→Function.Injective (PartialRepInU T eta G hB w))
    (hq:Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G))=5) :
    ∃ R:RegularCommonRowRelation T eta G hB wf (restrictedSecondWord T eta G z) c.f,R.u 2=0∧R.v 2=0:=by
  let wg:=restrictedSecondWord T eta G z
  have hg:=c.semi_original_special_point G hB
  obtain ⟨hf0,hg0,hfg,hgf⟩:=c.partial_words_nonprop G hB (unitVec 2) (unitVec_nonzero 2) wf wg hf hg
  obtain ⟨uv,huv,hRel⟩:=partial_two_word_nonzero_relation T eta G hB wf wg (by rw [partialResponseSpace_finrank,hq])
  obtain ⟨hu,hv⟩:=partial_two_word_inputs_nonprop T eta G hB wf wg hf0 hg0 hfg hinj uv huv hRel
  have hform(u:Fin 3→K):(PartialRep T eta G hB u wg).val=Matrix.vecMulVec (regularSemiPlane.mulVec u) c.f+Matrix.vecMulVec (rankOneDiagonalUnit.mulVec u) c.g:=by
    change (PartialRep T eta G hB u ⟨supportRestrict G z.val,partialSecondConductor_restrict T eta G z⟩).val=_
    rw [partialRep_restrict_original_word,c.hform]
    exact h
  have hrow(u:Fin 3→K):Matrix.vecMul (unitVec 2) (PartialRep T eta G hB u wg).val=u 2•c.g:=by
    rw [hform,Matrix.vecMul_add,Matrix.vecMul_vecMulVec,Matrix.vecMul_vecMulVec]
    rw [show dotProduct (unitVec 2) (regularSemiPlane.mulVec u)=0 by simp [unitVec,dotProduct_single_one,regularSemiPlane_mulVec_two],rankOneDiagonalUnit_mulVec]
    simp [unitVec,dotProduct_smul,dotProduct_single_one]
  have hh:=congrArg (Matrix.vecMul (unitVec (K:=K) 2)) hRel
  rw [c.semi_partial_rowtwo heta he G hB a ha2 hc wf hf uv.1,hrow] at hh
  have h0:=congrArg (fun r:Fin 3→K=>dotProduct r c.theta0) hh
  have h1:=congrArg (fun r:Fin 3→K=>dotProduct r c.theta1) hh
  simp [smul_dotProduct,c.hf0,c.hf1,c.hg0,c.hg1] at h0 h1
  have hF(u:Fin 3→K)(hu:u 2=0):(PartialRep T eta G hB u wg).val=Matrix.vecMulVec u c.f:=by
    rw [hform,regularSemiPlane_mulVec_of_two_zero u hu,rankOneDiagonalUnit_mulVec,hu,zero_smul,Matrix.zero_vecMulVec,add_zero]
  exact ⟨⟨uv.1,uv.2,hu,hv,hRel,hF _ h0,hF _ h1.symm⟩,h0,h1.symm⟩

theorem RegularResponseRows.jordan_common_row_relation
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta}
    (c : RegularResponseRows h eta z 1 rankOneJordanUnit)
    (heta:eta≠0) (he:Module.finrank K (T.conductorE eta)=4) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (a:Fin 3→K) (ha0:a 0=0) (ha2:a 2≠0) (hc:PartialCompatModulo h eta G hB a)
    (wg:partialSecondConductor T eta G)
    (hg:(PartialRep T eta G hB (unitVec 0) wg).val=Matrix.vecMulVec (unitVec 0) c.g)
    (hinj:∀ w:partialSecondConductor T eta G,w≠0→Function.Injective (PartialRepInU T eta G hB w))
    (hq:Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G))=5) :
    ∃ R:RegularCommonRowRelation T eta G hB wg (restrictedSecondWord T eta G z) c.f,R.u 1=0∧R.v 1=0:=by
  let wf:=restrictedSecondWord T eta G z
  have hf:=c.jordan_original_special_point G hB
  obtain ⟨hf0,hg0,hfg,hgf⟩:=c.partial_words_nonprop G hB (unitVec 0) (unitVec_nonzero 0) wf wg hf hg
  obtain ⟨uv,huv,hRel⟩:=partial_two_word_nonzero_relation T eta G hB wg wf (by rw [partialResponseSpace_finrank,hq])
  obtain ⟨hu,hv⟩:=partial_two_word_inputs_nonprop T eta G hB wg wf hg0 hf0 hgf hinj uv huv hRel
  have hform(u:Fin 3→K):(PartialRep T eta G hB u wf).val=Matrix.vecMulVec u c.f+Matrix.vecMulVec (rankOneJordanUnit.mulVec u) c.g:=by
    change (PartialRep T eta G hB u ⟨supportRestrict G z.val,partialSecondConductor_restrict T eta G z⟩).val=_
    rw [partialRep_restrict_original_word,c.hform,Matrix.one_mulVec]
    exact h
  have hN(u:Fin 3→K):(rankOneJordanUnit (K:=K)).mulVec u=u 1•unitVec 0:=by
    simp [rankOneJordanUnit,Matrix.vecMulVec_mulVec,unitVec,dotProduct_single_one,op_smul_eq_smul]
  have hrow(u:Fin 3→K):Matrix.vecMul (unitVec 1) (PartialRep T eta G hB u wf).val=u 1•c.f:=by
    rw [hform,Matrix.vecMul_add,Matrix.vecMul_vecMulVec,Matrix.vecMul_vecMulVec,hN]
    simp [unitVec,dotProduct_smul,dotProduct_single_one]
  have hh:=congrArg (Matrix.vecMul (unitVec (K:=K) 1)) hRel
  rw [c.jordan_partial_rowone heta he G hB a ha0 ha2 hc wg hg uv.1,hrow] at hh
  have h0:=congrArg (fun r:Fin 3→K=>dotProduct r c.theta0) hh
  have h1:=congrArg (fun r:Fin 3→K=>dotProduct r c.theta1) hh
  simp [smul_dotProduct,c.hf0,c.hf1,c.hg0,c.hg1] at h0 h1
  have hF(u:Fin 3→K)(hu:u 1=0):(PartialRep T eta G hB u wf).val=Matrix.vecMulVec u c.f:=by
    rw [hform,hN,hu,zero_smul,Matrix.zero_vecMulVec,add_zero]
  exact ⟨⟨uv.1,uv.2,hu,hv,hRel,hF _ h1,hF _ h0.symm⟩,h1,h0.symm⟩

#print axioms RegularResponseRows.semi_common_row_relation
#print axioms RegularResponseRows.jordan_common_row_relation
end M3Atoms
