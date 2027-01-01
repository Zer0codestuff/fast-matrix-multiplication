import RegularSelectedFrame
/-! Product/response rank equality in the full selected frame,
requiring just special-pair reciprocity, not full compatibility
modulo an old station. Valid for all regular I5–8 omitted sets. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.semi_selected_l_eq_q
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (heta:eta≠0) (he:Module.finrank K (T.conductorE eta)=4)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (w:partialSecondConductor T eta G)
    (hpoint:(PartialRep T eta G hB (unitVec 2) w).val=Matrix.vecMulVec (unitVec 2) c.f)
    (hmask:∀ i∉G,T.maskLin eta (unitVec 2) i=0)
    (hzero:∀ i∉G,T.beta (PartialRep T eta G hB (unitVec 2) w).val i=0)
    (hs:∀ w':partialSecondConductor T eta G,∃ x y:K,w'=x•restrictedSecondWord T eta G z+y•w):
    Module.finrank K (partialSecondResponseSpace T eta G hB)=
      Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G)):=by
  let w0:=restrictedSecondWord T eta G z
  let C:=partialProbeMap T eta G hB w c.theta0
  let D:=partialProbeMap T eta G hB w c.theta1
  let Q:=Matrix.mulVecLin (rankOneDiagonalUnit (K:=K))
  have hl:=c.partial_response_transposed_span heta G hB w0 w hs
  have hq:=c.partialResponse_span_two heta G hB w0 w hs
  obtain ⟨h0,h1⟩:=c.restricted_original_probe_eq G hB
  change partialProbeMap T eta G hB w0 c.theta0=_ at h0
  change partialProbeMap T eta G hB w0 c.theta1=_ at h1
  rw [h0,h1] at hl hq
  have hsemi:(regularSemiPlane (K:=K)).mulVecLin=1-Q:=by
    apply LinearMap.ext
    intro u
    change regularSemiPlane.mulVec u=u-rankOneDiagonalUnit.mulVec u
    simp [regularSemiPlane,Matrix.sub_mulVec]
  rw [hsemi] at hl hq
  change Module.finrank K (partialSecondResponseSpace T eta G hB)=Module.finrank K (pairBlock (1-Q) Q C D).range at hl
  change Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G))=
    Module.finrank K (pairBlock (1-Q) C Q D).range at hq
  have hr:=pairBlock_semisimple_rank_eq Q C D
    (by intro u;change rankOneDiagonalUnit.mulVec (rankOneDiagonalUnit.mulVec u)=rankOneDiagonalUnit.mulVec u
        rw [rankOneDiagonalUnit_mulVec,rankOneDiagonalUnit_mulVec];simp [unitVec])
    (by intro u
        change rankOneDiagonalUnit.mulVec ((PartialRep T eta G hB u w).val.mulVec c.theta0)=rankOneDiagonalUnit.mulVec u
        rw [rankOneDiagonalUnit_mulVec,rankOneDiagonalUnit_mulVec]
        congr 1
        have hh:=congrArg (fun r:Fin 3→K=>dotProduct r c.theta0) (c.semi_special_compat_rowtwo heta he G hB w c.f hpoint hmask hzero u)
        rw [←Matrix.dotProduct_mulVec,smul_dotProduct,c.hf0,smul_eq_mul,mul_one] at hh
        simpa [unitVec,dotProduct_single_one] using hh)
    (by intro u
        change rankOneDiagonalUnit.mulVec ((PartialRep T eta G hB u w).val.mulVec c.theta1)=0
        have hh:=congrArg (fun r:Fin 3→K=>dotProduct r c.theta1) (c.semi_special_compat_rowtwo heta he G hB w c.f hpoint hmask hzero u)
        rw [←Matrix.dotProduct_mulVec,smul_dotProduct,c.hf1,smul_eq_mul,mul_zero] at hh
        have hz:((PartialRep T eta G hB u w).val.mulVec c.theta1) 2=0:=by simpa [unitVec,dotProduct_single_one] using hh
        rw [rankOneDiagonalUnit_mulVec,hz,zero_smul])
  exact hl.trans (hr.symm.trans hq.symm)

theorem RegularResponseRows.jordan_selected_l_eq_q
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z 1 rankOneJordanUnit)
    (heta:eta≠0) (he:Module.finrank K (T.conductorE eta)=4)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (w:partialSecondConductor T eta G)
    (hpoint:(PartialRep T eta G hB (unitVec 0) w).val=Matrix.vecMulVec (unitVec 0) c.g)
    (hmask:∀ i∉G,T.maskLin eta (unitVec 0) i=0)
    (hzero:∀ i∉G,T.beta (PartialRep T eta G hB (unitVec 0) w).val i=0)
    (hs:∀ w':partialSecondConductor T eta G,∃ x y:K,w'=x•restrictedSecondWord T eta G z+y•w):
    Module.finrank K (partialSecondResponseSpace T eta G hB)=
      Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G)):=by
  let w0:=restrictedSecondWord T eta G z
  let C:=partialProbeMap T eta G hB w c.theta0
  let D:=partialProbeMap T eta G hB w c.theta1
  let N:=Matrix.mulVecLin (rankOneJordanUnit (K:=K))
  have hl:=c.partial_response_transposed_span heta G hB w0 w hs
  have hq:=c.partialResponse_span_two heta G hB w0 w hs
  obtain ⟨h0,h1⟩:=c.restricted_original_probe_eq G hB
  change partialProbeMap T eta G hB w0 c.theta0=_ at h0
  change partialProbeMap T eta G hB w0 c.theta1=_ at h1
  rw [h0,h1] at hl hq
  have hone:(1:Matrix (Fin 3) (Fin 3) K).mulVecLin=1:=by apply LinearMap.ext;intro u;exact Matrix.one_mulVec u
  rw [hone] at hl hq
  change Module.finrank K (partialSecondResponseSpace T eta G hB)=Module.finrank K (pairBlock 1 N C D).range at hl
  change Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G))=
    Module.finrank K (pairBlock 1 C N D).range at hq
  have hr:=pairBlock_jordan_rank_eq N C D (by
    intro u
    have hrow:(C u) 1=0:=by
      have hh:=congrArg (fun r:Fin 3→K=>dotProduct r c.theta0) (c.jordan_special_compat_rowone heta he G hB w c.g hpoint hmask hzero u)
      rw [←Matrix.dotProduct_mulVec,smul_dotProduct,c.hg0,smul_eq_mul,mul_zero] at hh
      simpa [C,partialProbeMap_apply,unitVec,dotProduct_single_one] using hh
    have hC:C (unitVec 0)=0:=by rw [partialProbeMap_apply,hpoint,Matrix.vecMulVec_mulVec,c.hg0,op_smul_eq_smul,zero_smul]
    change rankOneJordanUnit.mulVec (C u)=C (rankOneJordanUnit.mulVec u)
    have hN(v:Fin 3→K):rankOneJordanUnit.mulVec v=v 1•unitVec 0:=by simp [rankOneJordanUnit,Matrix.vecMulVec_mulVec,unitVec,dotProduct_single_one,op_smul_eq_smul]
    rw [hN,hN,hrow,zero_smul,map_smul,hC,smul_zero])
  exact hl.trans (hr.symm.trans hq.symm)

#print axioms RegularResponseRows.semi_selected_l_eq_q
#print axioms RegularResponseRows.jordan_selected_l_eq_q
end M3Atoms
