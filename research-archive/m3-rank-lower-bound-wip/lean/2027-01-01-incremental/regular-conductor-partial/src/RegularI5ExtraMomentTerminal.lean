import RegularI5ExtraMomentBridge
import RegularI5OldMomentNonzero
import RegularI5OldMomentZero
/-! In the fixed R2 semisimple chart, a common quotient probe that
annihilates f forces a genuinely new linear moment. All-old lifts are
impossible: their image is one common-row line and either the zero or
nonzero case is eliminated by literal native contraction. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.semi_I5_fzero_projected_rank_le_six
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (heta:eta≠0) (hI:Fintype.card I=21)
    (a p theta:Fin 3→K) (ha:a≠0) (hp:p∉K∙unitVec 2)
    (hpa:dotProduct p a=0) (hka:dotProduct (unitVec 2) a=0)
    (htheta:theta∉K∙eta) (hf0:dotProduct c.f theta=0) (hg0:dotProduct c.g theta≠0)
    (G:Finset I) (hG:G.card=16) (hB:Function.Injective (partialBetaLin T G))
    (wf wg:partialSecondConductor T eta G) (R:RegularCommonRowRelation T eta G hB wf wg c.f)
    (hf:(PartialRep T eta G hB (unitVec 2) wf).val=Matrix.vecMulVec (unitVec 2) c.f)
    (hg:(PartialRep T eta G hB (unitVec 2) wg).val=Matrix.vecMulVec (unitVec 2) c.g)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (hzero:∀ w:partialSecondConductor T eta G,∀ i∉G,T.beta (PartialRep T eta G hB (unitVec 2) w).val i=0)
    (hU:∀ i∉G,Matrix.vecMul (unitVec 2) (T.U i)=0)
    (hA:∀ i∉G,T.alpha (Matrix.vecMulVec theta p) i=0)
    (e f:I) (he:e∉G) (he':f∉G) (hRowE:Matrix.vecMul p (T.U e)≠0)
    (hRowInd:Matrix.vecMul p (T.U f)∉K∙Matrix.vecMul p (T.U e))
    (hm:∀ i∈G,T.maskLin eta (unitVec 2) i≠0)
    (hm0:∀ i∉G,T.maskLin eta (unitVec 2) i=0)
    (hM:Function.Injective ((supportRestrict G).comp (T.maskLin eta)))
    (hcap:EvalPointCapacity T eta) (hplane:EvalPlaneCapacity T eta)
    (hdir:MMRank.MatrixDirectionGeneric T.U eta)
    (hGen:FixedI5MomentGeneric T eta a (unitVec 2) Gᶜ):
    Module.finrank K ((partialSecondSpanMap T eta G).range.map (responseDropPair semiAxes wf wg))≤6:=by
  let k:=unitVec (K:=K) 2
  have hk:k≠0:=unitVec_nonzero 2
  have ht:theta≠0:=fun he=>htheta (he ▸ Submodule.zero_mem _)
  have hAll:=fixed_I5_ann_alpha_zero T G a k p theta ha hk hp hka hpa hU hA
  have hAnn(w:(dotLin a).ker)(i:I)(hi:i∉G):T.alpha (Matrix.vecMulVec theta w.val) i=0:=
    hAll w.val (by rw [dotProduct_comm];exact w.property) i hi
  rcases c.semi_I5_extra_moment_case a p theta ha hp hpa hka hf0 hg0 G hG hB wf wg R hf hg hframe hzero hU hA hm hM with
    ⟨L,hL,hJ,hBank⟩|hRank
  · have hLine:=old_moment_lift_image_common_line h eta a k theta R.u R.v heta ha hk htheta R.hu R.hv G hm hm0 hcap hAnn L hL hJ hBank
    by_cases hL0:L=0
    · exfalso
      have hOld(w:(dotLin a).ker)(i:G):T.maskLin eta R.u i.val*T.alpha (Matrix.vecMulVec theta w.val) i.val=0:=by
        have hh:=hL w i
        rw [hL0,LinearMap.zero_apply,map_zero,Pi.zero_apply,mul_zero] at hh
        exact hh
      exact old_moment_zero_lift_impossible h eta a k theta R.u R.v c.g ha hk R.hu R.hv hg0 G hB wf wg
        (common_row_word_relation_at T eta G hB wf wg c.f R) hg hAnn hOld hdir
    · exfalso
      have hK:=fixed_I5_inner_kernel_line T G a k p theta ha hk hp hka hpa ht hU hA e f he he' hRowE hRowInd
      exact old_moment_nonzero_line_impossible h hI eta a k theta R.u ha hk R.hu ht G hG hm hU hAnn L hL hLine hL0 hK hGen hplane
  · exact hRank

#print axioms RegularResponseRows.semi_I5_fzero_projected_rank_le_six
end M3Atoms
