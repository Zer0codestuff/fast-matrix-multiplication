import RegularI5ExtraMoment
import RegularI5ProjectionLoss
import RegularQ5CommonZero
/-! Exact common-zero station-annihilator bank when the independent
extra-row common probe annihilates f and both extra moments are old;
otherwise the projected response bank has rank at most six. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.semi_I5_extra_moment_case
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (a p theta:Fin 3→K) (ha:a≠0) (hp:p∉K∙unitVec 2)
    (hpa:dotProduct p a=0) (hka:dotProduct (unitVec 2) a=0)
    (hf0:dotProduct c.f theta=0) (hg0:dotProduct c.g theta≠0)
    (G:Finset I) (hG:G.card=16) (hB:Function.Injective (partialBetaLin T G))
    (wf wg:partialSecondConductor T eta G) (R:RegularCommonRowRelation T eta G hB wf wg c.f)
    (hf:(PartialRep T eta G hB (unitVec 2) wf).val=Matrix.vecMulVec (unitVec 2) c.f)
    (hg:(PartialRep T eta G hB (unitVec 2) wg).val=Matrix.vecMulVec (unitVec 2) c.g)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (hzero:∀ w:partialSecondConductor T eta G,∀ i∉G,T.beta (PartialRep T eta G hB (unitVec 2) w).val i=0)
    (hU:∀ i∉G,Matrix.vecMul (unitVec 2) (T.U i)=0)
    (hA:∀ i∉G,T.alpha (Matrix.vecMulVec theta p) i=0)
    (hm:∀ i∈G,T.maskLin eta (unitVec 2) i≠0)
    (hM:Function.Injective ((supportRestrict G).comp (T.maskLin eta))):
    (∃ L:(dotLin a).ker→ₗ[K](Fin 3→K),
        (∀ v:(dotLin a).ker,∀ i:G,T.maskLin eta R.u i.val*T.alpha (Matrix.vecMulVec theta v.val) i.val=
          T.maskLin eta (unitVec 2) i.val*T.maskLin eta (L v) i.val)∧
        (commonZeroLabels T eta G R.u R.v).Nonempty∧
        (∀ v:(dotLin a).ker,Matrix.vecMulVec (unitVec 2) v.val∈labelSpan (K:=K) T.W (commonZeroLabels T eta G R.u R.v)))∨
      Module.finrank K ((partialSecondSpanMap T eta G).range.map (responseDropPair semiAxes wf wg))≤6:=by
  let k:=unitVec (K:=K) 2
  have hAll:=fixed_I5_ann_alpha_zero T G a k p theta ha (unitVec_nonzero 2) hp hka hpa hU hA
  have hE:=exact_extra_moment_mem_of_ann h eta a k theta c.f G hB wf wg R hframe hf0 hAll
  rcases extra_moment_lift_or_rank_twelve h eta a k theta R.u G hG hB hzero hm hM hE with ⟨L,hL⟩|hRank
  · left
    let t:Fin 3→K:=(dotProduct c.g theta)⁻¹•k
    have ht:(PartialRep T eta G hB t wg).val.mulVec theta=k:=by
      change ((PartialRepInU T eta G hB wg t).val).mulVec theta=k
      unfold t
      rw [map_smul]
      change ((dotProduct c.g theta)⁻¹•(PartialRep T eta G hB k wg).val).mulVec theta=k
      rw [Matrix.smul_mulVec,hg,Matrix.vecMulVec_mulVec,op_smul_eq_smul,smul_smul,inv_mul_cancel₀ hg0,one_smul]
    have hAnn(v:(dotLin a).ker)(i:I)(hi:i∉G):T.alpha (Matrix.vecMulVec theta v.val) i=0:=
      hAll v.val (by rw [dotProduct_comm];exact v.property) i hi
    have hBank:=q5_common_zero_nonempty_and_bank h eta a k theta c.f ha (unitVec_nonzero 2) G hB wf wg R L hL hm hzero hAnn t ht
    exact ⟨L,hL,hBank.1,hBank.2⟩
  · right
    have hdim:=c.projected_bank_loss_exact_six G hB semiAxes 2
      (by intro j;fin_cases j;exact Or.inr ⟨0,rfl⟩;exact Or.inr ⟨1,rfl⟩;exact Or.inl rfl)
      (by intro j;fin_cases j <;>decide) wf wg hf hg hframe hzero
    omega

#print axioms RegularResponseRows.semi_I5_extra_moment_case
end M3Atoms
