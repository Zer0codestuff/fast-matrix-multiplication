import RegularGeneralMomentCancellation
import RegularI4GeneralProjection
import RegularQ5JordanNoZero
/-! Corrected linear tests give the same common-zero conclusion at
fixed and moving I4. The proof uses no projective root or derivative. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem I4_extra_ann_probe
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a s:Fin 3→K) (ha:a≠0) (hs:s≠0) (G:Finset I) (hG:Gᶜ.card=4)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ) (hcap:EvalPointCapacity T eta):
    ∃ e:I, e∉activeSlice T (Matrix.vecMulVec a s)∧e∉G∧
      (∀ i∉G,i≠e→i∈activeSlice T (Matrix.vecMulVec a s))∧
      ∃ p:Fin 3→K,dotProduct p a=0∧dotProduct p ((T.U e).mulVec eta)≠0:=by
  obtain ⟨e,he0,heG,hcover,hExtra⟩:=I4_unique_extra_outside_station h eta a s ha hs G hG h3 hsub hcap
  have hx:(T.U e).mulVec eta∉K∙a:=by
    intro hx
    have hh:=hcap a ha (insert e (activeSlice T (Matrix.vecMulVec a s))) (fun i hi=>by
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact hx
      · exact station_eval_point_membership h eta a s ha hs h3 i hi)
    rw [Finset.card_insert_of_notMem he0,h3] at hh
    omega
  obtain ⟨p,q,hp,hqp,hpa,hqa,hpx,hqx⟩:=independent_ann_rows_nonzero_at a ((T.U e).mulVec eta) ha hx
  exact ⟨e,he0,heG,hcover,p,hpa,hpx⟩

theorem RegularResponseRows.general_I4_common_zero
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {X Y:Matrix (Fin 3) (Fin 3) K} (c:RegularResponseRows h eta z X Y)
    (a s k t:Fin 3→K) (ha:a≠0) (hs:s≠0) (hk:k≠0) (G:Finset I) (hG:Gᶜ.card=4)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ) (hcap:EvalPointCapacity T eta)
    (hB:Function.Injective (partialBetaLin T G)) (other original:partialSecondConductor T eta G)
    (R:RegularCommonRowRelation T eta G hB other original c.f)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•other+y•original)
    (hTrue:∀ theta:Fin 3→K,dotProduct c.f theta=0→dotProduct c.g theta=1→
      (PartialRep T eta G hB t original).val.mulVec theta=k)
    (hker:(partialSecondSpanMap T eta G).ker=(retainedMomentMap T eta k G).range)
    (hm:∀ i∈G,T.maskLin eta k i≠0)
    (hzero:∀ w:partialSecondConductor T eta G,∀ i∉G,T.beta (PartialRep T eta G hB k w).val i=0)
    (hM:Function.Injective ((supportRestrict G).comp (T.maskLin eta))):
    let J:=commonZeroLabels T eta G R.u R.v
    J.Nonempty∧∀ p:(dotLin a).ker,Matrix.vecMulVec k p.val∈labelSpan (K:=K) T.W J:=by
  obtain ⟨e,he0,heG,hcover,p,hpa,hpeta⟩:=I4_extra_ann_probe h eta a s ha hs G hG h3 hsub hcap
  let r:=Matrix.vecMul p (T.U e)
  have hr:dotProduct r eta≠0:=by change dotProduct (Matrix.vecMul p (T.U e)) eta≠0;rw [←Matrix.dotProduct_mulVec];exact hpeta
  let theta:=extraMomentDirection eta c.theta1 r
  have ⟨htR,htF,htG⟩:=c.extraMomentDirection_data r hr
  let A:=(extraCorrectedTest (T.U e) eta theta p).domRestrict ((dotLin a).ker)
  have hA(v:(dotLin a).ker)(i:I)(hi:i∉G):T.alpha (A v) i=0:=
    extraCorrectedTest_alpha_zero h eta a p s theta ha hs hpa G e heG hpeta h3 hcover v i hi
  have hResp(v:(dotLin a).ker)(w:partialSecondConductor T eta G):(PartialRep T eta G hB R.u w).val*A v=0:=by
    change (PartialRep T eta G hB R.u w).val*extraCorrectedTest (T.U e) eta theta p v.val=_
    rw [extraCorrectedTest_mul _ _ _ _ _ _ (partialRep_input_zero T eta G hB R.u w),
      common_row_relation_input_zero T eta G hB other original c.f theta R htF hframe w,Matrix.zero_vecMulVec]
  obtain ⟨L,hL⟩:=exact_extra_moment_general h eta a k G hB R.u A hA hResp hker hm hM
  apply q5_common_zero_general_test_bank h eta a k c.f ha hk G hB other original R A L hL hm hzero hA t
  intro v
  change (PartialRep T eta G hB t original).val*extraCorrectedTest (T.U e) eta theta p v.val=_
  rw [extraCorrectedTest_mul _ _ _ _ _ _ (partialRep_input_zero T eta G hB t original),hTrue theta htF htG]

#print axioms RegularResponseRows.general_I4_common_zero
end M3Atoms
