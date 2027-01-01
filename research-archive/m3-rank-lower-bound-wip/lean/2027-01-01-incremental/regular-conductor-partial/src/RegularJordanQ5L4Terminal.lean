import RegularQ5JordanNoZero
import RegularRulingWord
import RegularQ5MomentSaturation
/-! Native Jordan rank-four q5 endpoint; independent of semisimple special J. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]
theorem RegularResponseRows.jordan_q5_L4_terminal
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z 1 rankOneJordanUnit)
    (heta:eta≠0) (he:Module.finrank K (T.conductorE eta)=4)
    (G:Finset I) (hG:(Gᶜ).card=4) (hB:Function.Injective (partialBetaLin T G)) (a s:Fin 3→K) (ha:a≠0) (hs:s≠0) (ha0:a 0=0) (ha2:a 2≠0)
    (hcompat:PartialCompatModulo h eta G hB a)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3) (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (hcap:EvalPointCapacity T eta) (H:Submodule K (Fin 3→K)) (hH:Module.finrank K H≤2) (hbank:∀ i∉G,T.U i∈columnBank H)
    (wg:partialSecondConductor T eta G)
    (hg:(PartialRep T eta G hB (unitVec 0) wg).val=Matrix.vecMulVec (unitVec 0) c.g)
    (hzero:∀ (w:partialSecondConductor T eta G) i,i∉G→T.beta (PartialRep T eta G hB (unitVec 0) w).val i=0)
    (hm:∀ i∈G,T.maskLin eta (unitVec 0) i≠0)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,(∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wg+y•restrictedSecondWord T eta G z)
    (hq:Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G))=5)
    (hker:(partialSecondSpanMap T eta G).ker=(retainedMomentMap T eta (unitVec 0) G).range)
    (hM:Function.Injective ((supportRestrict G).comp (T.maskLin eta))):False:=by
  let k:=unitVec (K:=K) 0
  let wf:=restrictedSecondWord T eta G z
  obtain ⟨rExtra,hrEta,hrow⟩:=fixed_I4_quotient_row h eta a s ha hs G hG h3 hsub hcap H hH hbank
  let theta:=extraMomentDirection eta c.theta1 rExtra
  have ⟨htR,htF,htG⟩:=c.extraMomentDirection_data rExtra hrEta
  have hInj(w:partialSecondConductor T eta G)(hw:w≠0):Function.Injective (PartialRepInU T eta G hB w):=
    partialRep_word_input_injective T eta k G hB w hw hnz hm (hzero w)
  obtain ⟨R,hu1,hv1⟩:=c.jordan_common_row_relation heta he G hB a ha0 ha2 hcompat wg hg hInj hq
  obtain ⟨L,hL⟩:=exact_extra_moment_linear h eta a k rExtra theta c.f G hB wg wf R hframe htR htF hrow hker hm hM
  have hA (p:(dotLin a).ker)(i:I)(hi:i∉G):T.alpha (Matrix.vecMulVec theta p.val) i=0:=
    outer_alpha_zero_of_quotient_row T theta p.val rExtra i htR (hrow p.val (by rw [dotProduct_comm];exact p.property) i hi)
  exact c.jordan_common_zero_impossible G hB a theta ha wg R hu1 hv1 htF htG L hL hm hzero hA

#print axioms RegularResponseRows.jordan_q5_L4_terminal
end M3Atoms
