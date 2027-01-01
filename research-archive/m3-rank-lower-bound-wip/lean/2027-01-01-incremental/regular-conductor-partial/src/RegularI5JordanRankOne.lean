import RegularI5RankOneStationRuling
import RegularQ5JordanNoZero
/-! Jordan common-zero plane contains the distinguished mask, so
the common-row moment in the exact D7 equality already contradicts
the nowhere-zero retained mask. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.jordan_I5_rank_one_quotient_q5_terminal
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z 1 rankOneJordanUnit) (heta:eta≠0)
    (he:Module.finrank K (T.conductorE eta)=4) (hI:Fintype.card I≤21)
    (G:Finset I) (hG:Gᶜ.card=5) (hg16:G.card=16) (hB:Function.Injective (partialBetaLin T G))
    (a s r:Fin 3→K) (ha:a≠0) (hs:s≠0) (ha0:a 0=0) (ha2:a 2≠0) (hr:dotProduct r eta≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (hcap:EvalPointCapacity T eta) (hplane:EvalPlaneCapacity T eta)
    (hquot:TwoTransverseQuotientRows T eta a G)
    (hrow:∀ p,dotProduct p a=0→∀ i∉G,Matrix.vecMul p (T.U i)∈K∙r)
    (wg:partialSecondConductor T eta G)
    (hg:(PartialRep T eta G hB (unitVec 0) wg).val=Matrix.vecMulVec (unitVec 0) c.g)
    (hzero:∀ w:partialSecondConductor T eta G,∀ i∉G,T.beta (PartialRep T eta G hB (unitVec 0) w).val i=0)
    (hV:∀ i∉G,(T.V i).mulVec (unitVec 0)=0)
    (hgen:FixedResponderMomentGeneric T eta a (unitVec 0)) (hm:∀ i∈G,T.maskLin eta (unitVec 0) i≠0)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•restrictedSecondWord T eta G z+y•wg)
    (hq:Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G))=5)
    (hl:Module.finrank K (partialSecondResponseSpace T eta G hB)=5)
    (hIgen:InactiveColumnGeneric T.V eta) (hpair:BetaLiteralPairOnEta T eta) (hVnz:∀ i,T.V i≠0)
    (hCross:FixedCrossRankGeneric T eta a (unitVec 0))
    (hM:Function.Injective ((supportRestrict G).comp (T.maskLin eta)))
    (hInj:∀ w:partialSecondConductor T eta G,w≠0→Function.Injective (PartialRepInU T eta G hB w)):False:=by
  classical
  let k:=unitVec (K:=K) 0
  let wf:=restrictedSecondWord T eta G z
  have hk:k≠0:=unitVec_nonzero 0
  have hf:=c.jordan_original_special_point G hB
  have hc:=partialCompatModulo_of_single_quotient_row h eta a r G hB hr hrow
  obtain ⟨hNZ,b0,hb0,hR0⟩:=c.q5_I5_rank_three_and_ruling heta hI G hG hg16 hB a s k ha hs hk
    h3 hsub hcap hplane hquot wf wg hf hg hzero hV hgen hm hframe hq hl hIgen hpair hVnz hCross hM
  have hL:=two_quotient_I5_q5_rank_le_three h eta a k G hg16 hB hquot wf wg hzero hm hM hl
  have hL3:Module.finrank K (dyadTwoBank (fun i:G=>(T.W i.val).mulVec a) (partialWordVector T eta G wf wg))=3:=by
    by_contra hn
    exact c.q5_I5_projected_rank_le_two_impossible heta G hI hG hB a s k k ha hs hk h3 hsub hcap wf wg hf hg hzero hV hgen hm hframe hq hIgen hpair hVnz (by omega)
  obtain ⟨hspan,hker⟩:=two_quotient_I5_q5_exact_span h eta a k G hg16 hB hquot wf wg hzero hm hM hl hL3
  obtain ⟨R,hu,hv⟩:=c.jordan_common_row_relation heta he G hB a ha0 ha2 hc wg hg hInj hq
  have hFrame':∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wg+y•wf:=by
    intro w
    obtain ⟨x,y,hEq⟩:=hframe w
    exact ⟨y,x,hEq.trans (add_comm _ _)⟩
  let theta:=extraMomentDirection eta c.theta1 r
  have ⟨htR,htF,htG⟩:=c.extraMomentDirection_data r hr
  obtain ⟨L,hL⟩:=exact_extra_moment_linear h eta a k r theta c.f G hB wg wf R hFrame' htR htF hrow hker hm hM
  have hA(p:(dotLin a).ker)(i:I)(hi:i∉G):T.alpha (Matrix.vecMulVec theta p.val) i=0:=
    outer_alpha_zero_of_quotient_row T theta p.val r i htR (hrow p.val (by rw [dotProduct_comm];exact p.property) i hi)
  exact c.jordan_common_zero_impossible G hB a theta ha wg R hu hv htF htG L hL hm hzero hA

#print axioms RegularResponseRows.jordan_I5_rank_one_quotient_q5_terminal
end M3Atoms
