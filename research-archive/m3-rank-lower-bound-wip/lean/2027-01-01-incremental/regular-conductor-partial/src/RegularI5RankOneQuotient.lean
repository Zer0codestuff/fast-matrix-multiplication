import RegularQ5CommonRowCharts
import RegularSelectedFrame
import RegularLiteralD7Assembly
import RegularQ5CommonZero
/-! All omitted quotient rows lie in a fixed source ray not
annihilating eta. Thus every full partial skew defect projected
modulo the station vanishes, and the same common-row moment test
as in I4 works for I5 with proportional extra quotient rows. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem partialCompatModulo_of_single_quotient_row
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a r:Fin 3→K) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (hr:dotProduct r eta≠0)
    (hrow:∀ p,dotProduct p a=0→∀ i∉G,Matrix.vecMul p (T.U i)∈K∙r):
    PartialCompatModulo h eta G hB a:=by
  classical
  intro d w u v p hp
  let A:=h.firstRepLin eta d u*(PartialRep T eta G hB v w).val
  let B:=h.firstRepLin eta d v*(PartialRep T eta G hB u w).val
  have hA:A.mulVec eta=0:=by
    change (h.firstRepLin eta d u*(PartialRep T eta G hB v w).val).mulVec eta=0
    rw [←Matrix.mulVec_mulVec,partialRep_input_zero,Matrix.mulVec_zero]
  have hB0:B.mulVec eta=0:=by
    change (h.firstRepLin eta d v*(PartialRep T eta G hB u w).val).mulVec eta=0
    rw [←Matrix.mulVec_mulVec,partialRep_input_zero,Matrix.mulVec_zero]
  have hM:Matrix.vecMul p A-Matrix.vecMul p B∈K∙r:=by
    change Matrix.vecMul p (h.firstRepLin eta d u*(PartialRep T eta G hB v w).val)-
      Matrix.vecMul p (h.firstRepLin eta d v*(PartialRep T eta G hB u w).val)∈_
    rw [←h.mul_cycleCB,←h.mul_cycleCB,Matrix.vecMul_sum,Matrix.vecMul_sum,←Finset.sum_sub_distrib]
    apply Submodule.sum_mem
    intro i hi
    rw [Matrix.vecMul_smul,Matrix.vecMul_smul]
    by_cases hI:i∈G
    · have he:(T.beta (PartialRep T eta G hB v w).val i*T.gamma (h.firstRepLin eta d u) i)-
        T.beta (PartialRep T eta G hB u w).val i*T.gamma (h.firstRepLin eta d v) i=0:=by
        rw [h.gamma_firstRepLin,h.gamma_firstRepLin,partialRep_beta T eta G hB v w ⟨i,hI⟩,partialRep_beta T eta G hB u w ⟨i,hI⟩]
        ring
      rw [←sub_smul,he,zero_smul]
      exact Submodule.zero_mem _
    · exact (K∙r).sub_mem ((K∙r).smul_mem _ (hrow p hp i hI)) ((K∙r).smul_mem _ (hrow p hp i hI))
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hM
  have hdot:=congrArg (fun s:Fin 3→K=>dotProduct s eta) ht
  rw [smul_dotProduct,sub_dotProduct,←Matrix.dotProduct_mulVec,←Matrix.dotProduct_mulVec,hA,hB0,dotProduct_zero,sub_self,smul_eq_mul] at hdot
  have ht0:t=0:=(mul_eq_zero.mp hdot).resolve_right hr
  rw [ht0,zero_smul] at ht
  exact sub_eq_zero.mp ht.symm

theorem RegularResponseRows.rank_one_quotient_common_zero
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {X Y:Matrix (Fin 3) (Fin 3) K} (c:RegularResponseRows h eta z X Y)
    (a k r t:Fin 3→K) (ha:a≠0) (hk:k≠0) (hr:dotProduct r eta≠0)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (other original:partialSecondConductor T eta G) (R:RegularCommonRowRelation T eta G hB other original c.f)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•other+y•original)
    (hrow:∀ v,dotProduct v a=0→∀ i∉G,Matrix.vecMul v (T.U i)∈K∙r)
    (hTrue:∀ theta:Fin 3→K,dotProduct c.f theta=0→dotProduct c.g theta=1→
      (PartialRep T eta G hB t original).val.mulVec theta=k)
    (hker:(partialSecondSpanMap T eta G).ker=(retainedMomentMap T eta k G).range)
    (hm:∀ i∈G,T.maskLin eta k i≠0)
    (hzero:∀ w:partialSecondConductor T eta G,∀ i∉G,T.beta (PartialRep T eta G hB k w).val i=0)
    (hM:Function.Injective ((supportRestrict G).comp (T.maskLin eta))):
    let J:=commonZeroLabels T eta G R.u R.v
    J.Nonempty∧∀ p:(dotLin a).ker,Matrix.vecMulVec k p.val∈labelSpan (K:=K) T.W J:=by
  let theta:=extraMomentDirection eta c.theta1 r
  have ⟨htR,htF,htG⟩:=c.extraMomentDirection_data r hr
  obtain ⟨L,hL⟩:=exact_extra_moment_linear h eta a k r theta c.f G hB other original R hframe htR htF hrow hker hm hM
  have hA(p:(dotLin a).ker)(i:I)(hi:i∉G):T.alpha (Matrix.vecMulVec theta p.val) i=0:=
    outer_alpha_zero_of_quotient_row T theta p.val r i htR (hrow p.val (by rw [dotProduct_comm];exact p.property) i hi)
  exact q5_common_zero_nonempty_and_bank h eta a k theta c.f ha hk G hB other original R L hL hm hzero hA t (hTrue theta htF htG)

#print axioms partialCompatModulo_of_single_quotient_row
#print axioms RegularResponseRows.rank_one_quotient_common_zero
end M3Atoms
