import RegularI4GeneralMoment
import RegularI4GeneralQ6
/-! Native projected rank budget at I5 whenever two independent
station-annihilator rows have transverse literal quotient lines.
This is the moving proportional-quotient branch, without a common
quotient line between the two independent physical rows. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def TwoTransverseQuotientRows (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta a:Fin 3→K) (G:Finset I):Prop:=
  ∃ p q r t:Fin 3→K,p≠0∧q∉K∙p∧dotProduct p a=0∧dotProduct q a=0∧dotProduct r eta≠0∧dotProduct t eta≠0∧
    (∀ i∉G,Matrix.vecMul p (T.U i)∈K∙r)∧(∀ i∉G,Matrix.vecMul q (T.U i)∈K∙t)

theorem two_quotient_rows_of_proportional_omitted_quotient
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta a:Fin 3→K) (G:Finset I) (e:I)
    (ha:a≠0) (he:(T.U e).mulVec eta∉K∙a)
    (hprop:∀ i∉G,∃ t:K,∀ p:Fin 3→K,dotProduct p a=0→
      Matrix.vecMul p (T.U i)=t•Matrix.vecMul p (T.U e)):
    TwoTransverseQuotientRows T eta a G:=by
  obtain ⟨p,q,hp,hqp,hpa,hqa,hpe,hqe⟩:=independent_ann_rows_nonzero_at a ((T.U e).mulVec eta) ha he
  refine ⟨p,q,Matrix.vecMul p (T.U e),Matrix.vecMul q (T.U e),hp,hqp,hpa,hqa,?_,?_,?_,?_⟩
  · rw [←Matrix.dotProduct_mulVec];exact hpe
  · rw [←Matrix.dotProduct_mulVec];exact hqe
  · intro i hi
    obtain ⟨t,ht⟩:=hprop i hi
    exact Submodule.mem_span_singleton.mpr ⟨t,(ht p hpa).symm⟩
  · intro i hi
    obtain ⟨t,ht⟩:=hprop i hi
    exact Submodule.mem_span_singleton.mpr ⟨t,(ht q hqa).symm⟩

theorem two_quotient_projection_budget
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a:Fin 3→K) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (hquot:TwoTransverseQuotientRows T eta a G)
    (wf wg:partialSecondConductor T eta G):
    Module.finrank K (dyadTwoBank (fun i:G=>(T.W i.val).mulVec a) (partialWordVector T eta G wf wg))+
      2*Module.finrank K (partialSecondResponseSpace T eta G hB)≤
      Module.finrank K (partialSecondSpanMap T eta G).range:=by
  obtain ⟨p,q,r,t,hp,hqp,hpa,hqa,hr,ht,hrowP,hrowQ⟩:=hquot
  obtain ⟨x,y,hx0,hx1,hy0,hy1⟩:=dual_probes_of_nonprop p q hp hqp
  have hb:=response_projection_budget (partialSecondSpanMap T eta G).range (partialSecondResponseSpace T eta G hB)
    a p q x y hpa hqa (by rw [dotProduct_comm];exact hx0) (by rw [dotProduct_comm];exact hy0)
    (by rw [dotProduct_comm];exact hx1) (by rw [dotProduct_comm];exact hy1)
    (partial_response_full_outer_mem_of_one_quotient_row h eta G hB p r hr hrowP)
    (partial_response_full_outer_mem_of_one_quotient_row h eta G hB q t ht hrowQ)
  have hd:=projected_dyad_rank_le T eta G wf wg a
  omega

theorem two_quotient_I5_q5_rank_le_three
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a k:Fin 3→K) (G:Finset I) (hG:G.card=16) (hB:Function.Injective (partialBetaLin T G))
    (hquot:TwoTransverseQuotientRows T eta a G)
    (wf wg:partialSecondConductor T eta G)
    (hzero:∀ w:partialSecondConductor T eta G,∀ i∉G,T.beta (PartialRep T eta G hB k w).val i=0)
    (hm:∀ i∈G,T.maskLin eta k i≠0) (hM:Function.Injective ((supportRestrict G).comp (T.maskLin eta)))
    (hl:Module.finrank K (partialSecondResponseSpace T eta G hB)=5):
    Module.finrank K (dyadTwoBank (fun i:G=>(T.W i.val).mulVec a) (partialWordVector T eta G wf wg))≤3:=by
  have hP:=two_quotient_projection_budget h eta a G hB hquot wf wg
  have hD:=partialSecondSpan_budget h eta k G hB hm hM hzero
  rw [hG] at hD
  rw [hl] at hP
  omega

theorem two_quotient_I5_q5_exact_span
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a k:Fin 3→K) (G:Finset I) (hG:G.card=16) (hB:Function.Injective (partialBetaLin T G))
    (hquot:TwoTransverseQuotientRows T eta a G)
    (wf wg:partialSecondConductor T eta G)
    (hzero:∀ w:partialSecondConductor T eta G,∀ i∉G,T.beta (PartialRep T eta G hB k w).val i=0)
    (hm:∀ i∈G,T.maskLin eta k i≠0) (hinj:Function.Injective ((supportRestrict G).comp (T.maskLin eta)))
    (hl:Module.finrank K (partialSecondResponseSpace T eta G hB)=5)
    (hL:Module.finrank K (dyadTwoBank (fun i:G=>(T.W i.val).mulVec a) (partialWordVector T eta G wf wg))=3):
    Module.finrank K (partialSecondSpanMap T eta G).range=13∧
      (partialSecondSpanMap T eta G).ker=(retainedMomentMap T eta k G).range:=by
  have hproj:=two_quotient_projection_budget h eta a G hB hquot wf wg
  rw [hL,hl] at hproj
  have hdim:=partialSecondSpan_budget h eta k G hB hm hinj hzero
  rw [hG] at hdim
  have hrank:Module.finrank K (partialSecondSpanMap T eta G).range=13:=by omega
  have hkdim:Module.finrank K (partialSecondSpanMap T eta G).ker=3:=by
    have hh:=(partialSecondSpanMap T eta G).finrank_range_add_finrank_ker
    rw [hrank,Module.finrank_fintype_fun_eq_card,Fintype.card_coe,hG] at hh
    omega
  have hsub:(retainedMomentMap T eta k G).range≤(partialSecondSpanMap T eta G).ker:=by
    rintro _ ⟨u,rfl⟩
    have hh:retainedMomentMap T eta k G u=(fun i:G=>T.maskLin eta u i.val*T.maskLin eta k i.val):=by
      funext i
      change T.maskLin eta k i.val*T.maskLin eta u i.val=_
      exact mul_comm _ _
    rw [hh]
    exact partial_mask_moment_kernel h eta k G hB hzero u
  have hmDim:Module.finrank K (retainedMomentMap T eta k G).range=3:=by
    rw [LinearMap.finrank_range_of_inj (retainedMomentMap_injective T eta k G hm hinj),Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  exact ⟨hrank,(Submodule.eq_of_le_of_finrank_le hsub (by rw [hmDim,hkdim])).symm⟩

theorem RegularResponseRows.two_quotient_I5_q6_impossible
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {X Y:Matrix (Fin 3) (Fin 3) K} (c:RegularResponseRows h eta z X Y)
    (heta:eta≠0) (G:Finset I) (hG:Gᶜ.card=5) (hg:G.card=16) (hB:Function.Injective (partialBetaLin T G))
    (a k:Fin 3→K) (ha:a≠0) (hk:k≠0) (hquot:TwoTransverseQuotientRows T eta a G)
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB k wf).val=Matrix.vecMulVec k c.f)
    (hg':(PartialRep T eta G hB k wg).val=Matrix.vecMulVec k c.g)
    (hzero:∀ w:partialSecondConductor T eta G,∀ i∉G,T.beta (PartialRep T eta G hB k w).val i=0)
    (hV:∀ i∉G,(T.V i).mulVec k=0) (hgen:FixedResponderMomentGeneric T eta a k)
    (hm:∀ i∈G,T.maskLin eta k i≠0) (hinj:Function.Injective ((supportRestrict G).comp (T.maskLin eta)))
    (hIgen:InactiveColumnGeneric T.V eta) (hVnz:∀ i,T.V i≠0)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (hq:Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G))=6)
    (hl:Module.finrank K (partialSecondResponseSpace T eta G hB)=6):False:=by
  have hb (i:G):partialWordVector T eta G wf wg i≠0:=by
    intro hz
    have hh:=c.full_partial_no_inactive heta G hB hq hIgen hVnz i wf wg hframe
    exact hh.elim (fun h=>h (congrFun hz 0)) (fun h=>h (congrFun hz 1))
  have hP:=two_quotient_projection_budget h eta a G hB hquot wf wg
  have hD:=partialSecondSpan_budget h eta k G hB hm hinj hzero
  rw [hl] at hP
  rw [hg] at hD
  exact c.projected_rank_two_groups_impossible heta G (by omega) hB a k k ha hk wf wg hf hg' hzero hV hgen hm hb (by omega)

#print axioms two_quotient_rows_of_proportional_omitted_quotient
#print axioms two_quotient_projection_budget
#print axioms two_quotient_I5_q5_rank_le_three
#print axioms two_quotient_I5_q5_exact_span
#print axioms RegularResponseRows.two_quotient_I5_q6_impossible
end M3Atoms
