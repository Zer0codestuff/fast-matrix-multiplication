import RegularI5ProjectedResponseExact
import RegularQ5ExtraMoment
import RegularCommonZeroLinear
/-! In the two independent quotient-row chart, the two extra moments
at a common-row relation (when its row f kills theta) are actual
retained kernel vectors. Either one is new or the entire linear map
has a unique lift through the old mask-moment space. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem fixed_I5_ann_alpha_zero
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G:Finset I) (a k p theta:Fin 3→K)
    (ha:a≠0) (hk:k≠0) (hp:p∉K∙k) (hka:dotProduct k a=0) (hpa:dotProduct p a=0)
    (hU:∀ i∉G,Matrix.vecMul k (T.U i)=0)
    (hA:∀ i∉G,T.alpha (Matrix.vecMulVec theta p) i=0):
    ∀ v,dotProduct v a=0→∀ i∉G,T.alpha (Matrix.vecMulVec theta v) i=0:=by
  intro v hv i hi
  have hSpan:=pair_span_eq_ann k p a hk hp ha hka hpa
  have hV:v∈(K∙k)⊔(K∙p):=by rw [hSpan];exact LinearMap.mem_ker.mpr (by change dotProduct a v=0;rw [dotProduct_comm];exact hv)
  obtain ⟨x,hx,y,hy,he⟩:=Submodule.mem_sup.mp hV
  obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp hx
  obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp hy
  rw [←he,←hb,←hd,Matrix.vecMulVec_add,Matrix.vecMulVec_smul,Matrix.vecMulVec_smul]
  change T.alphaLin (_+_) i=0
  rw [map_add,Pi.add_apply,map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,MatrixTape.alphaLin_apply,MatrixTape.alphaLin_apply]
  have hkA:T.alpha (Matrix.vecMulVec theta k) i=0:=by rw [alpha_outer_eval,hU i hi,zero_dotProduct]
  rw [hkA,hA i hi,smul_zero,smul_zero,add_zero]

theorem exact_extra_moment_mem_of_ann
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a k theta f:Fin 3→K) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (other original:partialSecondConductor T eta G) (R:RegularCommonRowRelation T eta G hB other original f)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•other+y•original)
    (hf:dotProduct f theta=0)
    (hA:∀ v,dotProduct v a=0→∀ i∉G,T.alpha (Matrix.vecMulVec theta v) i=0):
    ((extraMomentWordMap T eta theta R.u G).domRestrict ((dotLin a).ker)).range≤
      (partialSecondSpanMap T eta G).ker:=by
  rintro _ ⟨v,rfl⟩
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro w
  have hv:dotProduct v.val a=0:=by rw [dotProduct_comm];exact v.property
  have hh:=partial_native_outer h eta G hB R.u v.val theta w (fun i hi=>by rw [hA v.val hv i hi,zero_mul])
  change (∑ i:G,(T.alpha (Matrix.vecMulVec theta v.val) i.val*T.maskLin eta R.u i.val*w.val i)•T.W i.val)=_ at hh
  rw [partialSecondResponse_apply,common_row_relation_input_zero T eta G hB other original f theta R hf hframe w,Matrix.zero_vecMulVec] at hh
  change (∑ i:G,(T.maskLin eta R.u i.val*T.alpha (Matrix.vecMulVec theta v.val) i.val*w.val i)•T.W i.val)=0
  simpa [mul_comm,mul_left_comm,mul_assoc] using hh

theorem extra_moment_lift_or_rank_twelve
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a k theta u:Fin 3→K) (G:Finset I) (hG:G.card=16) (hB:Function.Injective (partialBetaLin T G))
    (hzero:∀ (w:partialSecondConductor T eta G) i,i∉G→T.beta (PartialRep T eta G hB k w).val i=0)
    (hm:∀ i∈G,T.maskLin eta k i≠0) (hinj:Function.Injective ((supportRestrict G).comp (T.maskLin eta)))
    (hE:((extraMomentWordMap T eta theta u G).domRestrict ((dotLin a).ker)).range≤(partialSecondSpanMap T eta G).ker):
    (∃ L:(dotLin a).ker→ₗ[K](Fin 3→K),∀ v:(dotLin a).ker,∀ i:G,
      T.maskLin eta u i.val*T.alpha (Matrix.vecMulVec theta v.val) i.val=
        T.maskLin eta k i.val*T.maskLin eta (L v) i.val)∨
      Module.finrank K (partialSecondSpanMap T eta G).range≤12:=by
  let M:=retainedMomentMap T eta k G
  let E:=(extraMomentWordMap T eta theta u G).domRestrict ((dotLin a).ker)
  let S:=partialSecondSpanMap T eta G
  by_cases hh:E.range≤M.range
  · left
    let Q:=LinearEquiv.ofInjective M (retainedMomentMap_injective T eta k G hm hinj)
    let L:=Q.symm.toLinearMap.comp (E.codRestrict M.range (fun v=>hh (LinearMap.mem_range_self E v)))
    refine ⟨L,fun v i=>?_⟩
    have he:=congrArg Subtype.val (Q.apply_symm_apply ((E.codRestrict M.range (fun v=>hh (LinearMap.mem_range_self E v))) v))
    have he':M (L v)=E v:=he
    have he'' :=congrFun he' i
    exact he''.symm
  · right
    have hM:M.range≤S.ker:=by
      rintro _ ⟨v,rfl⟩
      have he:M v=(fun i:G=>T.maskLin eta v i.val*T.maskLin eta k i.val):=by
        funext i;change T.maskLin eta k i.val*T.maskLin eta v i.val=_;ac_rfl
      rw [he]
      exact partial_mask_moment_kernel h eta k G hB hzero v
    have hlt:M.range<S.ker:=lt_of_le_of_ne hM (fun he=>hh (show E.range≤M.range by rw [he];exact hE))
    have hdim:=Submodule.finrank_lt_finrank_of_lt hlt
    rw [LinearMap.finrank_range_of_inj (retainedMomentMap_injective T eta k G hm hinj),Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
    have hS:=S.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,hG] at hS
    change Module.finrank K S.range≤12
    omega

#print axioms fixed_I5_ann_alpha_zero
#print axioms exact_extra_moment_mem_of_ann
#print axioms extra_moment_lift_or_rank_twelve
end M3Atoms
