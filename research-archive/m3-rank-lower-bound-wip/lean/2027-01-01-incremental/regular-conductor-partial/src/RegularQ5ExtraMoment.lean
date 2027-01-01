import RegularQ5CommonRowCharts
import RegularQ5MomentSaturation
/-! Choose the exact extra moment for the common-row relation.
Its physical inner direction kills the single omitted quotient row
and the common response f, but evaluates g to one. The complete
rank-three old moment kernel determines a genuine linear T. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def extraMomentDirection (eta theta1 r:Fin 3→K):Fin 3→K:=theta1-(dotProduct r theta1/dotProduct r eta)•eta

theorem RegularResponseRows.extraMomentDirection_data
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (r:Fin 3→K) (hr:dotProduct r eta≠0) :
    let theta:=extraMomentDirection eta c.theta1 r
    dotProduct r theta=0∧dotProduct c.f theta=0∧dotProduct c.g theta=1:=by
  dsimp [extraMomentDirection]
  refine ⟨?_,?_,?_⟩
  · rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ hr,sub_self]
  · simp [dotProduct_sub,dotProduct_smul,c.hfeta,c.hf1]
  · simp [dotProduct_sub,dotProduct_smul,c.hgeta,c.hg1]

theorem outer_alpha_zero_of_quotient_row
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (theta v r:Fin 3→K) (i:I)
    (hr:dotProduct r theta=0) (hrow:Matrix.vecMul v (T.U i)∈K∙r) :
    T.alpha (Matrix.vecMulVec theta v) i=0:=by
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hrow
  change Matrix.trace (Matrix.vecMulVec theta v*T.U i)=0
  rw [Matrix.trace_mul_comm]
  change tracePairLin (T.U i) (Matrix.vecMulVec theta v)=0
  rw [tracePairLin_outer,←ht,smul_dotProduct,hr,smul_zero]

def extraMomentWordMap (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta theta u:Fin 3→K) (G:Finset I) :
    (Fin 3→K)→ₗ[K](G→K) where
  toFun v:=fun i=>T.maskLin eta u i.val*T.alpha (Matrix.vecMulVec theta v) i.val
  map_add' v w:=by
    funext i
    rw [Matrix.vecMulVec_add]
    change T.maskLin eta u i.val*T.alphaLin (Matrix.vecMulVec theta v+Matrix.vecMulVec theta w) i.val=_
    rw [map_add,Pi.add_apply,MatrixTape.alphaLin_apply,MatrixTape.alphaLin_apply,mul_add]
    rfl
  map_smul' t v:=by
    funext i
    rw [Matrix.vecMulVec_smul]
    change T.maskLin eta u i.val*T.alphaLin (t•Matrix.vecMulVec theta v) i.val=_
    rw [map_smul,Pi.smul_apply,MatrixTape.alphaLin_apply]
    change T.maskLin eta u i.val*(t*T.alpha (Matrix.vecMulVec theta v) i.val)=t*(T.maskLin eta u i.val*T.alpha (Matrix.vecMulVec theta v) i.val)
    ring

theorem common_row_relation_input_zero
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (other original:partialSecondConductor T eta G) (f theta:Fin 3→K)
    (R:RegularCommonRowRelation T eta G hB other original f) (hθ:dotProduct f theta=0)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•other+y•original) :
    ∀ w:partialSecondConductor T eta G,(PartialRep T eta G hB R.u w).val.mulVec theta=0:=by
  have h0:(PartialRep T eta G hB R.u other).val.mulVec theta=0:=by rw [R.hRel,R.hV,Matrix.vecMulVec_mulVec,hθ,op_smul_eq_smul,zero_smul]
  have h1:(PartialRep T eta G hB R.u original).val.mulVec theta=0:=by rw [R.hU,Matrix.vecMulVec_mulVec,hθ,op_smul_eq_smul,zero_smul]
  intro w
  obtain ⟨x,y,rfl⟩:=hframe w
  rw [map_add,map_smul,map_smul]
  change (x•(PartialRep T eta G hB R.u other).val+y•(PartialRep T eta G hB R.u original).val).mulVec theta=0
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,h0,h1,smul_zero,smul_zero,zero_add]

theorem exact_extra_moment_linear
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a k r theta f:Fin 3→K) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (other original:partialSecondConductor T eta G) (R:RegularCommonRowRelation T eta G hB other original f)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•other+y•original)
    (hr:dotProduct r theta=0) (hf:dotProduct f theta=0)
    (hrow:∀ v,dotProduct v a=0→∀ i∉G,Matrix.vecMul v (T.U i)∈K∙r)
    (hker:(partialSecondSpanMap T eta G).ker=(retainedMomentMap T eta k G).range)
    (hm:∀ i∈G,T.maskLin eta k i≠0) (hinj:Function.Injective ((supportRestrict G).comp (T.maskLin eta))) :
    ∃ L:(dotLin a).ker→ₗ[K](Fin 3→K),∀ v:(dotLin a).ker,∀ i:G,
      T.maskLin eta R.u i.val*T.alpha (Matrix.vecMulVec theta v.val) i.val=
        T.maskLin eta k i.val*T.maskLin eta (L v) i.val :=by
  let E:=(extraMomentWordMap T eta theta R.u G).domRestrict ((dotLin a).ker)
  have hE(v:(dotLin a).ker):E v∈(partialSecondSpanMap T eta G).ker:=by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro w
    have hv:dotProduct v.val a=0:=by rw [dotProduct_comm];exact v.property
    have hh:=partial_native_outer h eta G hB R.u v.val theta w (fun i hi=>by rw [outer_alpha_zero_of_quotient_row T theta v.val r i hr (hrow v.val hv i hi),zero_mul])
    change (∑ i:G,(T.alpha (Matrix.vecMulVec theta v.val) i.val*T.maskLin eta R.u i.val*w.val i)•T.W i.val)=_ at hh
    rw [partialSecondResponse_apply,common_row_relation_input_zero T eta G hB other original f theta R hf hframe w,Matrix.zero_vecMulVec] at hh
    change (∑ i:G,(T.maskLin eta R.u i.val*T.alpha (Matrix.vecMulVec theta v.val) i.val*w.val i)•T.W i.val)=0
    simpa [mul_comm,mul_left_comm,mul_assoc] using hh
  let M:=retainedMomentMap T eta k G
  let Q:=LinearEquiv.ofInjective M (retainedMomentMap_injective T eta k G hm hinj)
  let L:=Q.symm.toLinearMap.comp (E.codRestrict M.range (fun v=>hker ▸ hE v))
  refine ⟨L,fun v i=>?_⟩
  have hh:=congrArg Subtype.val (Q.apply_symm_apply ((E.codRestrict M.range (fun v=>hker ▸ hE v)) v))
  have hh':M (L v)=E v:=hh
  have he:=congrFun hh' i
  change T.maskLin eta k i.val*T.maskLin eta (L v) i.val=T.maskLin eta R.u i.val*T.alpha (Matrix.vecMulVec theta v.val) i.val at he
  exact he.symm

#print axioms RegularResponseRows.extraMomentDirection_data
#print axioms exact_extra_moment_linear
end M3Atoms
