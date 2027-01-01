import RegularI5ExtraMomentBridge
import RegularI5SingleMomentCancellation
import RegularI5JordanProjectedAt
/-! For Jordan the common-row relation plane contains the special
coordinate e0. Every common-zero label is therefore impossible.
The true probe at e1, rather than e0, supplies nonzero native mass
at a direction theta annihilating f. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem jordan_relation_common_zero_empty
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (other original:partialSecondConductor T eta G) (f:Fin 3→K)
    (R:RegularCommonRowRelation T eta G hB other original f)
    (hu:R.u 1=0) (hv:R.v 1=0)
    (hm:∀ i∈G,T.maskLin eta (unitVec 0) i≠0):
    commonZeroLabels T eta G R.u R.v=∅:=by
  classical
  have he:((K∙R.u)⊔(K∙R.v))=(dotLin (unitVec 1)).ker:=
    pair_span_eq_ann R.u R.v (unitVec 1) R.hu R.hv (unitVec_nonzero 1)
      (by simpa [unitVec,dotProduct_single_one] using hu)
      (by simpa [unitVec,dotProduct_single_one] using hv)
  have hk:unitVec (K:=K) 0∈(K∙R.u)⊔(K∙R.v):=by
    rw [he]
    change dotProduct (unitVec 1) (unitVec 0)=0
    simp [unitVec,dotProduct_single_one]
  obtain ⟨x,hx,y,hy,hxy⟩:=Submodule.mem_sup.mp hk
  obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hx
  obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp hy
  have hK:unitVec (K:=K) 0=a•R.u+b•R.v:=by rw [ha,hb,hxy]
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨i,hi⟩
  have hI:i∈G:=(Finset.mem_filter.mp hi).1
  have h0:T.maskLin eta R.u i=0:=(Finset.mem_filter.mp hi).2.1
  have h1:T.maskLin eta R.v i=0:=(Finset.mem_filter.mp hi).2.2
  exact hm i hI (by rw [hK,map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,h0,h1,smul_zero,smul_zero,add_zero])

theorem RegularResponseRows.jordan_true_fzero_probe
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z 1 rankOneJordanUnit)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (theta:Fin 3→K) (hf:dotProduct c.f theta=0) (hg:dotProduct c.g theta≠0):
    (PartialRep T eta G hB ((dotProduct c.g theta)⁻¹•unitVec 1) (restrictedSecondWord T eta G z)).val.mulVec theta=unitVec 0:=by
  rw [c.jordan_true_probe_eval G hB theta _,hf,zero_smul,zero_add]
  have hh:(((dotProduct c.g theta)⁻¹•unitVec 1):Fin 3→K) 1=(dotProduct c.g theta)⁻¹:=by
    simp [unitVec,Pi.smul_apply,smul_eq_mul]
  rw [hh,smul_smul,mul_inv_cancel₀ hg,one_smul]

theorem RegularResponseRows.jordan_I5_fzero_projected_rank_le_six
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z 1 rankOneJordanUnit)
    (a p theta:Fin 3→K) (ha:a≠0) (hp:p∉K∙unitVec 0)
    (hpa:dotProduct p a=0) (hka:dotProduct (unitVec 0) a=0)
    (hf0:dotProduct c.f theta=0) (hg0:dotProduct c.g theta≠0)
    (G:Finset I) (hG:G.card=16) (hB:Function.Injective (partialBetaLin T G))
    (wg:partialSecondConductor T eta G)
    (R:RegularCommonRowRelation T eta G hB wg (restrictedSecondWord T eta G z) c.f)
    (hu:R.u 1=0) (hv:R.v 1=0)
    (hg:(PartialRep T eta G hB (unitVec 0) wg).val=Matrix.vecMulVec (unitVec 0) c.g)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•restrictedSecondWord T eta G z+y•wg)
    (hzero:∀ w:partialSecondConductor T eta G,∀ i∉G,T.beta (PartialRep T eta G hB (unitVec 0) w).val i=0)
    (hU:∀ i∉G,Matrix.vecMul (unitVec 0) (T.U i)=0)
    (hA:∀ i∉G,T.alpha (Matrix.vecMulVec theta p) i=0)
    (hm:∀ i∈G,T.maskLin eta (unitVec 0) i≠0)
    (hM:Function.Injective ((supportRestrict G).comp (T.maskLin eta))):
    Module.finrank K ((partialSecondSpanMap T eta G).range.map (responseDropPair jordanAxes (restrictedSecondWord T eta G z) wg))≤6:=by
  let k:=unitVec (K:=K) 0
  let wf:=restrictedSecondWord T eta G z
  have hAll:=fixed_I5_ann_alpha_zero T G a k p theta ha (unitVec_nonzero 0) hp hka hpa hU hA
  have hFrame':∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wg+y•wf:=by
    intro w
    obtain ⟨x,y,hxy⟩:=hframe w
    exact ⟨y,x,by rw [hxy,add_comm]⟩
  have hE:=exact_extra_moment_mem_of_ann h eta a k theta c.f G hB wg wf R hFrame' hf0 hAll
  rcases extra_moment_lift_or_rank_twelve h eta a k theta R.u G hG hB hzero hm hM hE with ⟨L,hL⟩|hRank
  · have hJ:=jordan_relation_common_zero_empty T eta G hB wg wf c.f R hu hv hm
    let t:Fin 3→K:=(dotProduct c.g theta)⁻¹•unitVec 1
    have ht:=c.jordan_true_fzero_probe G hB theta hf0 hg0
    have hAnn(v:(dotLin a).ker)(i:I)(hi:i∉G):T.alpha (Matrix.vecMulVec theta v.val) i=0:=
      hAll v.val (by rw [dotProduct_comm];exact v.property) i hi
    obtain ⟨hBank,_⟩:=q5_common_zero_nonempty_and_bank h eta a k theta c.f ha (unitVec_nonzero 0) G hB wg wf R L hL hm hzero hAnn t ht
    rw [hJ] at hBank
    exfalso
    simpa using hBank
  · have hdim:=c.projected_bank_loss_exact_six G hB jordanAxes 0
      (by intro j;fin_cases j;exact Or.inl rfl;exact Or.inr ⟨0,rfl⟩;exact Or.inr ⟨1,rfl⟩)
      (by intro j;fin_cases j <;>decide) wf wg (c.jordan_original_special_point G hB) hg hframe hzero
    change Module.finrank K (partialSecondSpanMap T eta G).range=
      Module.finrank K ((partialSecondSpanMap T eta G).range.map (responseDropPair jordanAxes (restrictedSecondWord T eta G z) wg))+6 at hdim
    omega

#print axioms jordan_relation_common_zero_empty
#print axioms RegularResponseRows.jordan_true_fzero_probe
#print axioms RegularResponseRows.jordan_I5_fzero_projected_rank_le_six
end M3Atoms
