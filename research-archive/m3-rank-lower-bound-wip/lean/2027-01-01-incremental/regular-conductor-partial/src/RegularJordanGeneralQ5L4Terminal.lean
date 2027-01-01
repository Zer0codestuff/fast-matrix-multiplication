import RegularGeneralCommonZero
import RegularRulingWord
import RegularQ5MomentSaturation
/-! Native Jordan rank-four q5 endpoint; independent of semisimple special J. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]
theorem RegularResponseRows.jordan_general_q5_L4_terminal
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z 1 rankOneJordanUnit)
    (heta:eta≠0) (he:Module.finrank K (T.conductorE eta)=4)
    (G:Finset I) (hG:(Gᶜ).card=4) (hB:Function.Injective (partialBetaLin T G)) (a s:Fin 3→K) (ha:a≠0) (hs:s≠0) (ha0:a 0=0) (ha2:a 2≠0)
    (hcompat:PartialCompatModulo h eta G hB a)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3) (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (hcap:EvalPointCapacity T eta)
    (wg:partialSecondConductor T eta G)
    (hg:(PartialRep T eta G hB (unitVec 0) wg).val=Matrix.vecMulVec (unitVec 0) c.g)
    (hzero:∀ (w:partialSecondConductor T eta G) i,i∉G→T.beta (PartialRep T eta G hB (unitVec 0) w).val i=0)
    (hm:∀ i∈G,T.maskLin eta (unitVec 0) i≠0)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,(∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wg+y•restrictedSecondWord T eta G z)
    (hq:Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G))=5)
    (hker:(partialSecondSpanMap T eta G).ker=(retainedMomentMap T eta (unitVec 0) G).range)
    (hM:Function.Injective ((supportRestrict G).comp (T.maskLin eta))):False:=by
  classical
  let k:=unitVec (K:=K) 0
  let wf:=restrictedSecondWord T eta G z
  have hInj(w:partialSecondConductor T eta G)(hw:w≠0):Function.Injective (PartialRepInU T eta G hB w):=
    partialRep_word_input_injective T eta k G hB w hw hnz hm (hzero w)
  obtain ⟨R,hu1,hv1⟩:=c.jordan_common_row_relation heta he G hB a ha0 ha2 hcompat wg hg hInj hq
  obtain ⟨hJ,hbank⟩:=c.general_I4_common_zero a s k (unitVec 1) ha hs (unitVec_nonzero 0)
    G hG h3 hsub hcap hB wg wf R hframe (fun theta hfθ hgθ=>c.jordan_true_extra_probe G hB theta hfθ hgθ)
    hker hm hzero hM
  obtain ⟨i,hi⟩:=hJ
  have hiG:i∈G:=(Finset.mem_filter.mp hi).1
  have hu0:T.maskLin eta R.u i=0:=(Finset.mem_filter.mp hi).2.1
  have hv0:T.maskLin eta R.v i=0:=(Finset.mem_filter.mp hi).2.2
  have he: (K∙R.u)⊔(K∙R.v)=(dotLin (unitVec (K:=K) 1)).ker:=pair_span_eq_ann R.u R.v (unitVec 1) R.hu R.hv (unitVec_nonzero 1)
    (by simpa [unitVec,dotProduct_single_one] using hu1) (by simpa [unitVec,dotProduct_single_one] using hv1)
  have hk:unitVec (K:=K) 0∈(K∙R.u)⊔(K∙R.v):=by rw [he];change dotProduct (unitVec 1) (unitVec 0)=0;simp [unitVec,dotProduct_single_one]
  obtain ⟨u,hu,v,hv,heq⟩:=Submodule.mem_sup.mp hk
  obtain ⟨l,hl⟩:=Submodule.mem_span_singleton.mp hu
  obtain ⟨m,hm0⟩:=Submodule.mem_span_singleton.mp hv
  have hk0:unitVec (K:=K) 0=l•R.u+m•R.v:=by rw [hl,hm0,heq]
  exact hm i hiG (by rw [hk0,map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,hu0,hv0];simp)

#print axioms RegularResponseRows.jordan_general_q5_L4_terminal
end M3Atoms
