import RegularQ5CommonZero
/-! Jordan common-zero labels are impossible: the relation input
plane is exactly coordinate-1 zero, and contains the distinguished
mask e0. The correct nonzero native probe is e1. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.jordan_true_extra_probe
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta}
    (c : RegularResponseRows h eta z 1 rankOneJordanUnit) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (theta:Fin 3→K) (hf:dotProduct c.f theta=0) (hg:dotProduct c.g theta=1) :
    (PartialRep T eta G hB (unitVec 1) (restrictedSecondWord T eta G z)).val.mulVec theta=unitVec 0:=by
  change (PartialRep T eta G hB (unitVec 1) ⟨supportRestrict G z.val,partialSecondConductor_restrict T eta G z⟩).val.mulVec theta=_
  rw [partialRep_restrict_original_word,c.hform,Matrix.add_mulVec,Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec,hf,hg,op_smul_eq_smul,op_smul_eq_smul,zero_smul,one_smul,zero_add]
  simp [rankOneJordanUnit,Matrix.vecMulVec_mulVec,unitVec,dotProduct_single_one,op_smul_eq_smul]
  all_goals first | exact h | (funext p; simp [Matrix.col_apply,Matrix.vecMulVec_apply])

theorem RegularResponseRows.jordan_common_zero_impossible
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta}
    (c : RegularResponseRows h eta z 1 rankOneJordanUnit)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G)) (a theta:Fin 3→K) (ha:a≠0)
    (wg:partialSecondConductor T eta G)
    (R:RegularCommonRowRelation T eta G hB wg (restrictedSecondWord T eta G z) c.f)
    (hu1:R.u 1=0) (hv1:R.v 1=0)
    (hf:dotProduct c.f theta=0) (hg:dotProduct c.g theta=1)
    (L:(dotLin a).ker→ₗ[K](Fin 3→K))
    (hL:∀ v:(dotLin a).ker,∀ i:G,T.maskLin eta R.u i.val*T.alpha (Matrix.vecMulVec theta v.val) i.val=
        T.maskLin eta (unitVec 0) i.val*T.maskLin eta (L v) i.val)
    (hm:∀ i∈G,T.maskLin eta (unitVec 0) i≠0)
    (hzero:∀ w:partialSecondConductor T eta G,∀ i∉G,T.beta (PartialRep T eta G hB (unitVec 0) w).val i=0)
    (hA:∀ v:(dotLin a).ker,∀ i∉G,T.alpha (Matrix.vecMulVec theta v.val) i=0) : False:=by
  classical
  obtain ⟨hJ,hbank⟩:=q5_common_zero_nonempty_and_bank h eta a (unitVec 0) theta c.f ha (unitVec_nonzero 0) G hB wg (restrictedSecondWord T eta G z) R L hL hm hzero hA (unitVec 1) (c.jordan_true_extra_probe G hB theta hf hg)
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

#print axioms RegularResponseRows.jordan_common_zero_impossible
end M3Atoms
