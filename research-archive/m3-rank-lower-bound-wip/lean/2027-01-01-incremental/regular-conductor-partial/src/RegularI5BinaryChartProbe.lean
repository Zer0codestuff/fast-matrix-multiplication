import RegularI5BinaryFullProbe
/-! In both regular gauges the true response has binary unit at
theta0 and zero at theta1. The q6 rank-two projected pair forces the
other word's binary matrix at theta1 to be invertible. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.semi_true_binary_values
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G)):
    binaryResponseAt T eta G hB (restrictedSecondWord T eta G z) semiAxes c.theta0=1∧
    binaryResponseAt T eta G hB (restrictedSecondWord T eta G z) semiAxes c.theta1=0:=by
  constructor <;> ext p q
  · change ((PartialRep T eta G hB (unitVec (semiAxes q)) (restrictedSecondWord T eta G z)).val.mulVec c.theta0) (semiAxes p)=_
    rw [show (restrictedSecondWord T eta G z)=⟨supportRestrict G z.val,partialSecondConductor_restrict T eta G z⟩ from rfl,
      partialRep_restrict_original_word h,c.hform,Matrix.add_mulVec,Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec,
      c.hf0,c.hg0,op_smul_eq_smul,op_smul_eq_smul,one_smul,zero_smul,add_zero]
    fin_cases p <;>fin_cases q <;> simp [regularSemiPlane,rankOneDiagonalUnit,semiAxes,unitVec,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_single_one,Matrix.col_apply,Matrix.diagonal_apply]
  · change ((PartialRep T eta G hB (unitVec (semiAxes q)) (restrictedSecondWord T eta G z)).val.mulVec c.theta1) (semiAxes p)=_
    rw [show (restrictedSecondWord T eta G z)=⟨supportRestrict G z.val,partialSecondConductor_restrict T eta G z⟩ from rfl,
      partialRep_restrict_original_word h,c.hform,Matrix.add_mulVec,Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec,
      c.hf1,c.hg1,op_smul_eq_smul,op_smul_eq_smul,zero_smul,one_smul,zero_add]
    fin_cases p <;>fin_cases q <;> simp [rankOneDiagonalUnit,semiAxes,unitVec,Matrix.mulVec_single_one,Matrix.col_apply,Matrix.diagonal_apply]

theorem RegularResponseRows.jordan_true_binary_values
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z 1 rankOneJordanUnit)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G)):
    binaryResponseAt T eta G hB (restrictedSecondWord T eta G z) jordanAxes c.theta0=1∧
    binaryResponseAt T eta G hB (restrictedSecondWord T eta G z) jordanAxes c.theta1=0:=by
  constructor <;>ext p q
  · change ((PartialRep T eta G hB (unitVec (jordanAxes q)) (restrictedSecondWord T eta G z)).val.mulVec c.theta0) (jordanAxes p)=_
    rw [c.jordan_true_probe_eval G hB,c.hf0,c.hg0,one_smul,zero_smul,add_zero]
    fin_cases p <;>fin_cases q <;>simp [jordanAxes,unitVec,Matrix.one_apply]
  · change ((PartialRep T eta G hB (unitVec (jordanAxes q)) (restrictedSecondWord T eta G z)).val.mulVec c.theta1) (jordanAxes p)=_
    rw [c.jordan_true_probe_eval G hB,c.hf1,c.hg1,zero_smul,one_smul,zero_add]
    fin_cases p <;>fin_cases q <;>simp [jordanAxes,unitVec,Pi.smul_apply]

theorem RegularResponseRows.semi_q6_nonzero_word_has_binary_regular_probe
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit) (heta:eta≠0)
    (he:Module.finrank K (T.conductorE eta)=4) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (hmask:∀ i∉G,T.maskLin eta (unitVec 2) i=0)
    (hzero:∀ w:partialSecondConductor T eta G,∀ i∉G,T.beta (PartialRep T eta G hB (unitVec 2) w).val i=0)
    (wf:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec 2) wf).val=Matrix.vecMulVec (unitVec 2) c.f)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•restrictedSecondWord T eta G z)
    (hl:Module.finrank K (partialSecondResponseSpace T eta G hB)=6)
    (w:partialSecondConductor T eta G) (hw:w≠0)
    (hdet:∀ theta,(binaryResponseAt T eta G hB w semiAxes theta).det=0):False:=by
  let wg:=restrictedSecondWord T eta G z
  have hg:=c.semi_original_special_point G hB
  have hth:c.theta1∉K∙eta:=by
    intro ht
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp ht
    have hh:=congrArg (dotProduct c.g) ht
    rw [dotProduct_smul,c.hgeta,smul_zero,c.hg1] at hh
    exact zero_ne_one hh
  have hR:=c.semi_full_projected_probe_rank heta he G hB hmask hzero wf wg hf hg hframe hl c.theta1 hth
  obtain ⟨h0,h1⟩:=c.semi_true_binary_values G hB
  have hF0(r:Fin 2):((PartialRep T eta G hB (unitVec 2) wf).val.mulVec c.theta1) (semiAxes r)=0:=by
    rw [hf,Matrix.vecMulVec_mulVec,c.hf1,op_smul_eq_smul,zero_smul]
    rfl
  have hG0(r:Fin 2):((PartialRep T eta G hB (unitVec 2) wg).val.mulVec c.theta1) (semiAxes r)=0:=by
    rw [hg,Matrix.vecMulVec_mulVec,c.hg1,op_smul_eq_smul,one_smul]
    fin_cases r <;> simp [semiAxes,unitVec]
  have hOther:=binary_full_probe_first_det_ne_zero T eta G hB semiAxes
    (by intro i j hij;fin_cases i <;>fin_cases j <;> simp_all [semiAxes]) 2
    (by intro i;fin_cases i <;>decide) wf wg c.theta1 h1 hG0 hF0 hR
  apply binary_full_two_word_det T eta G hB semiAxes wg wf c.theta0 c.theta1 (by rw [h0,Matrix.det_one];exact one_ne_zero) h1 hOther w hw _ hdet
  intro u
  obtain ⟨x,y,hu⟩:=hframe u
  exact ⟨y,x,hu.trans (add_comm _ _)⟩

theorem RegularResponseRows.jordan_q6_nonzero_word_has_binary_regular_probe
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z 1 rankOneJordanUnit) (heta:eta≠0)
    (he:Module.finrank K (T.conductorE eta)=4) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (hmask:∀ i∉G,T.maskLin eta (unitVec 0) i=0)
    (hzero:∀ w:partialSecondConductor T eta G,∀ i∉G,T.beta (PartialRep T eta G hB (unitVec 0) w).val i=0)
    (wg:partialSecondConductor T eta G)
    (hg:(PartialRep T eta G hB (unitVec 0) wg).val=Matrix.vecMulVec (unitVec 0) c.g)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•restrictedSecondWord T eta G z+y•wg)
    (hl:Module.finrank K (partialSecondResponseSpace T eta G hB)=6)
    (w:partialSecondConductor T eta G) (hw:w≠0)
    (hdet:∀ theta,(binaryResponseAt T eta G hB w jordanAxes theta).det=0):False:=by
  let wf:=restrictedSecondWord T eta G z
  have hf:=c.jordan_original_special_point G hB
  have hth:c.theta1∉K∙eta:=by
    intro ht
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp ht
    have hh:=congrArg (dotProduct c.g) ht
    rw [dotProduct_smul,c.hgeta,smul_zero,c.hg1] at hh
    exact zero_ne_one hh
  have hR:=c.jordan_full_projected_probe_rank heta he G hB hmask hzero wg hg hframe hl c.theta1 hth
  obtain ⟨h0,h1⟩:=c.jordan_true_binary_values G hB
  have hF0(r:Fin 2):((PartialRep T eta G hB (unitVec 0) wf).val.mulVec c.theta1) (jordanAxes r)=0:=by
    rw [hf,Matrix.vecMulVec_mulVec,c.hf1,op_smul_eq_smul,zero_smul]
    rfl
  have hG0(r:Fin 2):((PartialRep T eta G hB (unitVec 0) wg).val.mulVec c.theta1) (jordanAxes r)=0:=by
    rw [hg,Matrix.vecMulVec_mulVec,c.hg1,op_smul_eq_smul,one_smul]
    fin_cases r <;> simp [jordanAxes,unitVec]
  have hOther:=binary_full_probe_other_det_ne_zero T eta G hB jordanAxes
    (by intro i j hij;fin_cases i <;>fin_cases j <;> simp_all [jordanAxes]) 0
    (by intro i;fin_cases i <;>decide) wf wg c.theta1 h1 hF0 hG0 hR
  exact binary_full_two_word_det T eta G hB jordanAxes wf wg c.theta0 c.theta1 (by rw [h0,Matrix.det_one];exact one_ne_zero) h1 hOther w hw hframe hdet

#print axioms RegularResponseRows.semi_q6_nonzero_word_has_binary_regular_probe
#print axioms RegularResponseRows.jordan_q6_nonzero_word_has_binary_regular_probe
end M3Atoms
