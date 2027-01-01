import RegularSpecialTwoRows
import RegularStationRulingAssembly
/-! Jordan rank-one-normal terminal: the singular binary pencil
has a nonzero first row on e1 and zero first row on e2. Thus e2's
remaining projected row is identically zero. Two distinct inputs
land at the special point, killing every exceptional right label. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def jordanAxes:Fin 2→Fin 3:=![1,2]

theorem RegularResponseRows.jordan_ruling_terminal
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta}
    (c : RegularResponseRows h eta z 1 rankOneJordanUnit)
    (heta:eta≠0) (he:Module.finrank K (T.conductorE eta)=4)
    (G:Finset I) (hG:(Gᶜ).card=4) (hB:Function.Injective (partialBetaLin T G))
    (a s:Fin 3→K) (ha:a≠0) (hs:s≠0) (ha0:a 0=0) (ha2:a 2≠0)
    (hcompat:PartialCompatModulo h eta G hB a)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ) (hcap:EvalPointCapacity T eta)
    (wg:partialSecondConductor T eta G)
    (hg:(PartialRep T eta G hB (unitVec 0) wg).val=Matrix.vecMulVec (unitVec 0) c.g)
    (hV:∀ i∉G,(T.V i).mulVec (unitVec 0)=0)
    (hgen:FixedResponderMomentGeneric T eta a (unitVec 0))
    (hm:∀ i∈G,T.maskLin eta (unitVec 0) i≠0)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•restrictedSecondWord T eta G z+y•wg)
    (hq:Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G))=5)
    (R:RegularRulingWitness T eta G hB (restrictedSecondWord T eta G z) wg a (unitVec 0) jordanAxes):False:=by
  classical
  let k:=unitVec (K:=K) 0
  let wf:=restrictedSecondWord T eta G z
  let w:=rulingWord T eta G wf wg R.b0
  let t:=R.b0 1•c.f-R.b0 0•c.g
  have ht:t≠0:=by
    intro hz;apply R.hb0
    have h0:=congrArg (fun r:Fin 3→K=>dotProduct r c.theta0) hz
    have h1:=congrArg (fun r:Fin 3→K=>dotProduct r c.theta1) hz
    simp [t,sub_dotProduct,smul_dotProduct,c.hf0,c.hf1,c.hg0,c.hg1] at h0 h1
    funext j;fin_cases j <;> simp [h0,h1]
  have hf:=c.jordan_original_special_point G hB
  have hrowF (u:Fin 3→K):Matrix.vecMul (unitVec 1) (PartialRep T eta G hB u wf).val=u 1•c.f:=by
    change Matrix.vecMul (unitVec 1) (PartialRep T eta G hB u ⟨supportRestrict G z.val,partialSecondConductor_restrict T eta G z⟩).val=_
    rw [partialRep_restrict_original_word h eta G hB u z,c.hform,Matrix.vecMul_add,Matrix.vecMul_vecMulVec,Matrix.vecMul_vecMulVec,Matrix.one_mulVec]
    have he:dotProduct (unitVec 1) ((rankOneJordanUnit (K:=K)).mulVec u)=0:=by
      rw [show (rankOneJordanUnit (K:=K))=Matrix.vecMulVec (unitVec 0) (unitVec 1) from rfl,Matrix.vecMulVec_mulVec]
      simp [unitVec,dotProduct_single_one,dotProduct_smul]
    rw [he,zero_smul,add_zero]
    simp [unitVec,dotProduct_single_one]
  have hrowW(u:Fin 3→K):Matrix.vecMul (unitVec 1) (PartialRep T eta G hB u w).val=u 1•t:=by
    change Matrix.vecMul (unitVec 1) (PartialRep T eta G hB u (R.b0 1•wf-R.b0 0•wg)).val=_
    rw [map_sub,map_smul,map_smul]
    change Matrix.vecMul (unitVec 1) (R.b0 1•(PartialRep T eta G hB u wf).val-R.b0 0•(PartialRep T eta G hB u wg).val)=_
    rw [Matrix.vecMul_sub,Matrix.vecMul_smul,Matrix.vecMul_smul,hrowF,c.jordan_partial_rowone heta he G hB a ha0 ha2 hcompat wg hg u]
    simp [t,smul_sub,smul_smul,mul_comm]
  let r2:Fin 3→K:=fun q=>(PartialRep T eta G hB (unitVec 2) w).val 2 q
  have hProd (theta:Fin 3→K):dotProduct t theta*dotProduct r2 theta=0:=by
    have hh:=R.hdet theta
    change (binaryResponseAt T eta G hB w jordanAxes theta).det=0 at hh
    have h00:binaryResponseAt T eta G hB w jordanAxes theta 0 0=dotProduct t theta:=by
      have he:=hrowW (unitVec 1)
      simp [unitVec,Matrix.single_one_vecMul,Matrix.row_apply] at he
      change dotProduct ((PartialRep T eta G hB (Pi.single 1 1) w).val.row 1) theta=_
      rwa [he]
    have h01:binaryResponseAt T eta G hB w jordanAxes theta 0 1=0:=by
      have he:=hrowW (unitVec 2)
      simp [unitVec,Matrix.single_one_vecMul,Matrix.row_apply] at he
      change dotProduct ((PartialRep T eta G hB (Pi.single 2 1) w).val.row 1) theta=0
      rw [he,zero_dotProduct]
    have h11:binaryResponseAt T eta G hB w jordanAxes theta 1 1=dotProduct r2 theta:=rfl
    rw [Matrix.det_fin_two,h00,h01,h11,zero_mul,sub_zero] at hh
    exact hh
  have hz2:r2=0:=dotProduct_product_zero_right t r2 ht hProd
  have hB2:(PartialRep T eta G hB (unitVec 2) w).val∈pointBank k:=by
    intro q
    have h1:=congrFun (hrowW (unitVec 2)) q
    have h2:=congrFun hz2 q
    refine Submodule.mem_span_singleton.mpr ⟨(PartialRep T eta G hB (unitVec 2) w).val 0 q,?_⟩
    funext p
    fin_cases p
    · simp [k,unitVec]
    · simpa [k,unitVec,Matrix.single_one_vecMul,Matrix.row_apply] using h1.symm
    · simpa [k,unitVec,r2] using h2.symm
  have hB0:(PartialRep T eta G hB k w).val∈pointBank k:=by
    change (PartialRep T eta G hB k (R.b0 1•wf-R.b0 0•wg)).val∈pointBank k
    rw [map_sub,map_smul,map_smul]
    change R.b0 1•(PartialRep T eta G hB k wf).val-R.b0 0•(PartialRep T eta G hB k wg).val∈pointBank k
    rw [hf,hg]
    apply Submodule.sub_mem
    · apply Submodule.smul_mem
      intro q
      exact Submodule.mem_span_singleton.mpr ⟨c.f q,by funext p;simp [Pi.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,k,mul_comm]⟩
    · apply Submodule.smul_mem
      intro q
      exact Submodule.mem_span_singleton.mpr ⟨c.g q,by funext p;simp [Pi.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,k,mul_comm]⟩
  have hnot:unitVec (K:=K) 2∉K∙k:=by
    intro hh
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hh
    have he:=congrFun ht 2
    simp [k,unitVec] at he
  have hGroup(i:G)(hb:partialWordVector T eta G wf wg i≠0):(T.W i.val).mulVec a∈K∙k:=by
    rcases R.hR i with hL|hB0'
    · exact hL
    · have hwi:w.val i=0:=rulingWord_eval_zero T eta G wf wg R.b0 i hB0'
      have hVi:=c.special_two_rows_inactive_literal heta G hB a k (unitVec_nonzero 0) hgen w R.hi k (unitVec 2) (unitVec_nonzero 0) hnot hB0 hB2 i hwi
      have he:=c.partial_special_projective_values G hB k k wf wg hf hg i
      rw [hVi,map_zero] at he
      exact False.elim (hb ((smul_eq_zero.mp he).resolve_left (hm i.val i.property)))
  exact c.q5_I4_projected_common_left_impossible heta G hG hB a s k k k ha hs (unitVec_nonzero 0) (unitVec_nonzero 0) h3 hsub hcap wf wg hf hg hV hgen hframe hq hGroup

#print axioms RegularResponseRows.jordan_ruling_terminal
end M3Atoms
