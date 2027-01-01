import RegularI5OmittedUSelector
import RegularI5CommonImageRows
import RegularI5ProjectedContraction
/-! If the projected common-image contraction has rank at most one,
every active retained literal W row belongs to one fixed ray.
Independent omitted U factors allow the same conclusion for each
omitted label whose beta coefficient is active somewhere. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem semi_projected_contract_generator
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I)
    (wf wg:partialSecondConductor T eta G) (q t:Fin 2→K) (i:G):
    projectedContract q t (responseDropPair semiAxes wf wg (partialSecondSpanMap T eta G (Pi.single i 1)))=
      (t 0*wf.val i+t 1*wg.val i)•Matrix.vecMul (binaryInputLift semiAxes q) (T.W i.val):=by
  classical
  have hS (w:partialSecondConductor T eta G):
      partialSecondSpanMap T eta G (Pi.single i 1) w=w.val i•T.W i.val:=by
    change (∑ j:G,((Pi.single i 1:G→K) j*w.val j)•T.W j.val)=_
    simp [Pi.single_apply,ite_mul]
  funext j
  change (∑ p:Fin 2,∑ r:Fin 2,q p*t r*(partialSecondSpanMap T eta G (Pi.single i 1) (twoWordFrame wf wg r) (semiAxes p) j))=_
  simp only [Fin.sum_univ_two,hS,Matrix.smul_apply,smul_eq_mul,twoWordFrame,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
    semiAxes,Matrix.vecMul,dotProduct,Fin.sum_univ_three,Pi.smul_apply]
  have hq:=semi_binary_lift_data q
  simp only [semiAxes] at hq
  rw [hq.1,hq.2.1,hq.2.2,zero_mul,add_zero]
  ring

theorem semi_projected_response_scalar
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (wf wg:partialSecondConductor T eta G)
    (q t:Fin 2→K) (u theta:Fin 3→K):
    projectedPairScalar q t (projectedResponsePair semiAxes wf wg (partialSecondResponse T eta G hB u theta))=
      dotProduct (binaryInputLift semiAxes q)
        ((PartialRep T eta G hB u (t 0•wf+t 1•wg)).val.mulVec theta):=by
  rw [map_add,map_smul,map_smul]
  change _=dotProduct _ ((t 0•(PartialRep T eta G hB u wf).val+t 1•(PartialRep T eta G hB u wg).val).mulVec theta)
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,dotProduct_smul]
  change (∑ p:Fin 2,∑ r:Fin 2,q p*t r*
    ((PartialRep T eta G hB u (twoWordFrame wf wg r)).val.mulVec theta) (semiAxes p))=_
  simp only [Fin.sum_univ_two,Fin.sum_univ_three,dotProduct,twoWordFrame,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
    semiAxes,Pi.smul_apply,smul_eq_mul]
  have hq:=semi_binary_lift_data q
  simp only [semiAxes] at hq
  rw [hq.1,hq.2.1,hq.2.2,zero_mul,zero_mul]
  ring

theorem projected_contract_retained_rows
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I)
    (wf wg:partialSecondConductor T eta G) (q t:Fin 2→K)
    (p:Fin 3→K)
    (hL:((((partialSecondSpanMap T eta G).range.map (responseDropPair semiAxes wf wg)).map (projectedContract q t)))≤K∙p):
    ∀ i:G,(t 0*wf.val i+t 1*wg.val i)≠0→Matrix.vecMul (binaryInputLift semiAxes q) (T.W i.val)∈K∙p:=by
  intro i hi
  have hMem:projectedContract q t (responseDropPair semiAxes wf wg (partialSecondSpanMap T eta G (Pi.single i 1)))∈K∙p:=
    hL ⟨_,⟨_,⟨_,rfl⟩,rfl⟩,rfl⟩
  rw [semi_projected_contract_generator] at hMem
  have hh:=(K∙p).smul_mem (t 0*wf.val i+t 1*wg.val i)⁻¹ hMem
  rwa [smul_smul,inv_mul_cancel₀ hi,one_smul] at hh

theorem omitted_active_thin_row_propagation
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta q p:Fin 3→K) (G:Finset I) (hG:Gᶜ.card=5)
    (hU:Module.finrank K (labelSpan (K:=K) T.U Gᶜ)=5)
    (hB:Function.Injective (partialBetaLin T G)) (w:partialSecondConductor T eta G)
    (hRet:∀ i:G,w.val i≠0→Matrix.vecMul q (T.W i.val)∈K∙p)
    (hAnn:∀ u:Fin 3→K,Matrix.vecMul q (PartialRep T eta G hB u w).val=0):
    ∀ i∉G,(∃ u:Fin 3→K,T.beta (PartialRep T eta G hB u w).val i≠0)→Matrix.vecMul q (T.W i)∈K∙p:=by
  classical
  intro i hi ⟨u,hu⟩
  let B:=(PartialRep T eta G hB u w).val
  obtain ⟨A,hA⟩:=fixed_I5_omitted_alpha_dual T G hG hU ⟨i,Finset.mem_compl.mpr hi⟩
  have hNative:=congrArg (Matrix.vecMul q) (h.mul_eq A B)
  rw [←Matrix.vecMul_vecMul,hAnn u,Matrix.zero_vecMul,Matrix.vecMul_sum] at hNative
  simp_rw [Matrix.vecMul_smul] at hNative
  let y:I→Fin 3→K:=fun j=>(T.alpha A j*T.beta B j)•Matrix.vecMul q (T.W j)
  have hy:∑ j,y j=0:=hNative
  have hRest:∑ j∈Finset.univ.erase i,y j∈K∙p:=by
    apply Submodule.sum_mem
    intro j hj
    have hne:j≠i:=(Finset.mem_erase.mp hj).1
    by_cases hJ:j∈G
    · by_cases hw:w.val ⟨j,hJ⟩=0
      · change (T.alpha A j*T.beta B j)•Matrix.vecMul q (T.W j)∈_
        rw [show T.beta B j=T.maskLin eta u j*w.val ⟨j,hJ⟩ from partialRep_beta T eta G hB u w ⟨j,hJ⟩,hw,mul_zero,mul_zero,zero_smul]
        exact Submodule.zero_mem _
      · exact (K∙p).smul_mem _ (hRet ⟨j,hJ⟩ hw)
    · have hJ0:T.alpha A j=0:=by
        have hh:=hA ⟨j,Finset.mem_compl.mpr hJ⟩
        rw [if_neg (fun he=>hne (congrArg Subtype.val he))] at hh
        exact hh
      change (T.alpha A j*T.beta B j)•Matrix.vecMul q (T.W j)∈_
      rw [hJ0,zero_mul,zero_smul];exact Submodule.zero_mem _
  have hI0:T.alpha A i=1:=by simpa using hA ⟨i,Finset.mem_compl.mpr hi⟩
  -- Explicit total sum yields the isolated coefficient in the ray.
  have he:∑ j∈Finset.univ.erase i,y j+y i=0:=by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    exact hy
  have hYi:y i∈K∙p:=by
    have hh:y i=-(∑ j∈Finset.univ.erase i,y j):=eq_neg_of_add_eq_zero_right he
    rw [hh];exact (K∙p).neg_mem hRest
  change (T.alpha A i*T.beta B i)•Matrix.vecMul q (T.W i)∈_ at hYi
  rw [hI0,one_mul] at hYi
  have hh:=(K∙p).smul_mem (T.beta B i)⁻¹ hYi
  rwa [smul_smul,inv_mul_cancel₀ hu,one_smul] at hh

#print axioms semi_projected_contract_generator
#print axioms semi_projected_response_scalar
#print axioms omitted_active_thin_row_propagation
end M3Atoms
