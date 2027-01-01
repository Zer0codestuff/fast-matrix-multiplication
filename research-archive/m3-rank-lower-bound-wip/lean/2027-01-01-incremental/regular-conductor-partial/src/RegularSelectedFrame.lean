import RegularSpecialPairCompat
import RegularQLRank
/-! In low punctured dimension exactly two the two special response
words span solely by their distinct f,g responses. No full partial
compatibility or high-dimensional point-image classification needed. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem RegularResponseRows.selected_frame_of_dim_two
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {X Y:Matrix (Fin 3) (Fin 3) K} (c:RegularResponseRows h eta z X Y)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G)) (j:Fin 3)
    (ht:Module.finrank K (partialSecondConductor T eta G)=2)
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB (unitVec j) wf).val=Matrix.vecMulVec (unitVec j) c.f)
    (hg:(PartialRep T eta G hB (unitVec j) wg).val=Matrix.vecMulVec (unitVec j) c.g):
    ∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg:=by
  let L:(Fin 2→K)→ₗ[K]partialSecondConductor T eta G:={
    toFun x:=x 0•wf+x 1•wg
    map_add' x y:=by simp [Pi.add_apply,add_smul];abel
    map_smul' t x:=by simp [Pi.smul_apply,smul_eq_mul,smul_add,smul_smul] }
  have hi:Function.Injective L:=by
    intro x y he
    have hh:=congrArg (fun w:partialSecondConductor T eta G=>(PartialRep T eta G hB (unitVec j) w).val) he
    change (PartialRep T eta G hB (unitVec j) (x 0•wf+x 1•wg)).val=
      (PartialRep T eta G hB (unitVec j) (y 0•wf+y 1•wg)).val at hh
    rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul] at hh
    change x 0•(PartialRep T eta G hB (unitVec j) wf).val+x 1•(PartialRep T eta G hB (unitVec j) wg).val=
      y 0•(PartialRep T eta G hB (unitVec j) wf).val+y 1•(PartialRep T eta G hB (unitVec j) wg).val at hh
    rw [hf,hg] at hh
    funext p
    have h0:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>(M.mulVec c.theta0) j) hh
    have h1:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>(M.mulVec c.theta1) j) hh
    fin_cases p
    · simpa [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,c.hf0,c.hg0,op_smul_eq_smul,
        unitVec,Pi.smul_apply,Pi.single_apply] using h0
    · simpa [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,c.hf1,c.hg1,op_smul_eq_smul,
        unitVec,Pi.smul_apply,Pi.single_apply] using h1
  have hs:Function.Surjective L:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,ht])).mp hi
  intro w
  obtain ⟨x,hx⟩:=hs w
  exact ⟨x 0,x 1,hx.symm⟩

theorem selected_frame_beta_omitted_zero
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (k r s:Fin 3→K)
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB k wf).val=Matrix.vecMulVec k r)
    (hg:(PartialRep T eta G hB k wg).val=Matrix.vecMulVec k s)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (hV:∀ i∉G,(T.V i).mulVec k=0):
    ∀ w:partialSecondConductor T eta G,∀ i∉G,T.beta (PartialRep T eta G hB k w).val i=0:=by
  intro w i hi
  obtain ⟨x,y,rfl⟩:=hframe w
  rw [map_add,map_smul,map_smul]
  change T.beta (x•(PartialRep T eta G hB k wf).val+y•(PartialRep T eta G hB k wg).val) i=0
  rw [hf,hg]
  change tracePairLin (x•Matrix.vecMulVec k r+y•Matrix.vecMulVec k s) (T.V i)=0
  rw [show tracePairLin (x•Matrix.vecMulVec k r+y•Matrix.vecMulVec k s) (T.V i)=
      tracePairLin (T.V i) (x•Matrix.vecMulVec k r+y•Matrix.vecMulVec k s) by
        change Matrix.trace ((x•Matrix.vecMulVec k r+y•Matrix.vecMulVec k s)*T.V i)=_
        exact Matrix.trace_mul_comm _ _,
    map_add,map_smul,map_smul,tracePairLin_outer,tracePairLin_outer,←Matrix.dotProduct_mulVec,←Matrix.dotProduct_mulVec,hV i hi]
  simp

#print axioms RegularResponseRows.selected_frame_of_dim_two
#print axioms selected_frame_beta_omitted_zero
end M3Atoms
