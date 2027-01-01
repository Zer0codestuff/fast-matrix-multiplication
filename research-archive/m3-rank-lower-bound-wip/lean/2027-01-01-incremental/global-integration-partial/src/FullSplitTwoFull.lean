import ExactSplitOrthogonality
import SplitPermutation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Exact 27-rank split saturation cannot contain two full middle
factors. Orthogonality of the saturated identity summands forces a
cross W_j U_i to vanish although both factors are invertible. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation Module
variable {K I:Type*} [Field K] [Fintype I]

theorem matrix_left_right_cancel
    {L M N R:Type*} [Fintype L] [Fintype M] [Fintype N] [Fintype R]
    (A:Matrix L M K) (B:Matrix N R K)
    (hA:Function.Injective A.mulVecLin) (hB:Function.Surjective B.mulVecLin)
    (X Y:Matrix M N K) (h:A*X*B=A*Y*B) : X=Y := by
  apply Matrix.mulVecLin_injective
  apply LinearMap.ext
  intro v
  obtain ⟨z,hz⟩:=hB v
  have hh:=LinearMap.congr_fun (congrArg Matrix.mulVecLin h) z
  simp only [Matrix.mulVecLin_mul,LinearMap.comp_apply,hz] at hh
  exact hA hh

theorem full_rank_three_det_ne_zero (A:Matrix (Fin 3) (Fin 3) K)
    (h:A.rank=3) : A.det≠0 := by
  classical
  have hR:Module.finrank K A.mulVecLin.range=3:=by rw [Matrix.finrank_range_mulVecLin,h]
  have hRtop:A.mulVecLin.range=⊤:=Submodule.eq_top_of_finrank_eq (by simpa using hR)
  have hsurj:=LinearMap.range_eq_top.mp hRtop
  have hinj:Function.Injective A.mulVecLin:=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)).mpr hsurj
  intro hz
  obtain ⟨v,hv,hv0⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hz
  exact hv (hinj (by simpa using hv0))

abbrev ThreeSplitIndex:=Fin 3×Fin 3×Fin 3

theorem splitLeft_injective_of_nonzero
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (i:I)
    (hW:T.W i≠0) : Function.Injective (T.splitLeft i).mulVecLin := by
  classical
  have hex:∃ s p:Fin 3,T.W i s p≠0 := by
    by_contra! h
    apply hW
    ext s p
    exact h s p
  obtain ⟨s,p,hsp⟩:=hex
  intro x y he
  funext q
  have hh:=congrFun he (p,q,s)
  change ((T.splitLeft i).mulVec x) (p,q,s)=((T.splitLeft i).mulVec y) (p,q,s) at hh
  simp [MatrixTape.splitLeft,Matrix.mulVec,dotProduct,ite_mul] at hh
  exact hh.resolve_right hsp

theorem splitRight_surjective_of_nonzero
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (i:I)
    (hU:T.U i≠0) : Function.Surjective (T.splitRight i).mulVecLin := by
  classical
  have hex:∃ p q:Fin 3,T.U i p q≠0 := by
    by_contra! h
    apply hU
    ext p q
    exact h p q
  obtain ⟨p,q,hpq⟩:=hex
  intro v
  let z:ThreeSplitIndex→K:=fun x=>if x.1=p ∧ x.2.1=q then v x.2.2/(T.U i p q) else 0
  refine ⟨z,?_⟩
  funext s
  change ∑ x:ThreeSplitIndex,(T.splitRight i) s x*z x=v s
  rw [Finset.sum_eq_single (p,q,s)]
  · simp [MatrixTape.splitRight,z]
    field_simp [hpq]
  · intro x hx hne
    by_cases h:x.1=p ∧ x.2.1=q
    · have hxs:x.2.2≠s := by
        intro he
        apply hne
        exact Prod.ext h.1 (Prod.ext h.2 he)
      simp [MatrixTape.splitRight,z,h,hxs,Ne.symm hxs]
    · simp [z,h]
  · simp

theorem splitRight_splitLeft_mul
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (i j:I) :
    T.splitRight i*T.splitLeft j=T.W j*T.U i := by
  ext s q
  simp [Matrix.mul_apply,MatrixTape.splitLeft,MatrixTape.splitRight,Fintype.sum_prod_type,ite_mul,mul_ite,mul_comm]

theorem saturated_split_no_two_full_middle
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (hU:∀ i,T.U i≠0) (hW:∀ i,T.W i≠0) (hr:∑ i,(T.V i).rank≤27)
    (i j:I) (hij:i≠j) (hi:(T.V i).rank=3) (hj:(T.V j).rank=3) : False := by
  classical
  let G:I→Matrix ThreeSplitIndex ThreeSplitIndex K:=
    fun i=>T.splitLeft i*T.V i*T.splitRight i
  let f:I→(ThreeSplitIndex→K)→ₗ[K](ThreeSplitIndex→K):=fun i=>(G i).mulVecLin
  have hfSum:∑ i,f i=LinearMap.id := by
    apply LinearMap.ext
    intro x
    have hh:=congrArg (fun M:Matrix ThreeSplitIndex ThreeSplitIndex K=>M.mulVec x) hT.split_sum_eq_one
    simpa [f,G,LinearMap.sum_apply,Matrix.sum_mulVec,Matrix.mul_assoc] using hh
  have hfRank:∑ i,Module.finrank K (f i).range≤Module.finrank K (ThreeSplitIndex→K) := by
    rw [Module.finrank_fintype_fun_eq_card]
    change ∑ i,Module.finrank K (G i).mulVecLin.range≤Fintype.card ThreeSplitIndex
    simp only [Matrix.finrank_range_mulVecLin,Fintype.card_prod,Fintype.card_fin]
    exact (Finset.sum_le_sum (fun i _=>(Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))).trans hr
  obtain ⟨hId,hOrth⟩:=exact_rank_sum_projections f hfSum hfRank
  have hAi (i:I):Function.Injective (T.splitLeft i).mulVecLin:=splitLeft_injective_of_nonzero T i (hW i)
  have hBi (i:I):Function.Surjective (T.splitRight i).mulVecLin:=splitRight_surjective_of_nonzero T i (hU i)
  have hSelf (i:I):(T.V i*(T.splitRight i*T.splitLeft i))*T.V i=T.V i := by
    have he:G i*G i=G i := by
      apply Matrix.mulVecLin_injective
      rw [Matrix.mulVecLin_mul]
      exact hId i
    apply matrix_left_right_cancel (T.splitLeft i) (T.splitRight i) (hAi i) (hBi i)
    simpa only [G,Matrix.mul_assoc] using he
  have hCross:(T.V i*(T.splitRight i*T.splitLeft j))*T.V j=0 := by
    have he:G i*G j=0 := by
      apply Matrix.mulVecLin_injective
      rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_zero]
      exact hOrth i j hij
    apply matrix_left_right_cancel (T.splitLeft i) (T.splitRight j) (hAi i) (hBi j)
    simpa only [G,Matrix.mul_assoc,Matrix.zero_mul,Matrix.mul_zero] using he
  have hVi:=full_rank_three_det_ne_zero (T.V i) hi
  have hVj:=full_rank_three_det_ne_zero (T.V j) hj
  have hWj:(T.W j).det≠0 := by
    intro hz
    have hh:=congrArg Matrix.det (hSelf j)
    rw [splitRight_splitLeft_mul] at hh
    simp [Matrix.det_mul,hz] at hh
    exact hVj hh.symm
  have hUi:(T.U i).det≠0 := by
    intro hz
    have hh:=congrArg Matrix.det (hSelf i)
    rw [splitRight_splitLeft_mul] at hh
    simp [Matrix.det_mul,hz] at hh
    exact hVi hh.symm
  have hh:=congrArg Matrix.det hCross
  rw [splitRight_splitLeft_mul] at hh
  simp only [Matrix.det_mul,Matrix.det_zero] at hh
  exact mul_ne_zero (mul_ne_zero hVi (mul_ne_zero hWj hUi)) hVj (by simpa [mul_assoc,mul_comm,mul_left_comm] using hh)

#print axioms matrix_left_right_cancel
#print axioms splitLeft_injective_of_nonzero
#print axioms splitRight_surjective_of_nonzero
#print axioms splitRight_splitLeft_mul
#print axioms saturated_split_no_two_full_middle
end M3Integration
