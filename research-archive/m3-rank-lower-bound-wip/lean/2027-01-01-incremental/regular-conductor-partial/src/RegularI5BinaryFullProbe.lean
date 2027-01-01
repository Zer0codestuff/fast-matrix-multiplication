import RegularI5FixedR2Projection
import RegularI5StationOnly
import RegularBinaryRankOne
/-! Full projected q6 response at a silent true-word probe forces the
other binary response to be nonsingular. Split the input into two
binary unit coordinates and the omitted special coordinate. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def binaryInputLift (axes:Fin 2→Fin 3) : (Fin 2→K)→ₗ[K](Fin 3→K) where
  toFun x:=x 0•unitVec (axes 0)+x 1•unitVec (axes 1)
  map_add' x y:=by simp [Pi.add_apply,add_smul];abel
  map_smul' t x:=by simp [Pi.smul_apply,smul_eq_mul,smul_add,smul_smul]

theorem binaryInputLift_coords (axes:Fin 2→Fin 3) (hi:Function.Injective axes)
    (x:Fin 2→K) (p:Fin 2): binaryInputLift axes x (axes p)=x p:=by
  have hn:axes 0≠axes 1:=fun h=>(by decide : (0:Fin 2)≠1) (hi h)
  fin_cases p <;>simp [binaryInputLift,unitVec,Pi.single_apply,hn,Ne.symm hn]

theorem binaryInputLift_response
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (axes:Fin 2→Fin 3)
    (w:partialSecondConductor T eta G) (theta:Fin 3→K) (x:Fin 2→K) (p:Fin 2):
    ((binaryResponseAt T eta G hB w axes theta).mulVec x) p=
      ((PartialRep T eta G hB (binaryInputLift axes x) w).val.mulVec theta) (axes p):=by
  let L:=((rightApply (S:=Fin 3) eta).ker).subtype.comp (PartialRepInU T eta G hB w)
  change _=((L (binaryInputLift axes x)).mulVec theta) (axes p)
  rw [show binaryInputLift axes x=x 0•unitVec (axes 0)+x 1•unitVec (axes 1) from rfl,
    map_add,map_smul,map_smul,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec]
  simp [binaryResponseAt,Matrix.mulVec,dotProduct,Fin.sum_univ_two,L,PartialRepInU,
    Matrix.add_apply,Matrix.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,mul_comm,mul_left_comm,mul_assoc]

theorem binary_full_probe_other_det_ne_zero
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (axes:Fin 2→Fin 3)
    (hi:Function.Injective axes) (j:Fin 3) (hj:∀ p,axes p≠j)
    (wf wg:partialSecondConductor T eta G) (theta:Fin 3→K)
    (hf:(binaryResponseAt T eta G hB wf axes theta)=0)
    (hf0:∀ p,((PartialRep T eta G hB (unitVec j) wf).val.mulVec theta) (axes p)=0)
    (hg0:∀ p,((PartialRep T eta G hB (unitVec j) wg).val.mulVec theta) (axes p)=0)
    (hr:2≤Module.finrank K ((pairDropRows axes).comp (partialProbePairAt T eta G hB wf wg theta)).range):
    (binaryResponseAt T eta G hB wg axes theta).det≠0:=by
  intro hd
  let A:=binaryResponseAt T eta G hB wg axes theta
  let F:=(pairDropRows axes).comp (partialProbePairAt T eta G hB wf wg theta)
  have hAn:=binary_det_zero_rank_le_one A hd
  have hK:=A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hK
  have hK0:A.mulVecLin.ker≠⊥:=by
    intro he
    rw [he,finrank_bot] at hK
    omega
  obtain ⟨x,hx,hx0⟩:=(Submodule.ne_bot_iff _).mp hK0
  have hFker:Module.finrank K F.ker≤1:=by
    have hh:=F.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    change 2≤Module.finrank K F.range at hr
    omega
  have hbase:unitVec (K:=K) j∈F.ker:=by
    apply LinearMap.mem_ker.mpr
    ext p q
    fin_cases q
    · exact hf0 p
    · exact hg0 p
  have hEq:K∙unitVec j=F.ker:=Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hbase) (by rwa [finrank_span_singleton (unitVec_nonzero j)])
  have hlift:binaryInputLift axes x∈F.ker:=by
    apply LinearMap.mem_ker.mpr
    ext p q
    fin_cases q
    · change ((PartialRep T eta G hB (binaryInputLift axes x) wf).val.mulVec theta) (axes p)=0
      rw [←binaryInputLift_response,hf,Matrix.zero_mulVec]
      rfl
    · change ((PartialRep T eta G hB (binaryInputLift axes x) wg).val.mulVec theta) (axes p)=0
      rw [←binaryInputLift_response]
      exact congrFun (LinearMap.mem_ker.mp hx) p
  rw [←hEq] at hlift
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hlift
  apply hx0
  funext p
  have hh:=congrFun ht (axes p)
  rw [binaryInputLift_coords axes hi] at hh
  simpa [unitVec,Pi.single_apply,Pi.smul_apply,hj p] using hh.symm

theorem binary_full_probe_first_det_ne_zero
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (axes:Fin 2→Fin 3)
    (hi:Function.Injective axes) (j:Fin 3) (hj:∀ p,axes p≠j)
    (wf wg:partialSecondConductor T eta G) (theta:Fin 3→K)
    (hf:(binaryResponseAt T eta G hB wg axes theta)=0)
    (hf0:∀ p,((PartialRep T eta G hB (unitVec j) wg).val.mulVec theta) (axes p)=0)
    (hg0:∀ p,((PartialRep T eta G hB (unitVec j) wf).val.mulVec theta) (axes p)=0)
    (hr:2≤Module.finrank K ((pairDropRows axes).comp (partialProbePairAt T eta G hB wf wg theta)).range):
    (binaryResponseAt T eta G hB wf axes theta).det≠0:=by
  intro hd
  let A:=binaryResponseAt T eta G hB wf axes theta
  let F:=(pairDropRows axes).comp (partialProbePairAt T eta G hB wf wg theta)
  have hAn:=binary_det_zero_rank_le_one A hd
  have hK:=A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hK
  have hK0:A.mulVecLin.ker≠⊥:=by
    intro he
    rw [he,finrank_bot] at hK
    omega
  obtain ⟨x,hx,hx0⟩:=(Submodule.ne_bot_iff _).mp hK0
  have hFker:Module.finrank K F.ker≤1:=by
    have hh:=F.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    change 2≤Module.finrank K F.range at hr
    omega
  have hbase:unitVec (K:=K) j∈F.ker:=by
    apply LinearMap.mem_ker.mpr
    ext p q
    fin_cases q
    · exact hg0 p
    · exact hf0 p
  have hEq:K∙unitVec j=F.ker:=Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hbase) (by rwa [finrank_span_singleton (unitVec_nonzero j)])
  have hlift:binaryInputLift axes x∈F.ker:=by
    apply LinearMap.mem_ker.mpr
    ext p q
    fin_cases q
    · change ((PartialRep T eta G hB (binaryInputLift axes x) wf).val.mulVec theta) (axes p)=0
      rw [←binaryInputLift_response]
      exact congrFun (LinearMap.mem_ker.mp hx) p
    · change ((PartialRep T eta G hB (binaryInputLift axes x) wg).val.mulVec theta) (axes p)=0
      rw [←binaryInputLift_response,hf,Matrix.zero_mulVec]
      rfl
  rw [←hEq] at hlift
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hlift
  apply hx0
  funext p
  have hh:=congrFun ht (axes p)
  rw [binaryInputLift_coords axes hi] at hh
  simpa [unitVec,Pi.single_apply,Pi.smul_apply,hj p] using hh.symm

theorem binaryResponseAt_word_linear
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (axes:Fin 2→Fin 3)
    (wf wg:partialSecondConductor T eta G) (theta:Fin 3→K) (x y:K):
    binaryResponseAt T eta G hB (x•wf+y•wg) axes theta=
      x•binaryResponseAt T eta G hB wf axes theta+y•binaryResponseAt T eta G hB wg axes theta:=by
  ext p q
  change ((PartialRep T eta G hB (unitVec (axes q)) (x•wf+y•wg)).val.mulVec theta) (axes p)=_
  rw [map_add,map_smul,map_smul]
  change ((x•(PartialRep T eta G hB (unitVec (axes q)) wf).val+
    y•(PartialRep T eta G hB (unitVec (axes q)) wg).val).mulVec theta) (axes p)=_
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec]
  rfl

theorem binary_full_two_word_det
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (axes:Fin 2→Fin 3)
    (wf wg:partialSecondConductor T eta G) (theta0 theta1:Fin 3→K)
    (h0:(binaryResponseAt T eta G hB wf axes theta0).det≠0)
    (hf:(binaryResponseAt T eta G hB wf axes theta1)=0)
    (hg:(binaryResponseAt T eta G hB wg axes theta1).det≠0)
    (w:partialSecondConductor T eta G) (hw:w≠0)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (hdet:∀ theta,(binaryResponseAt T eta G hB w axes theta).det=0):False:=by
  obtain ⟨x,y,hEq⟩:=hframe w
  have hh:=hdet theta1
  rw [hEq,binaryResponseAt_word_linear,hf,smul_zero,zero_add,Matrix.det_smul,Fintype.card_fin] at hh
  have hy:y=0:=by
    have hp:y^2=0:=(mul_eq_zero.mp hh).resolve_right hg
    rw [pow_two] at hp
    exact (mul_eq_zero.mp hp).elim id id
  have hh:=hdet theta0
  rw [hEq,binaryResponseAt_word_linear,hy,zero_smul,add_zero,Matrix.det_smul,Fintype.card_fin] at hh
  have hx:x=0:=by
    have hp:x^2=0:=(mul_eq_zero.mp hh).resolve_right h0
    rw [pow_two] at hp
    exact (mul_eq_zero.mp hp).elim id id
  exact hw (by simp [hEq,hx,hy])

#print axioms binary_full_probe_other_det_ne_zero
#print axioms binary_full_probe_first_det_ne_zero
#print axioms binary_full_two_word_det
end M3Atoms
