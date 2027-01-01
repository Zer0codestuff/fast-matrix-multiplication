import ProjectiveChart627
import ChartWeights730
/-! Six doubly or triply assigned labels have native product coefficient one. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

theorem chart_weight627 {T:Tape730 (K:=K)} (P:ProjectiveChart627 T)
    (j:Fin 21) (hj:j.val<6) (x y z:K)
    (hX:T.U j=x•Utable627 P.p j) (hY:T.V j=y•Vtable627 P.p j)
    (hZ:T.W j=z•Wtable627 P.p j):x*y*z=1:=by
  classical
  have hj':j=0∨j=1∨j=2∨j=3∨j=4∨j=5:=by omega
  rcases hj' with rfl|rfl|rfl|rfl|rfl|rfl
  · apply triple_weight730 P.exact vec0 vecJ frame_vec0_ne730 vecJ_ne730
      (by rw [P.stations.C0];decide) 0 (by rw [P.stations.C0];decide) _ _ _ _ _ _ hX hY hZ
    simp [Utable627,Vtable627,Wtable627,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_smul,
      dotProduct,Fin.sum_univ_three,vec0,vec1,vec2,vecJ,p0_627,p1_627] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.trace,Fin.sum_univ_three,Matrix.smul_apply,smul_eq_mul] <;> ring
  · apply triple_weight730 P.exact vec0 vecJ frame_vec0_ne730 vecJ_ne730
      (by rw [P.stations.C0];decide) 1 (by rw [P.stations.C0];decide) _ _ _ _ _ _ hX hY hZ
    simp [Utable627,Vtable627,Wtable627,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_smul,
      dotProduct,Fin.sum_univ_three,vec0,vec1,vec2,vecJ,p0_627,p1_627] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.trace,Fin.sum_univ_three,Matrix.smul_apply,smul_eq_mul] <;> ring
  · apply triple_weight730 P.exact vec2 vec0 frame_vec2_ne730 frame_vec0_ne730
      (by rw [P.stations.C2];decide) 2 (by rw [P.stations.C2];decide) _ _ _ _ _ _ hX hY hZ
    simp [Utable627,Vtable627,Wtable627,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_smul,
      dotProduct,Fin.sum_univ_three,vec0,vec1,vec2,vecJ,p0_627,p1_627] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.trace,Fin.sum_univ_three,Matrix.smul_apply,smul_eq_mul] <;> ring
  · apply triple_weight730 P.exact vec1 vec1 frame_vec1_ne730 frame_vec1_ne730
      (by rw [P.stations.C1];decide) 3 (by rw [P.stations.C1];decide) _ _ _ _ _ _ hX hY hZ
    simp [Utable627,Vtable627,Wtable627,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_smul,
      dotProduct,Fin.sum_univ_three,vec0,vec1,vec2,vecJ,p0_627,p1_627] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.trace,Fin.sum_univ_three,Matrix.smul_apply,smul_eq_mul] <;> ring
  · apply triple_weight730 P.exact vec1 vec1 frame_vec1_ne730 frame_vec1_ne730
      (by rw [P.stations.C1];decide) 4 (by rw [P.stations.C1];decide) _ _ _ _ _ _ hX hY hZ
    simp [Utable627,Vtable627,Wtable627,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_smul,
      dotProduct,Fin.sum_univ_three,vec0,vec1,vec2,vecJ,p0_627,p1_627] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.trace,Fin.sum_univ_three,Matrix.smul_apply,smul_eq_mul] <;> ring
  · apply triple_weight730 P.exact vec2 vec0 frame_vec2_ne730 frame_vec0_ne730
      (by rw [P.stations.C2];decide) 5 (by rw [P.stations.C2];decide) _ _ _ _ _ _ hX hY hZ
    simp [Utable627,Vtable627,Wtable627,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_smul,
      dotProduct,Fin.sum_univ_three,vec0,vec1,vec2,vecJ,p0_627,p1_627] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.trace,Fin.sum_univ_three,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem scaleTape_stations627 {T:Tape730 (K:=K)}
    (S:Station627 T) (u v w:Fin 21→K)
    (hu:∀i,u i≠0) (hv:∀i,v i≠0) (hw:∀i,w i≠0):Station627 (scaleTape T u v w):=by
  have hA(C:M3Low223.Mat3 (K:=K)):activeSlice (scaleTape T u v w).rotate C=activeSlice T.rotate C:=
    scaleTape_support730 T.rotate v w u hu C
  have hB(C:M3Low223.Mat3 (K:=K)):activeSlice (scaleTape T u v w).rotate.rotate C=activeSlice T.rotate.rotate C:=
    scaleTape_support730 T.rotate.rotate w u v hv C
  have hC:=scaleTape_support730 T u v w hw
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hA];exact S.A0
  · rw [hA];exact S.A1
  · rw [hB];exact S.B0
  · rw [hB];exact S.B1
  · rw [hC];exact S.C0
  · rw [hC];exact S.C1
  · rw [hC];exact S.C2
  · intro H hh
    exact S.allA H (scaleTape_Aatom_old _ _ _ _ hu _ hh)
  · intro H hh
    exact S.allB H (scaleTape_Batom_old _ _ _ _ hv _ hh)
  · intro H hh
    rcases hh with ⟨h3,a,r,ha,hr,h⟩
    exact S.allC H ⟨h3,a,r,ha,hr,(hC _).symm.trans h⟩


#print axioms chart_weight627
#print axioms scaleTape_stations627
end M3Low627
