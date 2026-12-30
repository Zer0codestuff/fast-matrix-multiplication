import ChartProjective730
/-! All five multiply assigned rows have unit product of their three
literal coefficient weights, forced by an actual atom's native
reciprocal identity. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

theorem triple_weight730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (a r:Vec3 K) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (j:Fin 21) (hj:j∈activeSlice T (Matrix.vecMulVec a r))
    (X Y Z:Mat3 (K:=K)) (x y z:K)
    (hX:T.U j=x•X) (hY:T.V j=y•Y) (hZ:T.W j=z•Z)
    (hprod:Matrix.trace ((Matrix.vecMulVec a r)*Z)•(X*Y)=Matrix.vecMulVec a r):
    x*y*z=1:=by
  have he:=atom_held_own h a r ha hr h3 j hj
  change Matrix.trace ((Matrix.vecMulVec a r)*T.W j)•(T.U j*T.V j)=Matrix.vecMulVec a r at he
  rw [hX,hY,hZ,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Matrix.smul_mul,Matrix.mul_smul] at he
  simp_rw [smul_smul] at he
  have he':(x*y*z)•Matrix.vecMulVec a r=Matrix.vecMulVec a r:=by
    rw [←hprod,smul_smul]
    convert he using 2 <;> ring
  obtain ⟨i,hi⟩:=Function.ne_iff.mp ha
  obtain ⟨k,hk⟩:=Function.ne_iff.mp hr
  have hh:=congrFun (congrFun he' i) k
  change (x*y*z)*(a i*r k)=a i*r k at hh
  exact mul_right_cancel₀ (mul_ne_zero hi hk) (by rwa [one_mul])

theorem chart_weight730 {T:Tape730 (K:=K)} (P:ProjectiveChart730 T)
    (j:Fin 21) (hj:j.val<5) (x y z:K)
    (hX:T.U j=x•Utable730 P.p j) (hY:T.V j=y•Vtable730 P.p j)
    (hZ:T.W j=z•Wtable730 P.p j):x*y*z=1:=by
  classical
  have hj':j=0∨j=1∨j=2∨j=3∨j=4:=by omega
  rcases hj' with rfl|rfl|rfl|rfl|rfl
  · apply triple_weight730 P.exact vec2 vec0 frame_vec2_ne730 frame_vec0_ne730
      (by rw [P.stations.C2];decide) 0 (by rw [P.stations.C2];decide) _ _ _ _ _ _ hX hY hZ
    simp [Utable730,Vtable730,Wtable730,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_smul,
      dotProduct,Fin.sum_univ_three,vec0,vec2,b0_730,p0_730] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.trace,Fin.sum_univ_three,Matrix.smul_apply,smul_eq_mul] <;> ring
  · apply triple_weight730 P.exact vec1 vec1 frame_vec1_ne730 frame_vec1_ne730
      (by rw [P.stations.C1];decide) 1 (by rw [P.stations.C1];decide) _ _ _ _ _ _ hX hY hZ
    simp [Utable730,Vtable730,Wtable730,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_smul,
      dotProduct,Fin.sum_univ_three,vec0,vec1,b1_730,p0_730] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.trace,Fin.sum_univ_three,Matrix.smul_apply,smul_eq_mul] <;> ring
  · apply triple_weight730 P.exact vec0 vecJ frame_vec0_ne730 vecJ_ne730
      (by rw [P.stations.C0];decide) 2 (by rw [P.stations.C0];decide) _ _ _ _ _ _ hX hY hZ
    simp [Utable730,Vtable730,Wtable730,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_smul,
      dotProduct,Fin.sum_univ_three,vec0,vec1,vecJ,b0_730,p1_730] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.trace,Fin.sum_univ_three,Matrix.smul_apply,smul_eq_mul] <;> ring
  · apply triple_weight730 P.exact vec0 vecJ frame_vec0_ne730 vecJ_ne730
      (by rw [P.stations.C0];decide) 3 (by rw [P.stations.C0];decide) _ _ _ _ _ _ hX hY hZ
    rcases P.heps with he|he <;>
      simp [Utable730,Vtable730,Wtable730,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_smul,
        dotProduct,Fin.sum_univ_three,vec0,vec1,vecJ,b1_730,v3_730,he] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.trace,Fin.sum_univ_three,Matrix.smul_apply,smul_eq_mul] <;> ring
  · apply triple_weight730 P.exact vec1 vec1 frame_vec1_ne730 frame_vec1_ne730
      (by rw [P.stations.C1];decide) 4 (by rw [P.stations.C1];decide) _ _ _ _ _ _ hX hY hZ
    simp [Utable730,Vtable730,Wtable730,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_smul,
      dotProduct,Fin.sum_univ_three,vec0,vec1,p1_730] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.trace,Fin.sum_univ_three,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem scaleTape_support730 (T:Tape730 (K:=K)) (u v w:Fin 21→K) (hw:∀i,w i≠0) (C:Mat3 (K:=K)):
    activeSlice (scaleTape T u v w) C=activeSlice T C:=by
  ext i
  simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
  change Matrix.trace (C*(w i•T.W i))≠0 ↔ Matrix.trace (C*T.W i)≠0
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  simp [hw]

theorem scaleTape_stations730 {T:Tape730 (K:=K)} {b:Vec3 K}
    (S:Station730 T b) (u v w:Fin 21→K)
    (hu:∀i,u i≠0) (hv:∀i,v i≠0) (hw:∀i,w i≠0):Station730 (scaleTape T u v w) b:=by
  have hA(C:Mat3 (K:=K)):activeSlice (scaleTape T u v w).rotate C=activeSlice T.rotate C:=
    scaleTape_support730 T.rotate v w u hu C
  have hB(C:Mat3 (K:=K)):activeSlice (scaleTape T u v w).rotate.rotate C=activeSlice T.rotate.rotate C:=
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

#print axioms triple_weight730
#print axioms chart_weight730
#print axioms scaleTape_support730
#print axioms scaleTape_stations730
end M3Low223
