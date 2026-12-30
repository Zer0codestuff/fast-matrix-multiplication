import Chart730Table
import DoublePlaneCodeSetup
/-! All-characteristic scalar terminals for the repaired chart-1 overlap.
No saturation count assumes extra labels unassigned. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Atoms M3PlaneFilter
variable {K : Type*} [Field K] [Infinite K]

theorem alpha_outer_held730 (T:Tape730 (K:=K)) (i:Fin 21) (q p a b:Fin 3→K)
    (h:T.U i=Matrix.vecMulVec a b):
    T.alpha (Matrix.vecMulVec q p) i=dotProduct p a*dotProduct b q:=by
  rw [M3Atoms.alpha_outer_eval,h,Matrix.vecMul_vecMulVec,smul_dotProduct,smul_eq_mul]

theorem beta_outer_held730 (T:Tape730 (K:=K)) (i:Fin 21) (s b a r:Fin 3→K)
    (h:T.V i=Matrix.vecMulVec a r):
    T.beta (Matrix.vecMulVec s b) i=dotProduct r s*dotProduct a b:=by
  rw [M3Atoms.beta_outer_eval,h,Matrix.vecMulVec_mulVec,op_smul_eq_smul,smul_dotProduct,smul_eq_mul]

theorem chartOne_PU_mixed1 {T:Tape730 (K:=K)} (C:Chart730One T) (s t:Fin 3→K)
    (h5:T.beta (Matrix.vecMulVec s t) 5≠0)
    (h10:T.beta (Matrix.vecMulVec s t) 10≠0):
    T.beta (Matrix.vecMulVec s t) 1≠0:=by
  rw [beta_outer_held730 _ _ _ _ _ _ C.V5] at h5
  rw [beta_outer_held730 _ _ _ _ _ _ C.V10] at h10
  rw [beta_outer_held730 _ _ _ _ _ _ C.V1]
  exact mul_ne_zero (left_ne_zero_of_mul h10) (right_ne_zero_of_mul h5)

theorem chartOne_PV_mixed2 {T:Tape730 (K:=K)} (C:Chart730One T) (q p:Fin 3→K)
    (h7:T.alpha (Matrix.vecMulVec q p) 7≠0)
    (h9:T.alpha (Matrix.vecMulVec q p) 9≠0):
    T.alpha (Matrix.vecMulVec q p) 2≠0:=by
  rw [alpha_outer_held730 _ _ _ _ _ _ C.U7] at h7
  rw [alpha_outer_held730 _ _ _ _ _ _ C.U9] at h9
  rw [alpha_outer_held730 _ _ _ _ _ _ C.U2]
  exact mul_ne_zero (left_ne_zero_of_mul h9) (right_ne_zero_of_mul h7)

theorem chartOne_PU_C2_normal {T:Tape730 (K:=K)} (C:Chart730One T) (s t:Fin 3→K)
    (ht:t≠0) (ht1:t 1=0)
    (h11:T.beta (Matrix.vecMulVec s t) 11=0)
    (h12:T.beta (Matrix.vecMulVec s t) 12=0) :
    s 0=0:=by
  rw [beta_outer_held730 _ _ _ _ _ _ C.V11] at h11
  rw [beta_outer_held730 _ _ _ _ _ _ C.V12] at h12
  simp [dotProduct,vec0,vec2,Fin.sum_univ_succ] at h11 h12
  by_contra hn
  have ht2:t 2=0:=h11.resolve_left hn
  have he: s 0*(-t 0)=0:=by simpa [ht1,ht2] using h12
  have ht0:t 0=0:=neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)
  apply ht
  funext j
  fin_cases j <;> assumption

theorem chartOne_PV_C2_normal {T:Tape730 (K:=K)} (C:Chart730One T) (q p:Fin 3→K)
    (hq:q≠0) (hq02:q 0+q 2=0)
    (h11:T.alpha (Matrix.vecMulVec q p) 11=0)
    (h12:T.alpha (Matrix.vecMulVec q p) 12=0) :
    p 2=0:=by
  rw [alpha_outer_held730 _ _ _ _ _ _ C.U11] at h11
  rw [alpha_outer_held730 _ _ _ _ _ _ C.U12] at h12
  simp [dotProduct,vec1,vec2,Fin.sum_univ_succ] at h11 h12
  by_contra hn
  have hq1:q 1=0:=h12.resolve_left hn
  have he:p 2*q 2=0:=by simpa [hq1] using h11
  have hq2:q 2=0:=(mul_eq_zero.mp he).resolve_left hn
  have hq0:q 0=0:=by simpa [hq2] using hq02
  apply hq
  funext j
  fin_cases j <;> assumption

theorem chartOne_PU_overlap_scalar_false {T:Tape730 (K:=K)} (C:Chart730One T)
    (p11 p12:Fin 3→K)
    (h1_11:T.alpha (Matrix.vecMulVec vec2 p11) 1≠0)
    (h4_11:T.alpha (Matrix.vecMulVec vec2 p11) 4=0)
    (h1_12:T.alpha (Matrix.vecMulVec ![-1,1,C.z] p12) 1≠0)
    (h4_12:T.alpha (Matrix.vecMulVec ![-1,1,C.z] p12) 4=0) : False:=by
  rw [alpha_outer_held730 _ _ _ _ _ _ C.U1] at h1_11 h1_12
  rw [alpha_outer_held730 _ _ _ _ _ _ C.U4] at h4_11 h4_12
  simp [dotProduct,vec1,vec2,Fin.sum_univ_succ] at h1_11 h1_12 h4_11 h4_12
  have hp11:p11 1≠0:=h1_11
  have hp12:p12 1≠0:=h1_12.1
  have hb:C.b=0:=h4_11.resolve_left hp11
  have he:p12 1=0:=by simpa [hb] using h4_12
  exact hp12 he

theorem chartOne_PV_overlap_scalar_false {T:Tape730 (K:=K)} (C:Chart730One T)
    (t11 t12:Fin 3→K)
    (h2_11:T.beta (Matrix.vecMulVec t11 ![0,-C.z,1]) 2≠0)
    (h3_11:T.beta (Matrix.vecMulVec t11 ![0,-C.z,1]) 3=0)
    (h2_12:T.beta (Matrix.vecMulVec t12 vec1) 2≠0)
    (h3_12:T.beta (Matrix.vecMulVec t12 vec1) 3=0) : False:=by
  rw [beta_outer_held730 _ _ _ _ _ _ C.V2] at h2_11 h2_12
  rw [beta_outer_held730 _ _ _ _ _ _ C.V3] at h3_11 h3_12
  have hJ11:dotProduct vecJ t11≠0:=left_ne_zero_of_mul h2_11
  have hJ12:dotProduct vecJ t12≠0:=left_ne_zero_of_mul h2_12
  have e12:dotProduct (![ -C.a,C.a,1+C.a]:Fin 3→K) vec1=0:=
    (mul_eq_zero.mp h3_12).resolve_left hJ12
  have ha:C.a=0:=by simpa [dotProduct,vec1,Fin.sum_univ_succ] using e12
  have e11:dotProduct (![ -C.a,C.a,1+C.a]:Fin 3→K) ![0,-C.z,1]=0:=
    (mul_eq_zero.mp h3_11).resolve_left hJ11
  simpa [dotProduct,ha,Fin.sum_univ_succ] using e11

#print axioms alpha_outer_held730
#print axioms beta_outer_held730
#print axioms chartOne_PU_mixed1
#print axioms chartOne_PV_mixed2
#print axioms chartOne_PU_C2_normal
#print axioms chartOne_PV_C2_normal
#print axioms chartOne_PU_overlap_scalar_false
#print axioms chartOne_PV_overlap_scalar_false
end M3Low223
