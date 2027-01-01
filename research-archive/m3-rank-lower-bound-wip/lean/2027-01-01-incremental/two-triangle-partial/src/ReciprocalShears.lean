import TwoTriangleReciprocal

/-! The two reciprocal station patterns determine their unique shear
parameter by literal row/column pairings. Everything is homogeneous
except chosen unit coordinates, so this is valid in every characteristic. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

def sameRay (u v:Vec3 K):Prop:=∃c:K,c≠0∧u=c • v

theorem sameRay_dot_left_zero {u v w:Vec3 K} (h:sameRay u v):
    dotProduct u w=0↔dotProduct v w=0:=by
  obtain ⟨c,hc,rfl⟩:=h
  simp [smul_dotProduct,smul_eq_mul,hc]
theorem sameRay_dot_right_zero {u v w:Vec3 K} (h:sameRay u v):
    dotProduct w u=0↔dotProduct w v=0:=by
  rw [dotProduct_comm w u,dotProduct_comm w v]
  exact sameRay_dot_left_zero h

theorem e0_dot (v:Vec3 K):dotProduct (![1,0,0]:Vec3 K) v=v 0:=by
  simp [dotProduct,Fin.sum_univ_succ]
theorem e1_dot (v:Vec3 K):dotProduct (![0,1,0]:Vec3 K) v=v 1:=by
  simp [dotProduct,Fin.sum_univ_succ]
theorem e2_dot (v:Vec3 K):dotProduct (![0,0,1]:Vec3 K) v=v 2:=by
  simp [dotProduct,Fin.sum_univ_succ]
theorem h_dot (v:Vec3 K):dotProduct (![1,1,0]:Vec3 K) v=v 0+v 1:=by
  simp [dotProduct,Fin.sum_univ_succ]

theorem ray_e2_of_two_zero (v:Vec3 K) (h0:v 0=0) (h1:v 1=0) (hn:v≠0):
    sameRay v ![0,0,1]:=by
  refine ⟨v 2,?_,?_⟩
  · intro h2;apply hn;funext j;fin_cases j <;>assumption
  · funext j;fin_cases j <;>simp [Pi.smul_apply,smul_eq_mul,h0,h1]

theorem reciprocal_type_one (u v:Fin 3→Vec3 K)
    (hu0:sameRay (u 0) ![1,1,0]) (hu1:sameRay (u 1) ![0,1,0])
    (hv0:sameRay (v 0) ![1,0,0])
    (hz:∀i j,i≠j→dotProduct (u i) (v j)=0)
    (hn:∀i,dotProduct (u i) (v i)≠0):
    ∃x:K,sameRay (v 1) ![-1,1,x] ∧ sameRay (v 2) ![0,0,1] ∧
      sameRay (u 2) ![0,-x,1]:=by
  have h10:(v 1) 0+(v 1) 1=0:=by
    rw [←h_dot];exact (sameRay_dot_left_zero hu0).mp (hz 0 1 (by decide))
  have h11:(v 1) 1≠0:=by
    rw [←e1_dot (v 1)];exact fun he=>hn 1 ((sameRay_dot_left_zero hu1).mpr he)
  let x:K:=(v 1) 2/(v 1) 1
  have hv1:sameRay (v 1) ![-1,1,x]:=by
    refine ⟨(v 1) 1,h11,?_⟩
    funext j
    fin_cases j
    · simp [Pi.smul_apply,smul_eq_mul];linear_combination h10
    · simp [Pi.smul_apply,smul_eq_mul]
    · simp [Pi.smul_apply,smul_eq_mul,x];field_simp [h11] <;>ring
  have h21:(v 2) 1=0:=by
    rw [←e1_dot (v 2)];exact (sameRay_dot_left_zero hu1).mp (hz 1 2 (by decide))
  have h20:(v 2) 0=0:=by
    have hh:dotProduct (![1,1,0]:Vec3 K) (v 2)=0:=
      (sameRay_dot_left_zero hu0).mp (hz 0 2 (by decide))
    rwa [h_dot,h21,add_zero] at hh
  have hv2:sameRay (v 2) ![0,0,1]:=
    ray_e2_of_two_zero _ h20 h21 (fun he=>hn 2 (by simp [he]))
  have hU0:(u 2) 0=0:=by
    rw [←e0_dot (u 2),dotProduct_comm]
    exact (sameRay_dot_right_zero hv0).mp (hz 2 0 (by decide))
  have hU2:(u 2) 2≠0:=by
    rw [←e2_dot (u 2),dotProduct_comm]
    exact fun he=>hn 2 ((sameRay_dot_right_zero hv2).mpr he)
  have he:dotProduct (u 2) (![-1,1,x]:Vec3 K)=0:=
    (sameRay_dot_right_zero hv1).mp (hz 2 1 (by decide))
  have hU1:(u 2) 1+(u 2) 2*x=0:=by
    simpa [dotProduct,Fin.sum_univ_succ,hU0] using he
  refine ⟨x,hv1,hv2,⟨(u 2) 2,hU2,?_⟩⟩
  funext j
  fin_cases j
  · simp [Pi.smul_apply,smul_eq_mul,hU0]
  · simp [Pi.smul_apply,smul_eq_mul];linear_combination hU1
  · simp [Pi.smul_apply,smul_eq_mul]

theorem reciprocal_type_two (u v:Fin 3→Vec3 K)
    (hu0:sameRay (u 0) ![0,1,0]) (hv0:sameRay (v 0) ![0,1,0])
    (hv1:sameRay (v 1) ![1,0,0])
    (hz:∀i j,i≠j→dotProduct (u i) (v j)=0)
    (hn:∀i,dotProduct (u i) (v i)≠0):
    ∃x:K,sameRay (u 1) ![1,0,x] ∧ sameRay (u 2) ![0,0,1] ∧
      sameRay (v 2) ![-x,0,1]:=by
  have h11:(u 1) 1=0:=by
    rw [←e1_dot (u 1),dotProduct_comm];exact (sameRay_dot_right_zero hv0).mp (hz 1 0 (by decide))
  have h10:(u 1) 0≠0:=by
    rw [←e0_dot (u 1),dotProduct_comm];exact fun he=>hn 1 ((sameRay_dot_right_zero hv1).mpr he)
  let x:K:=(u 1) 2/(u 1) 0
  have hu1:sameRay (u 1) ![1,0,x]:=by
    refine ⟨(u 1) 0,h10,?_⟩
    funext j
    fin_cases j
    · simp [Pi.smul_apply,smul_eq_mul]
    · simp [Pi.smul_apply,smul_eq_mul,h11]
    · simp [Pi.smul_apply,smul_eq_mul,x];field_simp [h10] <;>ring
  have hU0:(u 2) 0=0:=by
    rw [←e0_dot (u 2),dotProduct_comm];exact (sameRay_dot_right_zero hv1).mp (hz 2 1 (by decide))
  have hU1:(u 2) 1=0:=by
    rw [←e1_dot (u 2),dotProduct_comm];exact (sameRay_dot_right_zero hv0).mp (hz 2 0 (by decide))
  have hu2:sameRay (u 2) ![0,0,1]:=
    ray_e2_of_two_zero _ hU0 hU1 (fun he=>hn 2 (by simp [he]))
  have hv21:(v 2) 1=0:=by
    rw [←e1_dot (v 2)];exact (sameRay_dot_left_zero hu0).mp (hz 0 2 (by decide))
  have hv22:(v 2) 2≠0:=by
    rw [←e2_dot (v 2)];exact fun he=>hn 2 ((sameRay_dot_left_zero hu2).mpr he)
  have he:dotProduct (![1,0,x]:Vec3 K) (v 2)=0:=
    (sameRay_dot_left_zero hu1).mp (hz 1 2 (by decide))
  have hv20:(v 2) 0+x*(v 2) 2=0:=by
    simpa [dotProduct,Fin.sum_univ_succ,hv21] using he
  refine ⟨x,hu1,hu2,⟨(v 2) 2,hv22,?_⟩⟩
  funext j
  fin_cases j
  · simp [Pi.smul_apply,smul_eq_mul];linear_combination hv20
  · simp [Pi.smul_apply,smul_eq_mul,hv21]
  · simp [Pi.smul_apply,smul_eq_mul]

#print axioms reciprocal_type_one
#print axioms reciprocal_type_two
end M3TwoTriangle
