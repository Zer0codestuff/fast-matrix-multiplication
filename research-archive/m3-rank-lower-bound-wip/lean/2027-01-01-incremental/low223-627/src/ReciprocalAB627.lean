import ReciprocalCorner627
import ChartBSolos730
/-! Further reciprocal frame normalizers for the two-station banks. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

structure ACorner627 (b dv:Fin 3→Vec3 K) where
  x:K
  d2:VecScale730 (dv 2) ![-1,0,1]
  b2:VecScale730 (b 2) ![0,x,1]
  d1:VecScale730 (dv 1) ![x-1,1,-x]

theorem reciprocal_Acorner627 (b dv:Fin 3→Vec3 K)
    (hb:∀i,b i≠0) (hd:∀i,dv i≠0)
    (hcross:∀i j,i≠j→dotProduct (dv i) (b j)=0)
    (hown:∀i,dotProduct (dv i) (b i)≠0)
    (hb0:VecScale730 (b 0) vecJ) (hb1:VecScale730 (b 1) vec1)
    (hd0:VecScale730 (dv 0) vec0):Nonempty (ACorner627 b dv):=by
  have hJ:=hb0.dot_zero_right.mp (hcross 2 0 (by decide))
  have hJ':(dv 2) 0+(dv 2) 1+(dv 2) 2=0:=by rwa [dotProduct_comm,dot_vecJ_730] at hJ
  have h1':(dv 2) 1=0:=by
    have hh:=hb1.dot_zero_right.mp (hcross 2 1 (by decide))
    rwa [dotProduct_comm,dot_vec1_730] at hh
  have d12:=scale_minus101_730 _ (hd 2) h1' hJ'
  let u:=b 2
  have hu0:u 0=0:=by
    have hh:=hd0.dot_zero_left.mp (hcross 0 2 (by decide))
    rwa [dot_vec0_730] at hh
  have hu2:u 2≠0:=by
    intro hz
    apply hown 2
    apply d12.dot_zero_left.mpr
    simp [dotProduct,Fin.sum_univ_three,hu0,hz,u]
  let d:=u 1/u 2
  have b12:VecScale730 u ![0,d,1]:=by
    refine ⟨u 2,hu2,?_⟩
    funext j;fin_cases j <;> simp [hu0,d,hu2,mul_div_cancel₀,mul_comm]
  let w:=dv 1
  have hw1:w 1≠0:=by
    intro hz
    exact hown 1 (hb1.dot_zero_right.mpr (by rw [dotProduct_comm,dot_vec1_730];exact hz))
  have hwJ:w 0+w 1+w 2=0:=by
    have hh:=hb0.dot_zero_right.mp (hcross 1 0 (by decide))
    rwa [dotProduct_comm,dot_vecJ_730] at hh
  have hwd:d*w 1+w 2=0:=by
    have hh:=b12.dot_zero_right.mp (hcross 1 2 (by decide))
    simpa [dotProduct,Fin.sum_univ_three,mul_comm,w] using hh
  have hw2:w 2= -d*w 1:=by linear_combination hwd
  have hw0:w 0=(d-1)*w 1:=by linear_combination hwJ-hwd
  have d11:VecScale730 w ![d-1,1,-d]:=by
    refine ⟨w 1,hw1,?_⟩
    funext j;fin_cases j <;> simp [hw0,hw2,mul_comm]
  exact ⟨⟨d,d12,b12,d11⟩⟩

structure BCorner627 (b dv:Fin 3→Vec3 K) where
  x:K
  b1:VecScale730 (b 1) ![0,1,-x]
  b2:VecScale730 (b 2) vec2
  d2:VecScale730 (dv 2) ![-1,x,1]

theorem reciprocal_Bcorner627 (b dv:Fin 3→Vec3 K)
    (hb:∀i,b i≠0) (hd:∀i,dv i≠0)
    (hcross:∀i j,i≠j→dotProduct (dv i) (b j)=0)
    (hown:∀i,dotProduct (dv i) (b i)≠0)
    (hb0:VecScale730 (b 0) p0_627)
    (hd0:VecScale730 (dv 0) vec0) (hd1:VecScale730 (dv 1) vec1):
    Nonempty (BCorner627 b dv):=by
  let w:=b 1
  have hw0:w 0=0:=by
    have hh:=hd0.dot_zero_left.mp (hcross 0 1 (by decide))
    rwa [dot_vec0_730] at hh
  have hw1:w 1≠0:=by
    intro hz;apply hown 1
    exact hd1.dot_zero_left.mpr (by rw [dot_vec1_730];exact hz)
  let c:=-(w 2/w 1)
  have b1:VecScale730 w ![0,1,-c]:=by
    refine ⟨w 1,hw1,?_⟩
    funext j;fin_cases j <;> simp [hw0,c,hw1,mul_div_cancel₀,mul_comm]
  have b2:=scale_vec2_730 (b 2) (hb 2)
    (by have hh:=hd0.dot_zero_left.mp (hcross 0 2 (by decide));rwa [dot_vec0_730] at hh)
    (by have hh:=hd1.dot_zero_left.mp (hcross 1 2 (by decide));rwa [dot_vec1_730] at hh)
  let u:=dv 2
  have hu2:u 2≠0:=by
    intro hz;apply hown 2
    exact b2.dot_zero_right.mpr (by rw [dotProduct_comm,dot_vec2_730];exact hz)
  have hu02:u 0+u 2=0:=by
    have hh:=hb0.dot_zero_right.mp (hcross 2 0 (by decide))
    simpa [dotProduct,Fin.sum_univ_three,p0_627,u] using hh
  have hu12:u 1-c*u 2=0:=by
    have hh:=b1.dot_zero_right.mp (hcross 2 1 (by decide))
    simpa [dotProduct,Fin.sum_univ_three,sub_eq_add_neg,mul_comm,u] using hh
  have hu1:u 1=c*u 2:=sub_eq_zero.mp hu12
  have hu0:u 0= -u 2:=by linear_combination hu02
  have d2:VecScale730 u ![-1,c,1]:=by
    refine ⟨u 2,hu2,?_⟩
    funext j;fin_cases j <;> simp [hu0,hu1,mul_comm]
  exact ⟨⟨c,b1,b2,d2⟩⟩

#print axioms reciprocal_Acorner627
#print axioms reciprocal_Bcorner627
end M3Low627
