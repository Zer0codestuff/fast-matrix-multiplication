import CrossScales627
import ChartASolos730
/-! All-characteristic reciprocal corner chart with three free parameters.
Only nonzero own pairings are divided by. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

structure Corner627 (b d:Fin 3→Vec3 K) where
  x:K
  y:K
  z:K
  b1:VecScale730 (b 1) ![x*z-y,1,-x]
  b2:VecScale730 (b 2) ![-z,0,1]
  d0:VecScale730 (d 0) ![1,y,z]
  d2:VecScale730 (d 2) ![0,x,1]

theorem reciprocal_corner627 (b d:Fin 3→Vec3 K)
    (hcross:∀i j,i≠j→dotProduct (d i) (b j)=0)
    (hown:∀i,dotProduct (d i) (b i)≠0)
    (hb0:VecScale730 (b 0) vec0) (hd1:VecScale730 (d 1) vec1):
    Nonempty (Corner627 b d):=by
  have hb21:(b 2) 1=0:=by
    have hh:=hd1.dot_zero_left.mp (hcross 1 2 (by decide))
    rwa [dot_vec1_730] at hh
  have hd20:(d 2) 0=0:=by
    have hh:=hb0.dot_zero_right.mp (hcross 2 0 (by decide))
    rwa [dotProduct_comm,dot_vec0_730] at hh
  have hown2: (d 2) 2*(b 2) 2≠0:=by
    simpa [dotProduct,Fin.sum_univ_three,hb21,hd20] using hown 2
  have hb22:(b 2) 2≠0:=fun hz=>hown2 (by rw [hz,mul_zero])
  have hd22:(d 2) 2≠0:=fun hz=>hown2 (by rw [hz,zero_mul])
  let x:=(d 2) 1/(d 2) 2
  let z:= -(b 2) 0/(b 2) 2
  have b2:VecScale730 (b 2) ![-z,0,1]:=by
    refine ⟨(b 2) 2,hb22,?_⟩
    funext j;fin_cases j <;> simp [z,hb21,hb22,mul_div_cancel₀,mul_comm,div_eq_mul_inv,mul_left_comm,mul_assoc]
  have d2:VecScale730 (d 2) ![0,x,1]:=by
    refine ⟨(d 2) 2,hd22,?_⟩
    funext j;fin_cases j <;> simp [x,hd20,hd22,mul_comm,mul_div_cancel₀]
  have hd00:(d 0) 0≠0:=by
    intro hz;apply hown 0
    exact hb0.dot_zero_right.mpr (by rw [dotProduct_comm,dot_vec0_730];exact hz)
  let y:=(d 0) 1/(d 0) 0
  have hd02:(d 0) 2=z*(d 0) 0:=by
    have hh:=b2.dot_zero_right.mp (hcross 0 2 (by decide))
    have hh':-(d 0) 0*z+(d 0) 2=0:=by simpa [dotProduct,Fin.sum_univ_three] using hh
    linear_combination hh'
  have d0:VecScale730 (d 0) ![1,y,z]:=by
    refine ⟨(d 0) 0,hd00,?_⟩
    funext j;fin_cases j <;> simp [y,hd00,hd02,mul_comm,mul_div_cancel₀]
  have hb11:(b 1) 1≠0:=by
    intro hz;apply hown 1
    exact hd1.dot_zero_left.mpr (by rw [dot_vec1_730];exact hz)
  have hb12:(b 1) 2= -x*(b 1) 1:=by
    have hh:=d2.dot_zero_left.mp (hcross 2 1 (by decide))
    have hh':x*(b 1) 1+(b 1) 2=0:=by simpa [dotProduct,Fin.sum_univ_three] using hh
    linear_combination hh'
  have hb10:(b 1) 0=(x*z-y)*(b 1) 1:=by
    have hh:=d0.dot_zero_left.mp (hcross 0 1 (by decide))
    have hh':(b 1) 0+y*(b 1) 1+z*(-x*(b 1) 1)=0:=by
      simpa [dotProduct,Fin.sum_univ_three,hb12] using hh
    linear_combination hh'
  have b1:VecScale730 (b 1) ![x*z-y,1,-x]:=by
    refine ⟨(b 1) 1,hb11,?_⟩
    funext j;fin_cases j <;> simp [hb10,hb12,mul_comm]
  exact ⟨⟨x,y,z,b1,b2,d0,d2⟩⟩

#print axioms reciprocal_corner627
end M3Low627
