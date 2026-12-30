import ChartBSolos730
/-! C1 and C2 reciprocal charts. The arbitrary C2 parameter survives in
both branches, and only the eps=1 branch uses z≠1. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

structure C12ChartScales730 {T:Tape730 (K:=K)} {D:AxisNormalized730 T} (F:Frames730 T D) where
  b : K
  C1b1 : VecScale730 (F.C1.b 1) ![0,1,-b]
  C1b2 : VecScale730 (F.C1.b 2) vec2
  C1d2 : VecScale730 (F.C1.d 2) ![-D.eps,b,1]
  C2b1 : VecScale730 (F.C2.b 1) ![0,-D.z,1]
  C2b2 : VecScale730 (F.C2.b 2) vec1

theorem C12ChartScales730_exists {T:Tape730 (K:=K)} {D:AxisNormalized730 T}
    (F:Frames730 T D) (G:CrossScales730 F):Nonempty (C12ChartScales730 F):=by
  have C1b2:=scale_vec2_730 (F.C1.b 2) (F.C1.bNZ 2)
    (by have hh:=G.C1d0.dot_zero_left.mp (F.C1.cross 0 2 (by decide));rwa [dot_vec0_730] at hh)
    (by have hh:=G.C1d1.dot_zero_left.mp (F.C1.cross 1 2 (by decide));rwa [dot_vec1_730] at hh)
  let v:=F.C1.d 2
  have hv2:v 2≠0:=by
    intro hz;apply F.C1.own 2
    exact C1b2.dot_zero_right.mpr (by rw [dotProduct_comm,dot_vec2_730];exact hz)
  have hv0:v 0= -D.eps*v 2:=by
    have hh:=G.C1b0.dot_zero_right.mp (F.C1.cross 2 0 (by decide))
    rw [dotProduct_comm,dot_b1_730] at hh
    change v 0+D.eps*v 2=0 at hh
    linear_combination hh
  let b:=v 1/v 2
  have C1d2:VecScale730 v ![-D.eps,b,1]:=by
    refine ⟨v 2,hv2,?_⟩
    funext j;fin_cases j <;> simp [hv0,b,hv2,mul_comm,mul_div_cancel₀]
  let w:=F.C1.b 1
  have hw0:w 0=0:=by
    have hh:=G.C1d0.dot_zero_left.mp (F.C1.cross 0 1 (by decide))
    rwa [dot_vec0_730] at hh
  have hw1:w 1≠0:=by
    intro hz;apply F.C1.own 1
    exact G.C1d1.dot_zero_left.mpr (by rw [dot_vec1_730];exact hz)
  have hw2:w 2= -b*w 1:=by
    have hh:=C1d2.dot_zero_left.mp (F.C1.cross 2 1 (by decide))
    have hh':b*w 1+w 2=0:=by simpa [dotProduct,Fin.sum_univ_three,hw0,w] using hh
    linear_combination hh'
  have C1b1:VecScale730 w ![0,1,-b]:=by
    refine ⟨w 1,hw1,?_⟩
    funext j;fin_cases j <;> simp [hw0,hw2,mul_comm]
  let u:=F.C2.b 1
  have hu0:u 0=0:=by
    have hh:=G.C2d0.dot_zero_left.mp (F.C2.cross 0 1 (by decide))
    rwa [dot_vec0_730] at hh
  have hu2:u 2≠0:=by
    intro hz;apply F.C2.own 1
    exact G.C2d1.dot_zero_left.mpr (by rw [dot_vec2_730];exact hz)
  have hu1:u 1= -D.z*u 2:=by
    have hh:=G.C2d2.dot_zero_left.mp (F.C2.cross 2 1 (by decide))
    have hh':u 1+D.z*u 2=0:=by simpa [dotProduct,Fin.sum_univ_three,hu0,u] using hh
    linear_combination hh'
  have C2b1:VecScale730 u ![0,-D.z,1]:=by
    refine ⟨u 2,hu2,?_⟩
    funext j;fin_cases j <;> simp [hu0,hu1,mul_comm]
  have C2b2:=scale_vec1_730 (F.C2.b 2) (F.C2.bNZ 2)
    (by have hh:=G.C2d0.dot_zero_left.mp (F.C2.cross 0 2 (by decide));rwa [dot_vec0_730] at hh)
    (by have hh:=G.C2d1.dot_zero_left.mp (F.C2.cross 1 2 (by decide));rwa [dot_vec2_730] at hh)
  exact ⟨⟨b,C1b1,C1b2,C1d2,C2b1,C2b2⟩⟩

#print axioms C12ChartScales730_exists
end M3Low223
