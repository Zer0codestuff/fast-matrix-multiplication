import ChartASolos730
/-! The two B triples determine their remaining literal directions. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

structure BChartScales730 {T:Tape730 (K:=K)} {D:AxisNormalized730 T} (F:Frames730 T D) where
  c : K
  b02 : VecScale730 (F.B0.b 2) ![0,-1,0]
  d02 : VecScale730 (F.B0.d 2) ![1,-1,1]
  b11 : VecScale730 (F.B1.b 1) ![1,0,-c]
  b12 : VecScale730 (F.B1.b 2) vec2
  d12 : VecScale730 (F.B1.d 2) ![c,-1,1]

theorem BChartScales730_exists {T:Tape730 (K:=K)} {D:AxisNormalized730 T}
    (F:Frames730 T D) (G:CrossScales730 F):Nonempty (BChartScales730 F):=by
  have hb0:(F.B0.b 2) 0=0:=by
    have hh:=G.B0d1.dot_zero_left.mp (F.B0.cross 1 2 (by decide))
    rwa [dot_vec0_730] at hh
  have hb2:(F.B0.b 2) 2=0:=by
    have hh:=G.B0d0.dot_zero_left.mp (F.B0.cross 0 2 (by decide))
    rwa [dot_vec2_730] at hh
  have b02:=scale_minus_vec1_730 _ (F.B0.bNZ 2) hb0 hb2
  let v:=F.B0.d 2
  have h01:v 0+v 1=0:=by
    have hh:=G.B0b1.dot_zero_right.mp (F.B0.cross 2 1 (by decide))
    rwa [dotProduct_comm,dot_p1_730] at hh
  have h12:v 1+v 2=0:=by
    have hh:=G.B0b0.dot_zero_right.mp (F.B0.cross 2 0 (by decide))
    rwa [dotProduct_comm,dot_p0_730] at hh
  have hv0:v 0=v 2:=by linear_combination h01-h12
  have hv1:v 1= -v 2:=by linear_combination h12
  have hv2:v 2≠0:=by
    intro hz;apply F.B0.dNZ 2
    funext j;fin_cases j <;> simp [hv0,hv1,hz,v] 
  have d02:VecScale730 v ![1,-1,1]:=by
    refine ⟨v 2,hv2,?_⟩
    funext j;fin_cases j <;> simp [hv0,hv1,mul_comm]
  let w:=F.B1.b 1
  have hw1:w 1=0:=by
    have hh:=G.B1d0.dot_zero_left.mp (F.B1.cross 0 1 (by decide))
    rwa [dot_vec1_730] at hh
  have hw0:w 0≠0:=by
    intro hz;apply F.B1.own 1
    exact G.B1d1.dot_zero_left.mpr (by rw [dot_vec0_730];exact hz)
  let c:=-(w 2/w 0)
  have b11:VecScale730 w ![1,0,-c]:=by
    refine ⟨w 0,hw0,?_⟩
    funext j;fin_cases j <;> simp [hw1,c,hw0,mul_div_cancel₀,mul_comm]
  have b12:=scale_vec2_730 (F.B1.b 2) (F.B1.bNZ 2)
    (by have hh:=G.B1d1.dot_zero_left.mp (F.B1.cross 1 2 (by decide));rwa [dot_vec0_730] at hh)
    (by have hh:=G.B1d0.dot_zero_left.mp (F.B1.cross 0 2 (by decide));rwa [dot_vec1_730] at hh)
  let u:=F.B1.d 2
  have hu2:u 2≠0:=by
    intro hz;apply F.B1.own 2
    exact b12.dot_zero_right.mpr (by rw [dotProduct_comm,dot_vec2_730];exact hz)
  have hu12:u 1+u 2=0:=by
    have hh:=G.B1b0.dot_zero_right.mp (F.B1.cross 2 0 (by decide))
    rwa [dotProduct_comm,dot_p0_730] at hh
  have hu02:u 0-c*u 2=0:=by
    have hh:=b11.dot_zero_right.mp (F.B1.cross 2 1 (by decide))
    simpa [dotProduct,Fin.sum_univ_three,sub_eq_add_neg,mul_comm,u] using hh
  have hu0:u 0=c*u 2:=sub_eq_zero.mp hu02
  have hu1:u 1= -u 2:=by linear_combination hu12
  have d12:VecScale730 u ![c,-1,1]:=by
    refine ⟨u 2,hu2,?_⟩
    funext j;fin_cases j <;> simp [hu0,hu1,mul_comm]
  exact ⟨⟨c,b02,d02,b11,b12,d12⟩⟩

#print axioms BChartScales730_exists
end M3Low223
