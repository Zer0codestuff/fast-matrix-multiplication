import ChartCrossScales730
/-! The two A triples determine the remaining A-held coordinates by
ordinary reciprocal pairings. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

theorem dot_vec0_730 (v:Vec3 K):dotProduct vec0 v=v 0:=by simp [dotProduct,Fin.sum_univ_three,vec0]
theorem dot_vec1_730 (v:Vec3 K):dotProduct vec1 v=v 1:=by simp [dotProduct,Fin.sum_univ_three,vec1]
theorem dot_vec2_730 (v:Vec3 K):dotProduct vec2 v=v 2:=by simp [dotProduct,Fin.sum_univ_three,vec2]
theorem dot_vecJ_730 (v:Vec3 K):dotProduct vecJ v=v 0+v 1+v 2:=by simp [dotProduct,Fin.sum_univ_three,vecJ]
theorem dot_p0_730 (v:Vec3 K):dotProduct p0_730 v=v 1+v 2:=by simp [dotProduct,Fin.sum_univ_three,p0_730]
theorem dot_p1_730 (v:Vec3 K):dotProduct p1_730 v=v 0+v 1:=by simp [dotProduct,Fin.sum_univ_three,p1_730]
theorem dot_b0_730 (v:Vec3 K):dotProduct b0_730 v=v 0+v 1:=dot_p1_730 v
theorem dot_b1_730 (e:K) (v:Vec3 K):dotProduct (b1_730 e) v=v 0+e*v 2:=by simp [dotProduct,Fin.sum_univ_three,b1_730]

theorem scale_vec2_730 (v:Vec3 K) (hn:v≠0) (h0:v 0=0) (h1:v 1=0):VecScale730 v vec2:=by
  have he:v=v 2•vec2:=by funext j;fin_cases j <;> simp [h0,h1,vec2]
  exact ⟨v 2,fun hz=>hn (by rw [he,hz,zero_smul]),he⟩

theorem scale_vec1_730 (v:Vec3 K) (hn:v≠0) (h0:v 0=0) (h2:v 2=0):VecScale730 v vec1:=by
  have he:v=v 1•vec1:=by funext j;fin_cases j <;> simp [h0,h2,vec1]
  exact ⟨v 1,fun hz=>hn (by rw [he,hz,zero_smul]),he⟩

theorem scale_minus_vec1_730 (v:Vec3 K) (hn:v≠0) (h0:v 0=0) (h2:v 2=0):VecScale730 v ![0,-1,0]:=by
  have he:v=(-v 1)•(![0,-1,0]:Vec3 K):=by funext j;fin_cases j <;> simp [h0,h2]
  exact ⟨-v 1,fun hz=>hn (by rw [he,hz,zero_smul]),he⟩

theorem scale_minus101_730 (v:Vec3 K) (hn:v≠0) (h1:v 1=0) (hJ:v 0+v 1+v 2=0):
    VecScale730 v ![-1,0,1]:=by
  have h0:v 0= -v 2:=by linear_combination hJ-h1
  have he:v=v 2•(![-1,0,1]:Vec3 K):=by funext j;fin_cases j <;> simp [h0,h1]
  exact ⟨v 2,fun hz=>hn (by rw [he,hz,zero_smul]),he⟩

structure AChartScales730 {T:Tape730 (K:=K)} {D:AxisNormalized730 T} (F:Frames730 T D) where
  d : K
  b02 : VecScale730 (F.A0.b 2) vec2
  d12 : VecScale730 (F.A1.d 2) ![-1,0,1]
  b12 : VecScale730 (F.A1.b 2) ![0,d,1]
  d11 : VecScale730 (F.A1.d 1) ![d-1,1,-d]

theorem AChartScales730_exists {T:Tape730 (K:=K)} {D:AxisNormalized730 T}
    (F:Frames730 T D) (G:CrossScales730 F):Nonempty (AChartScales730 F):=by
  have h0:=G.A0d0.dot_zero_left.mp (F.A0.cross 0 2 (by decide))
  have h1:=G.A0d1.dot_zero_left.mp (F.A0.cross 1 2 (by decide))
  have b02:=scale_vec2_730 _ (F.A0.bNZ 2) (by rwa [dot_vec0_730] at h0) (by rwa [dot_vec1_730] at h1)
  have hJ:=G.A1b0.dot_zero_right.mp (F.A1.cross 2 0 (by decide))
  have hJ':(F.A1.d 2) 0+(F.A1.d 2) 1+(F.A1.d 2) 2=0:=by rwa [dotProduct_comm,dot_vecJ_730] at hJ
  have h1':(F.A1.d 2) 1=0:=by
    have hh:=G.A1b1.dot_zero_right.mp (F.A1.cross 2 1 (by decide))
    rwa [dotProduct_comm,dot_vec1_730] at hh
  have d12:=scale_minus101_730 _ (F.A1.dNZ 2) h1' hJ'
  let u:=F.A1.b 2
  have hu0:u 0=0:=by
    have hh:=G.A1d0.dot_zero_left.mp (F.A1.cross 0 2 (by decide))
    rwa [dot_vec0_730] at hh
  have hu2:u 2≠0:=by
    intro hz
    apply F.A1.own 2
    apply d12.dot_zero_left.mpr
    simp [dotProduct,Fin.sum_univ_three,hu0,hz,u]
  let d:=u 1/u 2
  have b12:VecScale730 u ![0,d,1]:=by
    refine ⟨u 2,hu2,?_⟩
    funext j;fin_cases j <;> simp [hu0,d,hu2,mul_div_cancel₀,mul_comm]
  let w:=F.A1.d 1
  have hw1:w 1≠0:=by
    intro hz
    exact F.A1.own 1 (G.A1b1.dot_zero_right.mpr (by rw [dotProduct_comm,dot_vec1_730];exact hz))
  have hwJ:w 0+w 1+w 2=0:=by
    have hh:=G.A1b0.dot_zero_right.mp (F.A1.cross 1 0 (by decide))
    rwa [dotProduct_comm,dot_vecJ_730] at hh
  have hwd:d*w 1+w 2=0:=by
    have hh:=b12.dot_zero_right.mp (F.A1.cross 1 2 (by decide))
    simpa [dotProduct,Fin.sum_univ_three,mul_comm,w] using hh
  have hw2:w 2= -d*w 1:=by linear_combination hwd
  have hw0:w 0=(d-1)*w 1:=by linear_combination hwJ-hwd
  have d11:VecScale730 w ![d-1,1,-d]:=by
    refine ⟨w 1,hw1,?_⟩
    funext j;fin_cases j <;> simp [hw0,hw2,mul_comm]
  exact ⟨⟨d,b02,d12,b12,d11⟩⟩

#print axioms AChartScales730_exists
end M3Low223
