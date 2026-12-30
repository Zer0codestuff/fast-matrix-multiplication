import ChartC12Solos730
/-! C0 reciprocal plane. Explicit formulas in both scalar branches,
over arbitrary characteristic, with no division by a chart parameter. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

noncomputable def v9_730 (e:K):Vec3 K:=by classical exact if e=0 then vec2 else ![1,-1,-1]
noncomputable def v3_730 (e a:K):Vec3 K:=by classical exact if e=0 then ![1,-1,-a] else ![-a,a,1+a]
noncomputable def u9_730 (e a:K):Vec3 K:=by classical exact if e=0 then ![a,0,1] else ![1+a,0,a]

structure C0ChartScales730 {T:Tape730 (K:=K)} {D:AxisNormalized730 T} (F:Frames730 T D) where
  a : K
  d1 : VecScale730 (F.C0.d 1) (v3_730 D.eps a)
  d2 : VecScale730 (F.C0.d 2) (v9_730 D.eps)
  b2 : VecScale730 (F.C0.b 2) (u9_730 D.eps a)

theorem C0_chart0_scales730 {T:Tape730 (K:=K)} {D:AxisNormalized730 T}
    (F:Frames730 T D) (G:CrossScales730 F) (he:D.eps=0):Nonempty (C0ChartScales730 F):=by
  classical
  let v:=F.C0.d 2
  have h01:v 0+v 1=0:=by
    have hh:=G.C0b0.dot_zero_right.mp (F.C0.cross 2 0 (by decide))
    rwa [dotProduct_comm,dot_b0_730] at hh
  have hv0:v 0=0:=by
    have hh:=G.C0b1.dot_zero_right.mp (F.C0.cross 2 1 (by decide))
    simpa [dotProduct_comm,dot_b1_730,he] using hh
  have hv1:v 1=0:=by linear_combination h01-hv0
  have d2:VecScale730 v vec2:=scale_vec2_730 _ (F.C0.dNZ 2) hv0 hv1
  let w:=F.C0.d 1
  have hw0:w 0≠0:=by
    intro hz;apply F.C0.own 1
    exact G.C0b1.dot_zero_right.mpr (by rw [dotProduct_comm,dot_b1_730,he,zero_mul,add_zero];exact hz)
  have hw1:w 1= -w 0:=by
    have hh:=G.C0b0.dot_zero_right.mp (F.C0.cross 1 0 (by decide))
    rw [dotProduct_comm,dot_b0_730] at hh
    change w 0+w 1=0 at hh
    linear_combination hh
  let a:=-(w 2/w 0)
  have d1:VecScale730 w ![1,-1,-a]:=by
    refine ⟨w 0,hw0,?_⟩
    funext j;fin_cases j <;> simp [hw1,a,hw0,mul_comm,mul_div_cancel₀]
  let u:=F.C0.b 2
  have hu1:u 1=0:=by
    have hh:=G.C0d0.dot_zero_left.mp (F.C0.cross 0 2 (by decide))
    rwa [dot_vec1_730] at hh
  have hu2:u 2≠0:=by
    intro hz;apply F.C0.own 2
    exact d2.dot_zero_left.mpr (by rw [dot_vec2_730];exact hz)
  have hu0:u 0=a*u 2:=by
    have hh:=d1.dot_zero_left.mp (F.C0.cross 1 2 (by decide))
    have hh':u 0-a*u 2=0:=by simpa [dotProduct,Fin.sum_univ_three,hu1,sub_eq_add_neg,u] using hh
    exact sub_eq_zero.mp hh'
  have b2:VecScale730 u ![a,0,1]:=by
    refine ⟨u 2,hu2,?_⟩
    funext j;fin_cases j <;> simp [hu0,hu1,mul_comm]
  exact ⟨⟨a,by simpa [v3_730,he] using d1,by simpa [v9_730,he] using d2,
    by simpa [u9_730,he] using b2⟩⟩

theorem C0_chart1_scales730 {T:Tape730 (K:=K)} {D:AxisNormalized730 T}
    (F:Frames730 T D) (G:CrossScales730 F) (he:D.eps=1):Nonempty (C0ChartScales730 F):=by
  classical
  let v:=F.C0.d 2
  have h01:v 0+v 1=0:=by
    have hh:=G.C0b0.dot_zero_right.mp (F.C0.cross 2 0 (by decide))
    rwa [dotProduct_comm,dot_b0_730] at hh
  have h02:v 0+v 2=0:=by
    have hh:=G.C0b1.dot_zero_right.mp (F.C0.cross 2 1 (by decide))
    simpa [dotProduct_comm,dot_b1_730,he] using hh
  have hv1:v 1= -v 0:=by linear_combination h01
  have hv2:v 2= -v 0:=by linear_combination h02
  have hv0:v 0≠0:=by
    intro hz;apply F.C0.dNZ 2
    change v=0
    funext j;fin_cases j <;> simp [hv1,hv2,hz]
  have d2:VecScale730 v ![1,-1,-1]:=by
    refine ⟨v 0,hv0,?_⟩
    funext j;fin_cases j <;> simp [hv1,hv2]
  let w:=F.C0.d 1
  let g:=w 0+w 2
  have hg:g≠0:=by
    intro hz;apply F.C0.own 1
    exact G.C0b1.dot_zero_right.mpr (by rw [dotProduct_comm,dot_b1_730,he,one_mul];exact hz)
  have hw1:w 1= -w 0:=by
    have hh:=G.C0b0.dot_zero_right.mp (F.C0.cross 1 0 (by decide))
    rw [dotProduct_comm,dot_b0_730] at hh
    change w 0+w 1=0 at hh
    linear_combination hh
  let a:=-(w 0/g)
  have d1:VecScale730 w ![-a,a,1+a]:=by
    refine ⟨g,hg,?_⟩
    have hga:g*a= -w 0:=by dsimp [a];rw [mul_neg,mul_comm g (w 0/g),div_mul_cancel₀ _ hg]
    funext j;fin_cases j
    · change w 0=g*(-a)
      rw [mul_neg,hga,neg_neg]
    · change w 1=g*a
      rw [hga,hw1]
    · change w 2=g*(1+a)
      rw [mul_add,mul_one,hga]
      dsimp [g];ring
  let u:=F.C0.b 2
  have hu1:u 1=0:=by
    have hh:=G.C0d0.dot_zero_left.mp (F.C0.cross 0 2 (by decide))
    rwa [dot_vec1_730] at hh
  let h:=u 0-u 2
  have hh:h≠0:=by
    intro hz;apply F.C0.own 2
    apply d2.dot_zero_left.mpr
    simpa [dotProduct,Fin.sum_univ_three,hu1,sub_eq_add_neg,h,u] using hz
  have hrel: -a*u 0+(1+a)*u 2=0:=by
    have hh:=d1.dot_zero_left.mp (F.C0.cross 1 2 (by decide))
    simpa [dotProduct,Fin.sum_univ_three,hu1,u] using hh
  have hu2:u 2=a*h:=by dsimp [h];linear_combination hrel
  have hu0:u 0=(1+a)*h:=by dsimp [h];linear_combination hrel
  have b2:VecScale730 u ![1+a,0,a]:=by
    refine ⟨h,hh,?_⟩
    funext j;fin_cases j <;> simp [hu0,hu1,hu2,mul_comm]
  exact ⟨⟨a,by simpa [v3_730,he] using d1,by simpa [v9_730,he] using d2,
    by simpa [u9_730,he] using b2⟩⟩

theorem C0ChartScales730_exists {T:Tape730 (K:=K)} {D:AxisNormalized730 T}
    (F:Frames730 T D) (G:CrossScales730 F):Nonempty (C0ChartScales730 F):=by
  rcases D.heps with he|he
  · exact C0_chart0_scales730 F G he
  · exact C0_chart1_scales730 F G he

#print axioms C0_chart0_scales730
#print axioms C0_chart1_scales730
#print axioms C0ChartScales730_exists
end M3Low223
