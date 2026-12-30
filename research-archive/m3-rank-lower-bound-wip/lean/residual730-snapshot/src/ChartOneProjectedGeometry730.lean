import SelectorKnownOutside730
import Chart730Table
/-! All two-known-extra projection ranks and reciprocal nonmembership
guards for chart1 exact5 and exact6. The unknown third label is not
assumed unassigned or rank-one. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K]

theorem colProj_outer730 (q a r:Fin 3→K) (j0:Fin 3):
    colProj730 q j0 (Matrix.vecMulVec a r)=Matrix.vecMulVec (q j0•a-a j0•q) r:=by
  ext j s
  change crossCol q j0 j s (Matrix.vecMulVec a r)=_
  simp [crossCol,Matrix.vecMulVec_apply]
  ring

theorem independent_pair_coordinates730 (A B:Mat3 (K:=K)) (i j k l:Fin 3)
    (h:A i j*B k l-A k l*B i j≠0):LinearIndependent K (![A,B]:Fin 2→Mat3 (K:=K)):=by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc n
  rw [Fin.sum_univ_two] at hc
  have he1:=congrFun (congrFun hc i) j
  have he2:=congrFun (congrFun hc k) l
  change c 0*A i j+c 1*B i j=0 at he1
  change c 0*A k l+c 1*B k l=0 at he2
  have h0:c 0=0:=(mul_eq_zero.mp (show c 0*(A i j*B k l-A k l*B i j)=0 by
    linear_combination B k l*he1-B i j*he2)).resolve_right h
  have h1:c 1=0:=(mul_eq_zero.mp (show c 1*(A i j*B k l-A k l*B i j)=0 by
    linear_combination A i j*he2-A k l*he1)).resolve_right h
  fin_cases n <;> assumption

theorem chartOne_PU_projected_geometry730 {T:Tape730 (K:=K)} (C:Chart730One T):
    let S:=T.reverse
    let q:Fin 3→K:=![0,C.d,1]
    let t:Fin 3→K:=![1,0,1]
    LinearIndependent K (![colProj730 q 2 (S.V 9),colProj730 q 2 (S.V 10)]:Fin 2→Mat3 (K:=K))∧
    LinearIndependent K (![colProj730 t 0 (S.W 9),colProj730 t 0 (S.W 10)]:Fin 2→Mat3 (K:=K))∧
    (∀l∈({1,3}:Finset (Fin 21)),colProj730 q 2 (S.V l)∉K∙colProj730 q 2 (S.V 9))∧
    (∀l∈({1,3}:Finset (Fin 21)),colProj730 q 2 (S.V l)∉K∙colProj730 q 2 (S.V 10)):=by
  classical
  let S:=T.reverse
  let q:Fin 3→K:=![0,C.d,1]
  let t:Fin 3→K:=![1,0,1]
  let Jp:Fin 3→K:=![1,1-C.d,0]
  have hV9:colProj730 q 2 (S.V 9)=Matrix.vecMulVec Jp ![1,-1,-1]:=by
    change colProj730 q 2 (T.V 9).transpose=_
    rw [C.V9,Matrix.transpose_vecMulVec,colProj_outer730]
    congr 1
    funext j;fin_cases j <;> simp [q,Jp,vecJ]
  have hV10:colProj730 q 2 (S.V 10)=Matrix.vecMulVec vec1 ![-1,C.b,1]:=by
    change colProj730 q 2 (T.V 10).transpose=_
    rw [C.V10,Matrix.transpose_vecMulVec,colProj_outer730]
    congr 1
    funext j;fin_cases j <;> simp [q,vec1]
  have hV1:colProj730 q 2 (S.V 1)=Matrix.vecMulVec vec1 vec0:=by
    change colProj730 q 2 (T.V 1).transpose=_
    rw [C.V1,Matrix.transpose_vecMulVec,colProj_outer730]
    congr 1
    funext j;fin_cases j <;> simp [q,vec1]
  have hV3:colProj730 q 2 (S.V 3)=Matrix.vecMulVec Jp ![-C.a,C.a,1+C.a]:=by
    change colProj730 q 2 (T.V 3).transpose=_
    rw [C.V3,Matrix.transpose_vecMulVec,colProj_outer730]
    congr 1
    funext j;fin_cases j <;> simp [q,Jp,vecJ]
  have hW9:colProj730 t 0 (S.W 9)=Matrix.vecMulVec (-vec2) vec0:=by
    change colProj730 t 0 (T.U 9).transpose=_
    rw [C.U9,Matrix.transpose_vecMulVec,colProj_outer730]
    congr 1
    funext j;fin_cases j <;> simp [t,vec2] <;> ring
  have hW10:colProj730 t 0 (S.W 10)=Matrix.vecMulVec vec2 vec1:=by
    change colProj730 t 0 (T.U 10).transpose=_
    rw [C.U10,Matrix.transpose_vecMulVec,colProj_outer730]
    congr 1
    funext j;fin_cases j <;> simp [t,vec2]
  refine ⟨?_,?_,?_,?_⟩
  · rw [hV9,hV10]
    apply independent_pair_coordinates730 _ _ 0 0 1 2
    simp [Jp,vec1,Matrix.vecMulVec_apply]
  · rw [hW9,hW10]
    apply independent_pair_coordinates730 _ _ 2 0 2 1
    simp [vec2,vec0,vec1,Matrix.vecMulVec_apply]
  · intro l hl hmem
    simp at hl
    rcases hl with rfl|rfl
    · rw [hV1,hV9] at hmem
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hmem
      have hh:=congrFun (congrFun hc 0) 0
      have hc0:c=0:=by simpa [Jp,vec1,vec0,Matrix.vecMulVec_apply] using hh
      have hh':=congrFun (congrFun hc 1) 0
      simpa [hc0,vec1,vec0,Matrix.vecMulVec_apply] using hh'
    · rw [hV3,hV9] at hmem
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hmem
      have hh:=congrFun (congrFun hc 0) 0
      have hh':=congrFun (congrFun hc 0) 2
      simp [Jp,Matrix.vecMulVec_apply] at hh hh'
      exact one_ne_zero (by linear_combination -(hh+hh'))
  · intro l hl hmem
    simp at hl
    rcases hl with rfl|rfl
    · rw [hV1,hV10] at hmem
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hmem
      have hh:=congrFun (congrFun hc 1) 2
      have hc0:c=0:=by simpa [vec1,vec0,Matrix.vecMulVec_apply] using hh
      have hh':=congrFun (congrFun hc 1) 0
      simpa [hc0,vec1,vec0,Matrix.vecMulVec_apply] using hh'
    · rw [hV3,hV10] at hmem
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hmem
      have hh:=congrFun (congrFun hc 0) 0
      have hh':=congrFun (congrFun hc 0) 2
      simp [Jp,vec1,Matrix.vecMulVec_apply] at hh hh'
      exact one_ne_zero (by linear_combination -(hh+hh'))

theorem chartOne_PV_projected_geometry730 {T:Tape730 (K:=K)} (C:Chart730One T):
    let S:=T.rotate.rotate
    let q:Fin 3→K:=![C.c,-1,1]
    let t:Fin 3→K:=vec1
    LinearIndependent K (![colProj730 q 2 (S.V 9),colProj730 q 2 (S.V 10)]:Fin 2→Mat3 (K:=K))∧
    LinearIndependent K (![colProj730 t 1 (S.W 9),colProj730 t 1 (S.W 10)]:Fin 2→Mat3 (K:=K))∧
    (∀l∈({2,4}:Finset (Fin 21)),colProj730 q 2 (S.V l)∉K∙colProj730 q 2 (S.V 9))∧
    (∀l∈({2,4}:Finset (Fin 21)),colProj730 q 2 (S.V l)∉K∙colProj730 q 2 (S.V 10)):=by
  classical
  let S:=T.rotate.rotate
  let q:Fin 3→K:=![C.c,-1,1]
  let t:Fin 3→K:=vec1
  have hV9:colProj730 q 2 (S.V 9)=Matrix.vecMulVec vec0 ![1+C.a,0,C.a]:=by
    change colProj730 q 2 (T.U 9)=_
    rw [C.U9,colProj_outer730]
    congr 1
    funext j;fin_cases j <;> simp [q,vec0]
  have hV10:colProj730 q 2 (S.V 10)=Matrix.vecMulVec vec1 vec2:=by
    change colProj730 q 2 (T.U 10)=_
    rw [C.U10,colProj_outer730]
    congr 1
    funext j;fin_cases j <;> simp [q,vec1]
  have hV2:colProj730 q 2 (S.V 2)=Matrix.vecMulVec vec0 ![1,1,0]:=by
    change colProj730 q 2 (T.U 2)=_
    rw [C.U2,colProj_outer730]
    congr 1
    funext j;fin_cases j <;> simp [q,vec0]
  have hV4:colProj730 q 2 (S.V 4)=Matrix.vecMulVec vec1 ![0,1,-C.b]:=by
    change colProj730 q 2 (T.U 4)=_
    rw [C.U4,colProj_outer730]
    congr 1
    funext j;fin_cases j <;> simp [q,vec1]
  have hW9:colProj730 t 1 (S.W 9)=Matrix.vecMulVec ![1,0,-1] vecJ:=by
    change colProj730 t 1 (T.V 9)=_
    rw [C.V9,colProj_outer730]
    congr 1
    funext j;fin_cases j <;> simp [t,vec1]
  have hW10:colProj730 t 1 (S.W 10)=Matrix.vecMulVec ![-1,0,1] vec1:=by
    change colProj730 t 1 (T.V 10)=_
    rw [C.V10,colProj_outer730]
    congr 1
    funext j;fin_cases j <;> simp [t,vec1]
  refine ⟨?_,?_,?_,?_⟩
  · rw [hV9,hV10]
    by_cases ha:C.a=0
    · apply independent_pair_coordinates730 _ _ 0 0 1 2
      simp [vec0,vec1,vec2,Matrix.vecMulVec_apply,ha]
    · apply independent_pair_coordinates730 _ _ 0 2 1 2
      simpa [vec0,vec1,vec2,Matrix.vecMulVec_apply] using ha
  · rw [hW9,hW10]
    apply independent_pair_coordinates730 _ _ 0 0 0 1
    simp [vecJ,vec1,Matrix.vecMulVec_apply]
  · intro l hl hmem
    simp at hl
    rcases hl with rfl|rfl
    · rw [hV2,hV9] at hmem
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hmem
      have hh:=congrFun (congrFun hc 0) 1
      simpa [vec0,Matrix.vecMulVec_apply] using hh
    · rw [hV4,hV9] at hmem
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hmem
      have hh:=congrFun (congrFun hc 1) 1
      simpa [vec0,vec1,Matrix.vecMulVec_apply] using hh
  · intro l hl hmem
    simp at hl
    rcases hl with rfl|rfl
    · rw [hV2,hV10] at hmem
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hmem
      have hh:=congrFun (congrFun hc 0) 1
      simpa [vec0,vec1,vec2,Matrix.vecMulVec_apply] using hh
    · rw [hV4,hV10] at hmem
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hmem
      have hh:=congrFun (congrFun hc 1) 1
      simpa [vec1,vec2,Matrix.vecMulVec_apply] using hh

#print axioms colProj_outer730
#print axioms independent_pair_coordinates730
#print axioms chartOne_PU_projected_geometry730
#print axioms chartOne_PV_projected_geometry730
end M3Low223
