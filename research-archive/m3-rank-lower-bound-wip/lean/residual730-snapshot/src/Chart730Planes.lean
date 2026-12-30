import Chart730Table
/-! Exact plane sizes and known crossings in the two 730 charts. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K : Type*} [Field K]

theorem vec0_ne730 : (vec0 : Fin 3→K)≠0 := by
  intro h; have he := congrFun h 0; simpa [vec0] using he
theorem vec1_ne730 : (vec1 : Fin 3→K)≠0 := by
  intro h; have he := congrFun h 1; simpa [vec1] using he
theorem vec2_ne730 : (vec2 : Fin 3→K)≠0 := by
  intro h; have he := congrFun h 2; simpa [vec2] using he
theorem v011_ne730 : (![0,1,1]:Fin 3→K)≠0 := by
  intro h; have he:=congrFun h 1; simpa using he
theorem v110_ne730 : (![1,1,0]:Fin 3→K)≠0 := by
  intro h; have he:=congrFun h 0; simpa using he
theorem v101_ne730 : (![1,0,1]:Fin 3→K)≠0 := by
  intro h; have he:=congrFun h 0; simpa using he

noncomputable def plane730 (T : Tape730 (K:=K)) (r : Fin 3→K) : Finset (Fin 21) := by
  classical
  exact Finset.univ.filter (fun i=>wRow T r i=0)

@[simp] theorem mem_plane730 (T : Tape730 (K:=K)) (r : Fin 3→K) (i : Fin 21) :
    i∈plane730 T r ↔ wRow T r i=0 := by
  classical
  simp [plane730]

theorem plane730_le_seven [IsAlgClosed K] {T : Tape730 (K:=K)} (h : T.BrentExact)
    (a c r s:Fin 3→K) (ha:a≠0) (hc:c≠0) (hr:r≠0) (hs:s≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (h3':(activeSlice T (Matrix.vecMulVec c s)).card=3)
    (hd:Disjoint (activeSlice T (Matrix.vecMulVec a r)) (activeSlice T (Matrix.vecMulVec c s)))
    (i:Fin 21) (hi:i∈activeSlice T (Matrix.vecMulVec c s)) (hx:wRow T r i≠0) :
    (plane730 T r).card≤7 := by
  classical
  have hH : Module.finrank K (dotLin r).ker=2 := by
    have he := nonzeroForm_ker_finrank (dotLin r)
      (fun hz=>hr (dotLin_injective (by simpa using hz)))
    rw [Module.finrank_fintype_fun_eq_card] at he
    simp at he
    omega
  have h8 := exact_plane_capacity8 h.rotate.rotate (by simp) _ hH (plane730 T r)
    (fun j hj=>(wRow_eq_zero_iff T r j).mp ((mem_plane730 T r j).mp hj))
  by_contra! h7
  have he : (plane730 T r).card=8 := by omega
  have hcross := exact_saturated_plane8_no_cross h (by simp) a c r s ha hc hr hs h3 h3' hd _
      he (fun j hj=>(mem_plane730 T r j).mp hj)
  exact hx ((mem_plane730 T r i).mp (hcross hi))

theorem reverse_alpha730 (T : Tape730 (K:=K)) (q p : Fin 3→K) :
    activeSlice T.reverse (Matrix.vecMulVec p q)=activeSlice T.rotate (Matrix.vecMulVec q p) := by
  change activeSlice T.rotate.reverse.rotate _=_
  exact activeSlice_reverse_rotate_outer T.rotate q p

theorem reverse_beta730 (T : Tape730 (K:=K)) (t b : Fin 3→K) :
    activeSlice T.reverse.rotate.rotate (Matrix.vecMulVec b t)=activeSlice T.rotate.rotate (Matrix.vecMulVec t b) := by
  change activeSlice T.rotate.rotate.reverse.rotate _=_
  exact activeSlice_reverse_rotate_outer T.rotate.rotate t b

theorem rev_wRow730 (T : Tape730 (K:=K)) (i : Fin 21) :
    wRow T.reverse vec1 i=(fun p=>T.U i p 1) := by
  funext p
  simp [wRow,MatrixTape.reverse,Matrix.vecMul,dotProduct,vec1,Fin.sum_univ_succ]

theorem cyclic_wRow730 (T : Tape730 (K:=K)) (b : Fin 3→K) (i : Fin 21) :
    wRow T.rotate.rotate b i=Matrix.vecMul b (T.V i) := rfl

theorem rev730_known_row (T : Tape730 (K:=K)) (i : Fin 21) (x y : Fin 3→K)
    (h:T.U i=Matrix.vecMulVec x y) :
    wRow T.reverse vec1 i=y 1 • x := by
  rw [rev_wRow730,h]
  funext p
  simp [Matrix.vecMulVec_apply,mul_comm]

theorem chartZero_U_le_seven [IsAlgClosed K] {T : Tape730 (K:=K)}
    (h:T.BrentExact) (C:Chart730Zero T) : (plane730 T.reverse vec1).card≤7 := by
  have hA1 : activeSlice T.reverse (Matrix.vecMulVec ![1,1,0] vec1)=A1set := by
    rw [reverse_alpha730]; exact C.stations.A1
  have hA0 : activeSlice T.reverse (Matrix.vecMulVec ![0,1,1] vec0)=A0set := by
    rw [reverse_alpha730]; exact C.stations.A0
  apply plane730_le_seven h.reverse ![1,1,0] ![0,1,1] vec1 vec0
    v110_ne730 v011_ne730 vec1_ne730 vec0_ne730
    (by rw [hA1]; decide) (by rw [hA0]; decide)
    (by rw [hA1,hA0]; decide) 0 (by rw [hA0]; decide)
  rw [rev730_known_row T 0 _ _ C.U0]
  simpa using vec2_ne730 (K:=K)

theorem chartOne_U_le_seven [IsAlgClosed K] {T : Tape730 (K:=K)}
    (h:T.BrentExact) (C:Chart730One T) : (plane730 T.reverse vec1).card≤7 := by
  have hA1 : activeSlice T.reverse (Matrix.vecMulVec ![1,1,0] vec1)=A1set := by
    rw [reverse_alpha730]; exact C.stations.A1
  have hA0 : activeSlice T.reverse (Matrix.vecMulVec ![0,1,1] vec0)=A0set := by
    rw [reverse_alpha730]; exact C.stations.A0
  apply plane730_le_seven h.reverse ![1,1,0] ![0,1,1] vec1 vec0
    v110_ne730 v011_ne730 vec1_ne730 vec0_ne730
    (by rw [hA1]; decide) (by rw [hA0]; decide)
    (by rw [hA1,hA0]; decide) 0 (by rw [hA0]; decide)
  rw [rev730_known_row T 0 _ _ C.U0]
  simpa using vec2_ne730 (K:=K)

theorem chartZero_V_le_seven [IsAlgClosed K] {T : Tape730 (K:=K)}
    (h:T.BrentExact) (C:Chart730Zero T) : (plane730 T.rotate.rotate vec0).card≤7 := by
  apply plane730_le_seven h.rotate.rotate vec1 vec0 vec0 ![1,1,0]
    vec1_ne730 vec0_ne730 vec0_ne730 v110_ne730
    (by rw [C.stations.B1]; decide) (by rw [C.stations.B0]; decide)
    (by rw [C.stations.B1,C.stations.B0]; decide) 0
    (by rw [C.stations.B0]; decide)
  rw [wRow_outer _ _ _ _ _ C.V0]
  simpa [dotProduct,vec0,Fin.sum_univ_succ] using vec0_ne730 (K:=K)

theorem chartOne_V_le_seven [IsAlgClosed K] {T : Tape730 (K:=K)}
    (h:T.BrentExact) (C:Chart730One T) : (plane730 T.rotate.rotate ![1,0,1]).card≤7 := by
  apply plane730_le_seven h.rotate.rotate vec1 vec0 ![1,0,1] ![1,1,0]
    vec1_ne730 vec0_ne730 v101_ne730 v110_ne730
    (by rw [C.stations.B1]; decide) (by rw [C.stations.B0]; decide)
    (by rw [C.stations.B1,C.stations.B0]; decide) 0
    (by rw [C.stations.B0]; decide)
  rw [wRow_outer _ _ _ _ _ C.V0]
  simpa [dotProduct,vec0,Fin.sum_univ_succ] using vec0_ne730 (K:=K)

#print axioms plane730_le_seven
#print axioms reverse_alpha730
#print axioms reverse_beta730
#print axioms rev730_known_row
#print axioms chartZero_U_le_seven
#print axioms chartZero_V_le_seven
#print axioms chartOne_U_le_seven
#print axioms chartOne_V_le_seven
end M3Low223
