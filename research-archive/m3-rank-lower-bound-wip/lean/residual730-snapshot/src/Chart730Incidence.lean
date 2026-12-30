import Chart730ZeroGeneral
import Chart730Planes
/-! Exhaustive actual-plane incidence, allowing the unheld own factor
at the opposite solo to lie in the plane. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Atoms M3PlaneFilter
variable {K:Type*} [Field K]

theorem old_station_crosses730 (T:Tape730 (K:=K)) (a r:Fin 3→K)
    (i:Fin 21) (hi:i∈activeSlice T (Matrix.vecMulVec a r)):
    i∉plane730 T r:=by
  intro hm
  have hw: wRow T r i=0:=(mem_plane730 T r i).mp hm
  have hz:T.gamma (Matrix.vecMulVec a r) i=0:=by
    rw [gamma_outer_wRow,hw,zero_dotProduct]
  exact (show T.gamma (Matrix.vecMulVec a r) i≠0 by simpa [activeSlice] using hi) hz

def pv6set730 : Finset (Fin 21):={2,4,6,9,10,11}
def pv5set730 : Finset (Fin 21):={2,4,6,9,10}
def pu5set730 : Finset (Fin 21):={1,3,8,9,10}
def pu6set730 : Finset (Fin 21):={1,3,8,9,10,11}

theorem chartZeroGeneral_V_le_seven [IsAlgClosed K] {T:Tape730 (K:=K)}
    (h:T.BrentExact) (C:Chart730ZeroGeneral T):(plane730 T.rotate.rotate vec0).card≤7:=by
  apply plane730_le_seven h.rotate.rotate vec1 vec0 vec0 ![1,1,0]
    vec1_ne730 vec0_ne730 vec0_ne730 v110_ne730
    (by rw [C.stations.B1];decide) (by rw [C.stations.B0];decide)
    (by rw [C.stations.B1,C.stations.B0];decide) 0 (by rw [C.stations.B0];decide)
  rw [wRow_outer _ _ _ _ _ C.V0]
  simpa [dotProduct,vec0,Fin.sum_univ_succ] using vec0_ne730 (K:=K)

theorem chartZeroGeneral_PV_in {T:Tape730 (K:=K)} (C:Chart730ZeroGeneral T):
    pv6set730⊆plane730 T.rotate.rotate vec0:=by
  intro i hi
  simp [pv6set730] at hi
  rw [mem_plane730]
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [wRow_outer _ _ _ _ _ C.V2];simp [dotProduct,vec0,vec1,Fin.sum_univ_succ]
  · rw [wRow_outer _ _ _ _ _ C.V4];simp [dotProduct,vec0,vec1,Fin.sum_univ_succ]
  · rw [wRow_outer _ _ _ _ _ C.V6];simp [dotProduct,vec0,vec1,Fin.sum_univ_succ]
  · rw [wRow_outer _ _ _ _ _ C.V9];simp [dotProduct,vec0,vec2,Fin.sum_univ_succ]
  · rw [wRow_outer _ _ _ _ _ C.V10];simp [dotProduct,vec0,Fin.sum_univ_succ]
  · rw [wRow_outer _ _ _ _ _ C.V11];simp [dotProduct,vec0,vec2,Fin.sum_univ_succ]

theorem chartZeroGeneral_PV_out {T:Tape730 (K:=K)} (C:Chart730ZeroGeneral T):
    ∀i∈plane730 T.rotate.rotate vec0,i∈pv6set730 ∨ i=7  ∨  13 ≤ i.val:=by
  intro i hi
  by_contra hn
  have hcase:i=0 ∨ i=5 ∨ i=12 ∨ i∈B1set:=by
    have hh:∀j:Fin 21,¬(j∈pv6set730 ∨ j=7  ∨  13 ≤ j.val)→j=0 ∨ j=5 ∨ j=12 ∨ j∈B1set:=by decide
    exact hh i hn
  rcases hcase with rfl|rfl|rfl|hB
  · have hh: wRow T.rotate.rotate vec0 0=vec0:=by
      rw [wRow_outer _ _ _ _ _ C.V0];simp [dotProduct,vec0,Fin.sum_univ_succ]
    exact vec0_ne730 (hh.symm.trans ((mem_plane730 _ _ _).mp hi))
  · have hh:wRow T.rotate.rotate vec0 5=vec2:=by
      rw [wRow_outer _ _ _ _ _ C.V5];simp [dotProduct,vec0,Fin.sum_univ_succ]
    exact vec2_ne730 (hh.symm.trans ((mem_plane730 _ _ _).mp hi))
  · have hh:wRow T.rotate.rotate vec0 12= -vec0:=by
      rw [wRow_outer _ _ _ _ _ C.V12];simp [dotProduct,vec0,Fin.sum_univ_succ]
    exact (neg_ne_zero.mpr vec0_ne730) (hh.symm.trans ((mem_plane730 _ _ _).mp hi))
  · have hb:i∈activeSlice T.rotate.rotate (Matrix.vecMulVec vec1 vec0):=by rwa [C.stations.B1]
    exact old_station_crosses730 _ _ _ i hb hi

theorem chartOne_PV_in {T:Tape730 (K:=K)} (C:Chart730One T):
    pv5set730⊆plane730 T.rotate.rotate ![1,0,1]:=by
  intro i hi
  simp [pv5set730] at hi
  rw [mem_plane730]
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · rw [wRow_outer _ _ _ _ _ C.V2];simp [dotProduct,vec1,Fin.sum_univ_succ]
  · rw [wRow_outer _ _ _ _ _ C.V4];simp [dotProduct,vec1,Fin.sum_univ_succ]
  · rw [wRow_outer _ _ _ _ _ C.V6];simp [dotProduct,vec1,Fin.sum_univ_succ]
  · rw [wRow_outer _ _ _ _ _ C.V9];simp [dotProduct,Fin.sum_univ_succ]
  · rw [wRow_outer _ _ _ _ _ C.V10];simp [dotProduct,Fin.sum_univ_succ]

theorem chartOne_PV_out {T:Tape730 (K:=K)} (C:Chart730One T):
    ∀i∈plane730 T.rotate.rotate ![1,0,1],i∈pv5set730 ∨ i=7  ∨  13 ≤ i.val:=by
  intro i hi
  by_contra hn
  have hcase:i=0 ∨ i=5 ∨ i=11 ∨ i=12 ∨ i∈B1set:=by
    have hh:∀j:Fin 21,¬(j∈pv5set730 ∨ j=7  ∨  13 ≤ j.val)→j=0 ∨ j=5 ∨ j=11 ∨ j=12 ∨ j∈B1set:=by decide
    exact hh i hn
  rcases hcase with rfl|rfl|rfl|rfl|hB
  · have hh:wRow T.rotate.rotate ![1,0,1] 0=vec0:=by
      rw [wRow_outer _ _ _ _ _ C.V0];simp [dotProduct,vec0,Fin.sum_univ_succ]
    exact vec0_ne730 (hh.symm.trans ((mem_plane730 _ _ _).mp hi))
  · have hh:wRow T.rotate.rotate ![1,0,1] 5=vec2:=by
      rw [wRow_outer _ _ _ _ _ C.V5];simp [dotProduct,vec0,Fin.sum_univ_succ]
    exact vec2_ne730 (hh.symm.trans ((mem_plane730 _ _ _).mp hi))
  · have hh:wRow T.rotate.rotate ![1,0,1] 11=vec0:=by
      rw [wRow_outer _ _ _ _ _ C.V11];simp [dotProduct,vec2,Fin.sum_univ_succ]
    exact vec0_ne730 (hh.symm.trans ((mem_plane730 _ _ _).mp hi))
  · have hh:wRow T.rotate.rotate ![1,0,1] 12=(C.z-1) • vec0:=by
      rw [wRow_outer _ _ _ _ _ C.V12]
      simp [dotProduct,Fin.sum_univ_succ,sub_eq_add_neg,add_comm]
    exact (smul_ne_zero (sub_ne_zero.mpr C.hz) vec0_ne730)
      (hh.symm.trans ((mem_plane730 _ _ _).mp hi))
  · have hb:i∈activeSlice T.rotate.rotate (Matrix.vecMulVec vec1 ![1,0,1]):=by rwa [C.stations.B1]
    exact old_station_crosses730 _ _ _ i hb hi

theorem chartOne_PU_in {T:Tape730 (K:=K)} (C:Chart730One T):
    pu5set730⊆plane730 T.reverse vec1:=by
  intro i hi
  simp [pu5set730] at hi
  rw [mem_plane730]
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · rw [rev730_known_row _ _ _ _ C.U1];simp
  · rw [rev730_known_row _ _ _ _ C.U3];simp
  · rw [rev730_known_row _ _ _ _ C.U8];simp
  · rw [rev730_known_row _ _ _ _ C.U9];simp
  · rw [rev730_known_row _ _ _ _ C.U10];simp [vec2]

theorem chartOne_PU_11 {T:Tape730 (K:=K)} (C:Chart730One T):
    11∈plane730 T.reverse vec1↔C.z=0:=by
  rw [mem_plane730,rev730_known_row _ _ _ _ C.U11]
  change (-C.z) • vec2=0↔_
  simp [smul_eq_zero,vec2_ne730]

theorem chartOne_PU_out {T:Tape730 (K:=K)} (C:Chart730One T):
    ∀i∈plane730 T.reverse vec1,i∈pu5set730 ∨ i=5 ∨ (i=11∧C.z=0)  ∨  13 ≤ i.val:=by
  intro i hi
  have hh:∀j:Fin 21,j∈pu5set730 ∨ j=5 ∨ j=11  ∨  13 ≤ j.val ∨ j=0 ∨ j=7 ∨ j=12 ∨ j∈A1set:=by decide
  rcases hh i with hknown|rfl|rfl|hunknown|rfl|rfl|rfl|hA
  · exact Or.inl hknown
  · simp
  · simp [(chartOne_PU_11 C).mp hi]
  · exact Or.inr (Or.inr (Or.inr hunknown))
  · have hh:wRow T.reverse vec1 0=vec2:=by
      rw [rev730_known_row _ _ _ _ C.U0];simp
    exact False.elim (vec2_ne730 (hh.symm.trans ((mem_plane730 _ _ _).mp hi)))
  · have hh:wRow T.reverse vec1 7=![1,-1,1]:=by
      rw [rev730_known_row _ _ _ _ C.U7];simp
    have hz:(![1,-1,1]:Fin 3→K)≠0:=by
      intro he;have h0:=congrFun he 0;simpa using h0
    exact False.elim (hz (hh.symm.trans ((mem_plane730 _ _ _).mp hi)))
  · have hh:wRow T.reverse vec1 12=vec2:=by
      rw [rev730_known_row _ _ _ _ C.U12];simp [vec1]
    exact False.elim (vec2_ne730 (hh.symm.trans ((mem_plane730 _ _ _).mp hi)))
  · have hb:i∈activeSlice T.reverse (Matrix.vecMulVec ![1,1,0] vec1):=by
      rw [reverse_alpha730,C.stations.A1];exact hA
    exact False.elim (old_station_crosses730 _ _ _ i hb hi)

#print axioms chartOne_PU_in
#print axioms chartOne_PU_11
#print axioms chartOne_PU_out
#print axioms chartZeroGeneral_V_le_seven
#print axioms chartZeroGeneral_PV_in
#print axioms chartZeroGeneral_PV_out
#print axioms chartOne_PV_in
#print axioms chartOne_PV_out
end M3Low223
