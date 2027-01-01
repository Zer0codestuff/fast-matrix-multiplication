import PairFiveTerminal627
/-! Each of the two opposite one-miss plane pairs cannot both
have their known minimum of five labels. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

def common0_627:Finset (Fin 21):=(Finset.univ\I5A0627)\A0set627
def common1_627:Finset (Fin 21):=(Finset.univ\I5A1627)\A1set627

theorem common0_B627:common0_627=(Finset.univ\I5B0627)\B0set627:=by decide
theorem common1_B627:common1_627=(Finset.univ\I5B1627)\B1set627:=by decide

theorem common0_kill627 {T:Tape730 (K:=K)} (C:ExactTable627 T)
    (p t:Vec3 K) (i:Fin 21) (hi:i∉common0_627) (h10:i≠10) (h12:i≠12):
    T.alpha (Matrix.vecMulVec vec2 p) i*T.beta (Matrix.vecMulVec t vec2) i=0:=by
  have hc:∀i:Fin 21,i∉common0_627→i≠10→i≠12→i=0∨i=1∨i=2∨i=5∨i=6∨i=8:=by decide
  rcases hc i hi h10 h12 with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [alpha_outer_held730 _ _ _ _ _ _ (C.U 0 (by decide))];simp [Utable627,dotProduct,Fin.sum_univ_three,vec0,vec2]
  · rw [alpha_outer_held730 _ _ _ _ _ _ (C.U 1 (by decide))];simp [Utable627,dotProduct,Fin.sum_univ_three,vec1,vec2]
  · rw [alpha_outer_held730 _ _ _ _ _ _ (C.U 2 (by decide))];simp [Utable627,dotProduct,Fin.sum_univ_three,vec1,vec2]
  · rw [beta_outer_held730 _ _ _ _ _ _ (C.V 5 (by decide))];simp [Vtable627,dotProduct,Fin.sum_univ_three,vec0,vec2]
  · rw [beta_outer_held730 _ _ _ _ _ _ (C.V 6 (by decide))];simp [Vtable627,dotProduct,Fin.sum_univ_three,vec0,vec2]
  · rw [alpha_outer_held730 _ _ _ _ _ _ (C.U 8 (by decide))];simp [Utable627,dotProduct,Fin.sum_univ_three,vec1,vec2]

theorem common1_kill627 {T:Tape730 (K:=K)} (C:ExactTable627 T)
    (p t:Vec3 K) (i:Fin 21) (hi:i∉common1_627) (h10:i≠10) (h11:i≠11):
    T.alpha (Matrix.vecMulVec vec2 p) i*T.beta (Matrix.vecMulVec t vec2) i=0:=by
  have hc:∀i:Fin 21,i∉common1_627→i≠10→i≠11→i=0∨i=1∨i=3∨i=4∨i=7∨i=9:=by decide
  rcases hc i hi h10 h11 with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [alpha_outer_held730 _ _ _ _ _ _ (C.U 0 (by decide))];simp [Utable627,dotProduct,Fin.sum_univ_three,vec0,vec2]
  · rw [alpha_outer_held730 _ _ _ _ _ _ (C.U 1 (by decide))];simp [Utable627,dotProduct,Fin.sum_univ_three,vec1,vec2]
  · rw [alpha_outer_held730 _ _ _ _ _ _ (C.U 3 (by decide))];simp [Utable627,dotProduct,Fin.sum_univ_three,vec0,vec2]
  · rw [beta_outer_held730 _ _ _ _ _ _ (C.V 4 (by decide))];simp [Vtable627,dotProduct,Fin.sum_univ_three,vec1,vec2]
  · rw [beta_outer_held730 _ _ _ _ _ _ (C.V 7 (by decide))];simp [Vtable627,dotProduct,Fin.sum_univ_three,vec1,vec2]
  · rw [alpha_outer_held730 _ _ _ _ _ _ (C.U 9 (by decide))];simp [Utable627,dotProduct,Fin.sum_univ_three,vec0,vec2]

theorem pair0_five_impossible627 {T:Tape730 (K:=K)} (C:ExactTable627 T)
    (hA:(planeA0_data627 C).I.card=5) (hB:(planeB0_data627 C).I.card=5):False:=by
  classical
  let A:=planeA0_data627 C
  let B:=planeB0_data627 C
  have hAe:A.I=A.I5:=by
    symm;apply Finset.eq_of_subset_of_card_le A.hsub_I5
    rw [A.h5,hA]
  have hBe:B.I=B.I5:=by
    symm;apply Finset.eq_of_subset_of_card_le B.hsub_I5
    rw [B.h5,hB]
  obtain ⟨PA⟩:Nonempty (FiveProbe627 T.reverse vec0 common0_627):=(fiveA0_data627 C).probes C.exact.reverse hAe
  have hQ:(Finset.univ\B.I5)\B.L=common0_627:=by exact common0_B627.symm
  obtain ⟨QB⟩:Nonempty (FiveProbe627 T.rotate.rotate vec1 common0_627):=by
    rw [←hQ]
    exact (fiveB0_data627 C).probes C.exact.rotate.rotate hBe
  exact paired_exact5_impossible627 C.exact vec0 vec1 frame_vec0_ne730
    (by simp [dotProduct,Fin.sum_univ_three,vec0,vec1])
    common0_627 I5A0627 (by decide) (by decide) hAe.symm (by decide) PA QB
    (by simp [dotProduct,Fin.sum_univ_three,vec0,vec2])
    (by simp [dotProduct,Fin.sum_univ_three,vec1,vec2]) 10 12 (common0_kill627 C)

theorem pair1_five_impossible627 {T:Tape730 (K:=K)} (C:ExactTable627 T)
    (hA:(planeA1_data627 C).I.card=5) (hB:(planeB1_data627 C).I.card=5):False:=by
  classical
  let A:=planeA1_data627 C
  let B:=planeB1_data627 C
  have hAe:A.I=A.I5:=by
    symm;apply Finset.eq_of_subset_of_card_le A.hsub_I5
    rw [A.h5,hA]
  have hBe:B.I=B.I5:=by
    symm;apply Finset.eq_of_subset_of_card_le B.hsub_I5
    rw [B.h5,hB]
  obtain ⟨PA⟩:Nonempty (FiveProbe627 T.reverse vec1 common1_627):=(fiveA1_data627 C).probes C.exact.reverse hAe
  have hQ:(Finset.univ\B.I5)\B.L=common1_627:=by exact common1_B627.symm
  obtain ⟨QB⟩:Nonempty (FiveProbe627 T.rotate.rotate vec0 common1_627):=by
    rw [←hQ]
    exact (fiveB1_data627 C).probes C.exact.rotate.rotate hBe
  exact paired_exact5_impossible627 C.exact vec1 vec0 frame_vec1_ne730
    (by simp [dotProduct,Fin.sum_univ_three,vec0,vec1])
    common1_627 I5A1627 (by decide) (by decide) hAe.symm (by decide) PA QB
    (by simp [dotProduct,Fin.sum_univ_three,vec1,vec2])
    (by simp [dotProduct,Fin.sum_univ_three,vec0,vec2]) 10 11 (common1_kill627 C)

#print axioms common0_kill627
#print axioms common1_kill627
#print axioms pair0_five_impossible627
#print axioms pair1_five_impossible627
end M3Low627
