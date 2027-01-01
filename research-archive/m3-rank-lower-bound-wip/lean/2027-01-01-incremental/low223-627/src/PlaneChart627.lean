import PlaneIncidence627
/-! Exact four plane incidences of the normalized 627 chart.
No extra slot is assumed unassigned here. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K]

def I5A0627:Finset (Fin 21):={1,2,8,10,12}

theorem planeA0_known627 {T:Tape730 (K:=K)} (P:ExactTable627 T):
    ∀i∈I5A0627,wRow T.reverse vec0 i=0:=by
  intro i hi
  simp [I5A0627] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  all_goals change Matrix.vecMul vec0 ((T.U _).transpose)=0
  all_goals rw [P.U _ (by decide)]
  all_goals funext j;fin_cases j <;> simp [Matrix.vecMul,dotProduct,Matrix.transpose_apply,Matrix.vecMulVec_apply,Utable627,Fin.sum_univ_three,vec0,vec1,vec2]

noncomputable def planeA0_data627 {T:Tape730 (K:=K)} (P:ExactTable627 T):PlaneIncidence627 T.reverse:=by
  classical
  refine {
    a:=p0_627, r:=vec0, t:=vec1, b:=vec0, t':=vec0, b':=vec1
    ha:=p0_ne627, hr:=frame_vec0_ne730, ht:=frame_vec1_ne730, hb:=frame_vec0_ne730, ht':=frame_vec0_ne730, hb':=frame_vec1_ne730
    I5:=I5A0627, L:=A0set627, Lmiss:=B0set627, Lother:=B1set627
    h5:=by decide, h3:=by decide, hmiss3:=by decide, hother3:=by decide
    hI5:=planeA0_known627 P
    hL:=?_, hmiss:=?_, hother:=?_
    hsub:=by decide, horth:=by simp [dotProduct,Fin.sum_univ_three,vec0,vec1], hdisj:=by decide
    allB:=?_, i:=0, X:=6, hi:=by decide, hiOther:=by decide, hX:=by decide
    C0:=C0set627, C1:=C2set627, C2:=C1set627, allA:=?_
    a0:=vecJ, r0:=vec0, ha0:=vecJ_ne730, hr0:=frame_vec0_ne730, hC0:=?_, a1:=vec0, r1:=vec2, ha1:=frame_vec0_ne730, hr1:=frame_vec2_ne730, hC1:=?_, a2:=vec1, r2:=vec1, ha2:=frame_vec1_ne730, hr2:=frame_vec1_ne730, hC2:=?_, hC13:=by decide, hC23:=by decide
    hC01:=by decide, hC12:=by decide, hC2miss:=by decide
    hC2orth:=by simp [dotProduct,Fin.sum_univ_three,vec0,vec1,vec2,p0_627,p1_627]
    hCall:=by decide, hXold:=by decide, hC03:=by decide
    h02:=by decide, j0:=0, j1:=5, k:=1, hj0:=by decide, hj0L:=by decide
    hj1:=by decide, hj1L:=by decide, hk:=by decide, hkI:=by decide, hLparts:=by decide
    hC0single:=by decide, hC1single:=by decide }
  · rw [reverse_alpha730];exact P.stations.A0
  · rw [reverse_beta730];exact P.stations.B0
  · rw [reverse_beta730];exact P.stations.B1
  · intro H hH
    obtain ⟨h3,u,v,hu,hv,he⟩:=hH
    have hh:CAtom T.rotate.rotate H:=⟨h3,v,u,hv,hu,(reverse_beta730 T v u).symm.trans he⟩
    exact P.stations.allB H hh
  · intro H hH
    obtain ⟨h3,u,v,hu,hv,he⟩:=hH
    have hh:CAtom T H:=⟨h3,v,u,hv,hu,(activeSlice_reverse_rotate_outer T v u).symm.trans he⟩
    rcases P.stations.allC H hh with he|he|he
    · exact Or.inl he
    · exact Or.inr (Or.inr he)
    · exact Or.inr (Or.inl he)
  · exact (activeSlice_reverse_rotate_outer T vec0 vecJ).trans P.stations.C0
  · exact (activeSlice_reverse_rotate_outer T vec2 vec0).trans P.stations.C2
  · exact (activeSlice_reverse_rotate_outer T vec1 vec1).trans P.stations.C1

def I5A1627:Finset (Fin 21):={0,3,9,10,11}

theorem planeA1_known627 {T:Tape730 (K:=K)} (P:ExactTable627 T):
    ∀i∈I5A1627,wRow T.reverse vec1 i=0:=by
  intro i hi
  simp [I5A1627] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  all_goals change Matrix.vecMul vec1 ((T.U _).transpose)=0
  all_goals rw [P.U _ (by decide)]
  all_goals funext j;fin_cases j <;> simp [Matrix.vecMul,dotProduct,Matrix.transpose_apply,Matrix.vecMulVec_apply,Utable627,Fin.sum_univ_three,vec0,vec1,vec2]

noncomputable def planeA1_data627 {T:Tape730 (K:=K)} (P:ExactTable627 T):PlaneIncidence627 T.reverse:=by
  classical
  refine {
    a:=p1_627, r:=vec1, t:=vec0, b:=vec1, t':=vec1, b':=vec0
    ha:=p1_ne730, hr:=frame_vec1_ne730, ht:=frame_vec0_ne730, hb:=frame_vec1_ne730, ht':=frame_vec1_ne730, hb':=frame_vec0_ne730
    I5:=I5A1627, L:=A1set627, Lmiss:=B1set627, Lother:=B0set627
    h5:=by decide, h3:=by decide, hmiss3:=by decide, hother3:=by decide
    hI5:=planeA1_known627 P
    hL:=?_, hmiss:=?_, hother:=?_
    hsub:=by decide, horth:=by simp [dotProduct,Fin.sum_univ_three,vec0,vec1], hdisj:=by decide
    allB:=?_, i:=1, X:=7, hi:=by decide, hiOther:=by decide, hX:=by decide
    C0:=C0set627, C1:=C1set627, C2:=C2set627, allA:=?_
    a0:=vecJ, r0:=vec0, ha0:=vecJ_ne730, hr0:=frame_vec0_ne730, hC0:=?_, a1:=vec1, r1:=vec1, ha1:=frame_vec1_ne730, hr1:=frame_vec1_ne730, hC1:=?_, a2:=vec0, r2:=vec2, ha2:=frame_vec0_ne730, hr2:=frame_vec2_ne730, hC2:=?_, hC13:=by decide, hC23:=by decide
    hC01:=by decide, hC12:=by decide, hC2miss:=by decide
    hC2orth:=by simp [dotProduct,Fin.sum_univ_three,vec0,vec1,vec2,p0_627,p1_627]
    hCall:=by decide, hXold:=by decide, hC03:=by decide
    h02:=by decide, j0:=1, j1:=4, k:=0, hj0:=by decide, hj0L:=by decide
    hj1:=by decide, hj1L:=by decide, hk:=by decide, hkI:=by decide, hLparts:=by decide
    hC0single:=by decide, hC1single:=by decide }
  · rw [reverse_alpha730];exact P.stations.A1
  · rw [reverse_beta730];exact P.stations.B1
  · rw [reverse_beta730];exact P.stations.B0
  · intro H hH
    obtain ⟨h3,u,v,hu,hv,he⟩:=hH
    have hh:CAtom T.rotate.rotate H:=⟨h3,v,u,hv,hu,(reverse_beta730 T v u).symm.trans he⟩
    exact (P.stations.allB H hh).symm
  · intro H hH
    obtain ⟨h3,u,v,hu,hv,he⟩:=hH
    have hh:CAtom T H:=⟨h3,v,u,hv,hu,(activeSlice_reverse_rotate_outer T v u).symm.trans he⟩
    exact P.stations.allC H hh
  · exact (activeSlice_reverse_rotate_outer T vec0 vecJ).trans P.stations.C0
  · exact (activeSlice_reverse_rotate_outer T vec1 vec1).trans P.stations.C1
  · exact (activeSlice_reverse_rotate_outer T vec2 vec0).trans P.stations.C2

def I5B0627:Finset (Fin 21):={0,5,6,10,12}

theorem planeB0_known627 {T:Tape730 (K:=K)} (P:ExactTable627 T):
    ∀i∈I5B0627,wRow T.rotate.rotate vec1 i=0:=by
  intro i hi
  simp [I5B0627] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  all_goals change Matrix.vecMul vec1 (T.V _)=0
  all_goals rw [P.V _ (by decide)]
  all_goals funext j;fin_cases j <;> simp [Matrix.vecMul,dotProduct,Matrix.vecMulVec_apply,Vtable627,Fin.sum_univ_three,vec0,vec1,vec2,vecJ]

noncomputable def planeB0_data627 {T:Tape730 (K:=K)} (P:ExactTable627 T):PlaneIncidence627 T.rotate.rotate:=by
  classical
  refine {
    a:=vec0, r:=vec1, t:=vec0, b:=p0_627, t':=vec1, b':=p1_627
    ha:=frame_vec0_ne730, hr:=frame_vec1_ne730, ht:=frame_vec0_ne730, hb:=p0_ne627, ht':=frame_vec1_ne730, hb':=p1_ne730
    I5:=I5B0627, L:=B0set627, Lmiss:=A0set627, Lother:=A1set627
    h5:=by decide, h3:=by decide, hmiss3:=by decide, hother3:=by decide
    hI5:=planeB0_known627 P
    hL:=?_, hmiss:=?_, hother:=?_
    hsub:=by decide, horth:=by simp [dotProduct,Fin.sum_univ_three,vec0,vec1], hdisj:=by decide
    allB:=?_, i:=1, X:=8, hi:=by decide, hiOther:=by decide, hX:=by decide
    C0:=C0set627, C1:=C2set627, C2:=C1set627, allA:=?_
    a0:=vec0, r0:=vecJ, ha0:=frame_vec0_ne730, hr0:=vecJ_ne730, hC0:=?_, a1:=vec2, r1:=vec0, ha1:=frame_vec2_ne730, hr1:=frame_vec0_ne730, hC1:=?_, a2:=vec1, r2:=vec1, ha2:=frame_vec1_ne730, hr2:=frame_vec1_ne730, hC2:=?_, hC13:=by decide, hC23:=by decide
    hC01:=by decide, hC12:=by decide, hC2miss:=by decide
    hC2orth:=by simp [dotProduct,Fin.sum_univ_three,vec0,vec1,vec2,p0_627,p1_627]
    hCall:=by decide, hXold:=by decide, hC03:=by decide
    h02:=by decide, j0:=1, j1:=2, k:=0, hj0:=by decide, hj0L:=by decide
    hj1:=by decide, hj1L:=by decide, hk:=by decide, hkI:=by decide, hLparts:=by decide
    hC0single:=by decide, hC1single:=by decide }
  · exact P.stations.B0
  · exact P.stations.A0
  · exact P.stations.A1
  · intro H hH
    exact P.stations.allA H hH
  · intro H hH
    rcases P.stations.allC H hH with he|he|he
    · exact Or.inl he
    · exact Or.inr (Or.inr he)
    · exact Or.inr (Or.inl he)
  · exact P.stations.C0
  · exact P.stations.C2
  · exact P.stations.C1

def I5B1627:Finset (Fin 21):={1,4,7,10,11}

theorem planeB1_known627 {T:Tape730 (K:=K)} (P:ExactTable627 T):
    ∀i∈I5B1627,wRow T.rotate.rotate vec0 i=0:=by
  intro i hi
  simp [I5B1627] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  all_goals change Matrix.vecMul vec0 (T.V _)=0
  all_goals rw [P.V _ (by decide)]
  all_goals funext j;fin_cases j <;> simp [Matrix.vecMul,dotProduct,Matrix.vecMulVec_apply,Vtable627,Fin.sum_univ_three,vec0,vec1,vec2,vecJ]

noncomputable def planeB1_data627 {T:Tape730 (K:=K)} (P:ExactTable627 T):PlaneIncidence627 T.rotate.rotate:=by
  classical
  refine {
    a:=vec1, r:=vec0, t:=vec1, b:=p1_627, t':=vec0, b':=p0_627
    ha:=frame_vec1_ne730, hr:=frame_vec0_ne730, ht:=frame_vec1_ne730, hb:=p1_ne730, ht':=frame_vec0_ne730, hb':=p0_ne627
    I5:=I5B1627, L:=B1set627, Lmiss:=A1set627, Lother:=A0set627
    h5:=by decide, h3:=by decide, hmiss3:=by decide, hother3:=by decide
    hI5:=planeB1_known627 P
    hL:=?_, hmiss:=?_, hother:=?_
    hsub:=by decide, horth:=by simp [dotProduct,Fin.sum_univ_three,vec0,vec1], hdisj:=by decide
    allB:=?_, i:=0, X:=9, hi:=by decide, hiOther:=by decide, hX:=by decide
    C0:=C0set627, C1:=C1set627, C2:=C2set627, allA:=?_
    a0:=vec0, r0:=vecJ, ha0:=frame_vec0_ne730, hr0:=vecJ_ne730, hC0:=?_, a1:=vec1, r1:=vec1, ha1:=frame_vec1_ne730, hr1:=frame_vec1_ne730, hC1:=?_, a2:=vec2, r2:=vec0, ha2:=frame_vec2_ne730, hr2:=frame_vec0_ne730, hC2:=?_, hC13:=by decide, hC23:=by decide
    hC01:=by decide, hC12:=by decide, hC2miss:=by decide
    hC2orth:=by simp [dotProduct,Fin.sum_univ_three,vec0,vec1,vec2,p0_627,p1_627]
    hCall:=by decide, hXold:=by decide, hC03:=by decide
    h02:=by decide, j0:=0, j1:=3, k:=1, hj0:=by decide, hj0L:=by decide
    hj1:=by decide, hj1L:=by decide, hk:=by decide, hkI:=by decide, hLparts:=by decide
    hC0single:=by decide, hC1single:=by decide }
  · exact P.stations.B1
  · exact P.stations.A1
  · exact P.stations.A0
  · intro H hH
    exact (P.stations.allA H hH).symm
  · intro H hH
    exact P.stations.allC H hH
  · exact P.stations.C0
  · exact P.stations.C1
  · exact P.stations.C2

#print axioms planeA0_known627
#print axioms planeA0_data627
#print axioms planeA1_known627
#print axioms planeA1_data627
#print axioms planeB0_known627
#print axioms planeB0_data627
#print axioms planeB1_known627
#print axioms planeB1_data627
end M3Low627
