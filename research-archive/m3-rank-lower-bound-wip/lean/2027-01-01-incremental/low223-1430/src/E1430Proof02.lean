import E1430Proof02B


/- Exact body of PlaneIncidence1430.lean; imports hoisted. -/
/-! Known seven/known six membership from the actual reciprocal factors,
without fixing any physical gauge. -/
open scoped Matrix BigOperators
namespace M3Low1430
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem SB_old_miss1430 (R:Raw1430 K):
    dotProduct (R.B.col 0) (R.C.row 0)=0∧dotProduct (R.B.col 0) (R.C.row 1)=0:=by
  have D:=raw1430_geometry R
  constructor
  · rw [dotProduct_comm]; exact (D.CB 0 0).mpr (by decide)
  · rw [dotProduct_comm]; exact (D.CB 1 0).mpr (by decide)

theorem SB_extra6_plane1430 (R:Raw1430 K) (F:FramesB1430 R):
    wRow (SB1430 R) (R.B.col 0) 6=0:=by
  have h0:(SB1430 R).V 0=Matrix.vecMulVec (F.C0.d 0) (R.B.col 0):=F.C0.hV 0
  have hA0:(SB1430 R).V 0=Matrix.vecMulVec (R.A.row 0) (F.A0.b 0):=F.A0.hU 0
  have he:R.B.col 0∈K∙F.A0.b 0:=outer_same_row1430 _ _ _ _ (F.C0.dNZ 0) (h0.symm.trans hA0)
  rw [wRow_outer1430 _ _ _ _ (F.A0.hV 2)]
  have hc:=dot_zero_of_span1430 _ _ _ he (by rw [dotProduct_comm];exact F.A0.cross 2 0 (by decide))
  rw [hc,zero_smul]

theorem SB_IB7_plane1430 (R:Raw1430 K) (F:FramesB1430 R):
    ∀i∈IB7_1430,wRow (SB1430 R) (R.B.col 0) i=0:=by
  have hm:=SB_old_miss1430 R
  intro i hi
  have hi':i=1∨i=3∨i=4∨i=5∨i=6∨i=9∨i=10:=by simpa [IB7_1430] using hi
  rcases hi' with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [wRow_outer1430 _ _ _ _ (F.B0.hU 0),hm.1,zero_smul]
  · rw [wRow_outer1430 _ _ _ _ (F.B0.hU 1),hm.1,zero_smul]
  · rw [wRow_outer1430 _ _ _ _ (F.B1.hU 0),hm.2,zero_smul]
  · rw [wRow_outer1430 _ _ _ _ (F.B1.hU 1),hm.2,zero_smul]
  · exact SB_extra6_plane1430 R F
  · rw [wRow_outer1430 _ _ _ _ (F.B0.hU 2),hm.1,zero_smul]
  · rw [wRow_outer1430 _ _ _ _ (F.B1.hU 2),hm.2,zero_smul]

theorem SA_extra_plane1430 (R:Raw1430 K) (F:HeldFrames1430 R):
    wRow (SA1430 R) (R.A.row 0) 2=0∧
    wRow (SA1430 R) (R.A.row 0) 7=0∧
    wRow (SA1430 R) (R.A.row 0) 8=0:=by
  have h0:R.T.W 0=Matrix.vecMulVec (F.A0.d 0) (R.A.row 0):=F.A0.hV 0
  have hB0:R.T.W 0=Matrix.vecMulVec (R.B.col 0) (F.B0.b 0):=F.B0.hU 0
  have h1:R.T.W 1=Matrix.vecMulVec (F.A0.d 1) (R.A.row 0):=F.A0.hV 1
  have hB1:R.T.W 1=Matrix.vecMulVec (R.B.col 1) (F.B1.b 0):=F.B1.hU 0
  have he0:R.A.row 0∈K∙F.B0.b 0:=outer_same_row1430 _ _ _ _ (F.A0.dNZ 0) (h0.symm.trans hB0)
  have he1:R.A.row 0∈K∙F.B1.b 0:=outer_same_row1430 _ _ _ _ (F.A0.dNZ 1) (h1.symm.trans hB1)
  have hz0:dotProduct (R.A.row 0) (F.B0.d 1)=0:=
    dot_zero_of_span1430 _ _ _ he0 (by rw [dotProduct_comm];exact F.B0.cross 1 0 (by decide))
  have hz1:dotProduct (R.A.row 0) (F.B0.d 2)=0:=
    dot_zero_of_span1430 _ _ _ he0 (by rw [dotProduct_comm];exact F.B0.cross 2 0 (by decide))
  have hz2:dotProduct (R.A.row 0) (F.B1.d 2)=0:=
    dot_zero_of_span1430 _ _ _ he1 (by rw [dotProduct_comm];exact F.B1.cross 2 0 (by decide))
  refine ⟨?_,?_,?_⟩
  · rw [wRow_outer1430 _ _ _ _ (F.B0.hV 1),hz0,zero_smul]
  · rw [wRow_outer1430 _ _ _ _ (F.B0.hV 2),hz1,zero_smul]
  · rw [wRow_outer1430 _ _ _ _ (F.B1.hV 2),hz2,zero_smul]

theorem SA_IA6_plane1430 (R:Raw1430 K) (F:HeldFrames1430 R):
    ∀i∈IA6_1430,wRow (SA1430 R) (R.A.row 0) i=0:=by
  have hz:dotProduct (R.A.row 0) (R.C.col 1)=0:=(raw1430_geometry R).AC 0 1 |>.mpr (by decide)
  have he:=SA_extra_plane1430 R F
  intro i hi
  have hi':i=2∨i=4∨i=5∨i=7∨i=8∨i=10:=by simpa [IA6_1430] using hi
  rcases hi' with rfl|rfl|rfl|rfl|rfl|rfl
  · exact he.1
  · rw [wRow_outer1430 _ _ _ _ (F.C1.hU 0),hz,zero_smul]
  · rw [wRow_outer1430 _ _ _ _ (F.C1.hU 1),hz,zero_smul]
  · exact he.2.1
  · exact he.2.2
  · rw [wRow_outer1430 _ _ _ _ (F.C1.hU 2),hz,zero_smul]

theorem SA_C0_outside_plane1430 (R:Raw1430 K) (F:HeldFrames1430 R):
    wRow (SA1430 R) (R.A.row 0) 3≠0∧
    wRow (SA1430 R) (R.A.row 0) 9≠0:=by
  have hn:dotProduct (R.A.row 0) (R.C.col 0)≠0:=by
    intro hz;have he:Disjoint (setsA1430 0) (setsC1430 0):=(raw1430_geometry R).AC 0 0 |>.mp hz
    exact (by decide:¬ Disjoint (setsA1430 0) (setsC1430 0)) he
  exact ⟨fun hz=>hn ((wRow_outer_vanish1430 _ _ _ _ (F.C0.hU 1) (F.C0.bNZ 1)).mp hz),
    fun hz=>hn ((wRow_outer_vanish1430 _ _ _ _ (F.C0.hU 2) (F.C0.bNZ 2)).mp hz)⟩

#print axioms SB_IB7_plane1430
#print axioms SA_IA6_plane1430
#print axioms SA_C0_outside_plane1430
end M3Low1430
