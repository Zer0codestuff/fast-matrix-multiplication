import E1430Proof01
import ChartFrames730


/- Exact body of HeldFrames1430.lean; imports hoisted. -/
/-! Genuine physical reciprocal frames, no projective scalar normalization
needed in this residual. SOURCE DRAFT. -/
open scoped Matrix BigOperators
namespace M3Low1430
open M3Low223 M3Foundation M3Native M3Atoms M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

def idxA0_1430:Fin 3→Fin 21:=![0,1,6]
def idxA1_1430:Fin 3→Fin 21:=![2,3,4]
def idxB0_1430:Fin 3→Fin 21:=![0,2,7]
def idxB1_1430:Fin 3→Fin 21:=![1,5,8]
def idxC0_1430:Fin 3→Fin 21:=![1,3,9]
def idxC1_1430:Fin 3→Fin 21:=![4,5,10]
def idxC2_1430:Fin 3→Fin 21:=![0,11,12]

structure HeldFrames1430 (R:Raw1430 K) where
  A0:HeldTriple730 R.T.rotate (R.A.col 0) (R.A.row 0) idxA0_1430
  A1:HeldTriple730 R.T.rotate (R.A.col 1) (R.A.row 1) idxA1_1430
  B0:HeldTriple730 R.T.rotate.rotate (R.B.col 0) (R.B.row 0) idxB0_1430
  B1:HeldTriple730 R.T.rotate.rotate (R.B.col 1) (R.B.row 1) idxB1_1430
  C0:HeldTriple730 R.T (R.C.col 0) (R.C.row 0) idxC0_1430
  C1:HeldTriple730 R.T (R.C.col 1) (R.C.row 1) idxC1_1430
  C2:HeldTriple730 R.T (R.C.col 2) (R.C.row 2) idxC2_1430

theorem heldFrames1430_exists (R:Raw1430 K):Nonempty (HeldFrames1430 R):=by
  obtain ⟨A0⟩:=held_at_set730 R.exact.rotate _ _ (R.A.colNZ 0) (R.A.rowNZ 0) idxA0_1430 (by decide)
    A0set1430 (by decide) (R.A.support 0) (by decide)
  obtain ⟨A1⟩:=held_at_set730 R.exact.rotate _ _ (R.A.colNZ 1) (R.A.rowNZ 1) idxA1_1430 (by decide)
    A1set1430 (by decide) (R.A.support 1) (by decide)
  obtain ⟨B0⟩:=held_at_set730 R.exact.rotate.rotate _ _ (R.B.colNZ 0) (R.B.rowNZ 0) idxB0_1430 (by decide)
    B0set1430 (by decide) (R.B.support 0) (by decide)
  obtain ⟨B1⟩:=held_at_set730 R.exact.rotate.rotate _ _ (R.B.colNZ 1) (R.B.rowNZ 1) idxB1_1430 (by decide)
    B1set1430 (by decide) (R.B.support 1) (by decide)
  obtain ⟨C0⟩:=held_at_set730 R.exact _ _ (R.C.colNZ 0) (R.C.rowNZ 0) idxC0_1430 (by decide)
    C0set1430 (by decide) (R.C.support 0) (by decide)
  obtain ⟨C1⟩:=held_at_set730 R.exact _ _ (R.C.colNZ 1) (R.C.rowNZ 1) idxC1_1430 (by decide)
    C1set1430 (by decide) (R.C.support 1) (by decide)
  obtain ⟨C2⟩:=held_at_set730 R.exact _ _ (R.C.colNZ 2) (R.C.rowNZ 2) idxC2_1430 (by decide)
    C2set1430 (by decide) (R.C.support 2) (by decide)
  exact ⟨⟨A0,A1,B0,B1,C0,C1,C2⟩⟩

#print axioms heldFrames1430_exists
end M3Low1430
