import E1430Proof03
import OneMissSelector


/- Exact body of ASelectorErase1430.lean; imports hoisted. -/
/-! Exact-six isolated selector is the already verified one-miss
selector contradiction. The local physical incidence is checked exactly. -/
open scoped Matrix BigOperators
namespace M3Low1430
open M3Low223 M3Low627 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem A_exact6_no_selector1430 (R:Raw1430 K) (F:HeldFrames1430 R)
    (q p:Fin 3→K) (hq:q≠0) (hp:p≠0)
    (hα:(SA1430 R).alpha (Matrix.vecMulVec q p) 6=1)
    (hzero:∀i∉IA6_1430,i≠6→(SA1430 R).alpha (Matrix.vecMulVec q p) i=0):False:=by
  classical
  let T:=SA1430 R
  have hRows:LinearIndependent K (![R.B.row 0,R.B.row 1]:Fin 2→Fin 3→K):=by
    have he:(![R.B.row 0,R.B.row 1]:Fin 2→Fin 3→K)=R.B.row:=by
      funext j;fin_cases j <;>rfl
    rw [he];exact (raw1430_geometry R).BrowLI
  have hOnly:∀H,CAtom T.rotate H→H=activeSlice T.rotate
      (Matrix.vecMulVec (R.B.col 0) (R.B.row 0))∨H=activeSlice T.rotate
      (Matrix.vecMulVec (R.B.col 1) (R.B.row 1)):=by
    intro H hH
    obtain ⟨j,hj⟩:=R.coverB H hH
    change H=activeSlice R.T.rotate.rotate _∨H=activeSlice R.T.rotate.rotate _
    rw [R.B.support 0,R.B.support 1]
    fin_cases j
    · exact Or.inl hj.symm
    · exact Or.inr hj.symm
  have hO:∀i∈IA6_1430\C1set1430,i∈activeSlice T.rotate
      (Matrix.vecMulVec (R.B.col 0) (R.B.row 0))∨i∈activeSlice T.rotate
      (Matrix.vecMulVec (R.B.col 1) (R.B.row 1)):=by
    intro i hi
    change i∈activeSlice R.T.rotate.rotate _∨i∈activeSlice R.T.rotate.rotate _
    rw [R.B.support 0,R.B.support 1]
    exact (by decide:∀i∈IA6_1430\C1set1430,i∈B0set1430∨i∈B1set1430) i hi
  exact M3OneMiss.one_miss_selector_impossible R.exact.rotate
    (R.A.col 0) (R.A.row 0) q p (R.C.col 1) (R.C.row 1)
    (R.A.colNZ 0) (R.A.rowNZ 0) hq hp (R.C.colNZ 1) (R.C.rowNZ 1)
    (by rw [R.A.support 0];decide) IA6_1430 C1set1430 (SA_IA6_plane1430 R F)
    (R.C.support 1) (by decide) (by decide)
    6 (by rw [R.A.support 0];decide) hα hzero
    (R.B.col 0) (R.B.row 0) (R.B.col 1) (R.B.row 1)
    (R.B.colNZ 0) (R.B.rowNZ 0) (R.B.colNZ 1) (R.B.rowNZ 1)
    (by rw [R.B.support 0];decide) (by rw [R.B.support 1];decide)
    hRows (by rw [R.B.support 0];decide) (by rw [R.B.support 1];decide) hOnly hO

#print axioms A_exact6_no_selector1430
end M3Low1430
