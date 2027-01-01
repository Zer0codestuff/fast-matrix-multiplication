import OddRaw

/-! Exact canonical physical axis normalization and support coverage
for [6,6,6]. No genericity beyond the algebraically closed field used
throughout the all-field lower-bound proof. -/
open scoped BigOperators Matrix
namespace M3Odd222
open M3Graph M3Foundation M3Native M3Atoms M3Weighted233 M3Low223 M3Integration
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

namespace RawOdd666
variable (R:RawOdd666 K)

theorem pairCA (i j:Fin 2):dotProduct (R.A.row i) (R.C.col j)=0↔Disjoint (oddSetsA i) (oddSetsC j):=
  station_pair_zero_iff R.exact R.C R.A oddSetsC_card j i

theorem pairAB (i j:Fin 2):dotProduct (R.B.row i) (R.A.col j)=0↔Disjoint (oddSetsB i) (oddSetsA j):=
  station_pair_zero_iff R.exact.rotate R.A R.B oddSetsA_card j i

theorem pairBC (i j:Fin 2):dotProduct (R.C.row i) (R.B.col j)=0↔Disjoint (oddSetsC i) (oddSetsB j):=by
  have h:=opposite_pairing_zero_iff_disjoint R.exact.rotate.rotate
    (R.C.col i) (R.C.row i) (R.B.col j) (R.B.row j) (R.C.colNZ i) (R.B.colNZ j) (R.B.rowNZ j)
    (by simp) (R.B.support j ▸ oddSetsB_card j)
  rw [rotate_three,R.C.support,R.B.support] at h
  exact h

noncomputable def crossAxes : OddCrossAxes (K:=K) where
  q:=R.A.col
  p:=R.A.row
  t:=R.B.col
  b:=R.B.row
  a:=R.C.col
  r:=R.C.row
  qp0:=by intro j;apply (R.pairCA j j).mpr;fin_cases j <;> decide
  qp1:=fun he=>(by decide : ¬Disjoint (oddSetsA 0) (oddSetsC 1)) ((R.pairCA 0 1).mp he)
  qp2:=fun he=>(by decide : ¬Disjoint (oddSetsA 1) (oddSetsC 0)) ((R.pairCA 1 0).mp he)
  bq0:=by intro j;apply (R.pairAB j j).mpr;fin_cases j <;> decide
  bq1:=fun he=>(by decide : ¬Disjoint (oddSetsB 0) (oddSetsA 1)) ((R.pairAB 0 1).mp he)
  bq2:=fun he=>(by decide : ¬Disjoint (oddSetsB 1) (oddSetsA 0)) ((R.pairAB 1 0).mp he)
  rt0:=by intro j;apply (R.pairBC j j).mpr;fin_cases j <;> decide
  rt1:=fun he=>(by decide : ¬Disjoint (oddSetsC 0) (oddSetsB 1)) ((R.pairBC 0 1).mp he)
  rt2:=fun he=>(by decide : ¬Disjoint (oddSetsC 1) (oddSetsB 0)) ((R.pairBC 1 0).mp he)

end RawOdd666

structure NormalOdd666 (K:Type*) [Field K] where
  T : Tape730 (K:=K)
  exact : T.BrentExact
  Aeq : ∀j:Fin 2,activeSlice T.rotate (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j)))=oddSetsA j
  Beq : ∀j:Fin 2,activeSlice T.rotate.rotate (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j)))=oddSetsB j
  Ceq : ∀j:Fin 2,activeSlice T (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j)))=oddSetsC j
  coverA : ∀H,CAtom T.rotate H→∃j,oddSetsA j=H
  coverB : ∀H,CAtom T.rotate.rotate H→∃j,oddSetsB j=H
  coverC : ∀H,CAtom T H→∃j,oddSetsC j=H

theorem normalOddOfRaw666 (R:RawOdd666 K):Nonempty (NormalOdd666 K):=by
  classical
  obtain ⟨D⟩:=odd_cross_gauge666 R.crossAxes
  let S:=D.gauge3.applyTape R.T
  refine ⟨⟨S,D.gauge3.exact R.exact,?_,?_,?_,?_,?_,?_⟩⟩
  · intro j
    exact (D.normalA_support666 R.T j).trans (R.A.support j)
  · intro j
    exact (D.normalB_support666 R.T j).trans (R.B.support j)
  · intro j
    exact (D.normalC_support666 R.T j).trans (R.C.support j)
  · intro G hG
    exact R.coverA G (D.gauge3.Aatom_old R.T G hG)
  · intro G hG
    exact R.coverB G (Gauge3.Batom_old730 D.gauge3 R.T G hG)
  · intro G hG
    exact R.coverC G (Gauge3.Catom_old730 D.gauge3 R.T G hG)

theorem normalOddOfNumbering666
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N:PhysicalNumbering T ns222) (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (hg:N.family.graph=oddGraph666):Nonempty (NormalOdd666 K):=by
  obtain ⟨R⟩:=rawOddOfNumbering666 N h hI hg
  exact normalOddOfRaw666 R

#print axioms RawOdd666.crossAxes
#print axioms normalOddOfRaw666
#print axioms normalOddOfNumbering666
end M3Odd222
