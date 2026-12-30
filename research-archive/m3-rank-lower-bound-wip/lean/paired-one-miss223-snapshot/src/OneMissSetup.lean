import OneMissSelector
import PlaneSixCompanion730
import PlaneSixPartition730
import PlaneSmallRank730

/-! Literal local support data common to the two canonical 223 graphs.
All conditions will be derived from the exact physical numbering, not
assumed in the final physical graph wrappers. -/
open scoped Matrix BigOperators
namespace M3OneMiss
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3Twin M3Low223
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

structure OneMissStations (T:Tape) where
  q : Fin 2 → Fin 3→K
  p : Fin 2 → Fin 3→K
  t : Fin 2 → Fin 3→K
  b : Fin 2 → Fin 3→K
  a : Fin 3 → Fin 3→K
  r : Fin 3 → Fin 3→K
  A : Fin 2 → Finset I
  B : Fin 2 → Finset I
  C : Fin 3 → Finset I
  qNZ : ∀j,q j≠0
  pNZ : ∀j,p j≠0
  tNZ : ∀j,t j≠0
  bNZ : ∀j,b j≠0
  aNZ : ∀j,a j≠0
  rNZ : ∀j,r j≠0
  Aeq : ∀j,activeSlice T.rotate (Matrix.vecMulVec (q j) (p j))=A j
  Beq : ∀j,activeSlice T.rotate.rotate (Matrix.vecMulVec (t j) (b j))=B j
  Ceq : ∀j,activeSlice T (Matrix.vecMulVec (a j) (r j))=C j
  Acard : ∀j,(A j).card=3
  Bcard : ∀j,(B j).card=3
  Ccard : ∀j,(C j).card=3
  Acover : ∀H,CAtom T.rotate H→H=A 0∨H=A 1
  Bcover : ∀H,CAtom T.rotate.rotate H→H=B 0∨H=B 1
  Cdisjoint : ∀j k,j≠k→Disjoint (C j) (C k)
  Arows : LinearIndependent K (![p 0,p 1]:Fin 2→Fin 3→K)

structure OneMissIncidence {T:Tape} (D:OneMissStations T) where
  c : Fin 3
  I₆ : Finset I
  I₆card : I₆.card=6
  I₆zero : ∀i∈I₆,wRow T (D.r c) i=0
  missed : D.B 0⊆I₆
  missDisjoint : Disjoint (D.B 0) (D.C c)
  otherHit : (D.C c∩D.B 1).Nonempty
  missA1 : Disjoint (D.B 0) (D.A 1)
  extras : ∀i∈I₆\D.B 0,i∈D.A 0∨i∈D.A 1
  e : I
  f : I
  efNe : e≠f
  ePlane : e∈I₆\D.B 0
  fPlane : f∈I₆\D.B 0
  eA1 : e∈D.A 1
  fA1 : f∈D.A 1
  X : I
  Xold : X∈D.C c
  XnotA0 : X∉D.A 0
  XnotA1 : X∉D.A 1
  y : Fin 2→I
  cy : Fin 2→Fin 3
  yNe : y 0≠y 1
  yOther : ∀j,y j∈D.B 1
  yC : ∀j,y j∈D.C (cy j)
  cyNe : ∀j,cy j≠c
  yOutside : ∀j,y j∉I₆∧y j∉D.C c
  Cinside : ∀j,(D.C (cy j)∩I₆).Nonempty

namespace OneMissStations

theorem A3 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (D:M3OneMiss.OneMissStations (K:=K) (I:=I) T) (j:Fin 2):(activeSlice T.rotate (Matrix.vecMulVec (D.q j) (D.p j))).card=3:=by rw [D.Aeq];exact D.Acard j

theorem B3 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (D:M3OneMiss.OneMissStations (K:=K) (I:=I) T) (j:Fin 2):(activeSlice T.rotate.rotate (Matrix.vecMulVec (D.t j) (D.b j))).card=3:=by rw [D.Beq];exact D.Bcard j

theorem C3 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (D:M3OneMiss.OneMissStations (K:=K) (I:=I) T) (j:Fin 3):(activeSlice T (Matrix.vecMulVec (D.a j) (D.r j))).card=3:=by rw [D.Ceq];exact D.Ccard j

theorem W_B_point {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (D:M3OneMiss.OneMissStations (K:=K) (I:=I) T) (h:T.BrentExact) (j:Fin 2) (i:I) (hi:i∈D.B j):
    T.W i∈pointBank (D.t j):=by
  rw [←rankOne_support3_bank h.rotate.rotate (D.t j) (D.b j) (D.tNZ j) (D.bNZ j) (by simp) (D.B3 j)]
  exact activeU_mem T.rotate.rotate _ i (by rwa [D.Beq])

theorem W_A_row {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (D:M3OneMiss.OneMissStations (K:=K) (I:=I) T) (h:T.BrentExact) (j:Fin 2) (i:I) (hi:i∈D.A j):
    (T.W i).transpose∈pointBank (D.p j):=
  rankOne_support3_transpose_bank h.rotate (D.q j) (D.p j) (D.qNZ j) (D.pNZ j) (by simp) (D.A3 j) i
    (by rwa [D.Aeq])

theorem U_C_point {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (D:M3OneMiss.OneMissStations (K:=K) (I:=I) T) (h:T.BrentExact) (j:Fin 3) (i:I) (hi:i∈D.C j):
    T.U i∈pointBank (D.a j):=by
  rw [←rankOne_support3_bank h (D.a j) (D.r j) (D.aNZ j) (D.rNZ j) (by simp) (D.C3 j)]
  exact activeU_mem T _ i (by rwa [D.Ceq])

end OneMissStations

#print axioms OneMissStations.A3
#print axioms OneMissStations.B3
#print axioms OneMissStations.C3
#print axioms OneMissStations.W_B_point
#print axioms OneMissStations.W_A_row
#print axioms OneMissStations.U_C_point
end M3OneMiss
