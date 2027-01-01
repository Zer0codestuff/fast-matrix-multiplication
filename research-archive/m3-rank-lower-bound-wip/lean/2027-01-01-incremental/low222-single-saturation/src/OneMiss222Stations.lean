import ActualAtoms

open scoped Matrix BigOperators
namespace M3Single222
open M3Foundation M3Native M3Atoms
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

/-! Literal selected station and the two exact old covers. -/
structure OneMiss222Stations (T:Tape) where
  q : Fin 2 → Fin 3→K
  p : Fin 2 → Fin 3→K
  t : Fin 2 → Fin 3→K
  b : Fin 2 → Fin 3→K
  a : Fin 3→K
  r : Fin 3→K
  A : Fin 2→Finset I
  B : Fin 2→Finset I
  C : Finset I
  qNZ : ∀j,q j≠0
  pNZ : ∀j,p j≠0
  tNZ : ∀j,t j≠0
  bNZ : ∀j,b j≠0
  aNZ : a≠0
  rNZ : r≠0
  Aeq : ∀j,activeSlice T.rotate (Matrix.vecMulVec (q j) (p j))=A j
  Beq : ∀j,activeSlice T.rotate.rotate (Matrix.vecMulVec (t j) (b j))=B j
  Ceq : activeSlice T (Matrix.vecMulVec a r)=C
  Acard : ∀j,(A j).card=3
  Bcard : ∀j,(B j).card=3
  Ccard : C.card=3
  Acover : ∀G,CAtom T.rotate G→G=A 0∨G=A 1
  Bcover : ∀G,CAtom T.rotate.rotate G→G=B 0∨G=B 1
  Adisjoint : Disjoint (A 0) (A 1)
  Bdisjoint : Disjoint (B 0) (B 1)
  Arows : LinearIndependent K (![p 0,p 1]:Fin 2→Fin 3→K)

#print axioms OneMiss222Stations
end M3Single222
