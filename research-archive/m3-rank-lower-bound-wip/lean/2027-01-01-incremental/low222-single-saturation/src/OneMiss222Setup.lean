import OneMiss222Stations
import PlaneSelectors

open scoped Matrix BigOperators
namespace M3Single222
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter 
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

/-! Exact six-label incidence, distinct from the fixed axes. -/
structure OneMiss222Data (T:Tape) extends OneMiss222Stations T where
  I₆ : Finset I
  I₆card : I₆.card=6
  I₆zero : ∀i∈I₆,wRow T r i=0
  missed : B 0⊆I₆
  missDisjoint : Disjoint (B 0) C
  otherHit : (C∩B 1).Nonempty
  missA1 : Disjoint (B 0) (A 1)
  extras : ∀i∈I₆\B 0,i∈A 0∨i∈A 1
  e : I
  f : I
  efNe : e≠f
  ePlane : e∈I₆\B 0
  fPlane : f∈I₆\B 0
  eA1 : e∈A 1
  fA1 : f∈A 1
  X : I
  Xold : X∈C
  XnotA0 : X∉A 0
  XnotA1 : X∉A 1
  Ameet : ∀j,(A j∩I₆).Nonempty


#print axioms OneMiss222Data
end M3Single222
