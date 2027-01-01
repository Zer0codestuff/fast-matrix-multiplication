import OneMiss222Geometry
import OneMissPlane
import Chart730Planes

noncomputable section
namespace M3Critical776
open M3Single222 M3OneMiss M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "Tape" => Tape730 (K:=K)

structure FiveStation776 {I:Type*} [Fintype I] [DecidableEq I]
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) where
  S:OneMiss222Stations T
  I₀:Finset I
  planeEq:I₀=planeLabels T S.r
  card5:I₀.card=5
  missSub:S.B 0⊆I₀
  missDisjoint:Disjoint (S.B 0) S.C
  otherHit:(S.C∩S.B 1).Nonempty
  extras:∀i∈I₀\S.B 0,i∈S.A 0∨i∈S.A 1
  X:I
  Xold:X∈S.C
  XnotA0:X∉S.A 0
  XnotA1:X∉S.A 1
  shared:∀i∈S.C,i≠X→∃j:Fin 2,i∈S.A j∧∀k∈S.A j,k∉I₀→k=i


#print axioms FiveStation776
end M3Critical776
