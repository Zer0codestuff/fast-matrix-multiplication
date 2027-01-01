import RawFillU
import RawFillV
import RawFillW

/-! Typed raw-chart extension of a literal tape. The owned solo factors
are copied as-is, and every non-owned known factor has already been
normalized to its exact dyad. This purely literal equality is separated
from physical gauges and support transport. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
local notation "STape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) TriangleSlots
local notation "RTape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 10)

theorem fill_tape_eq [IsAlgClosed K] (S:STape) (C:RawChart K)
    (hU:∀j:Fin 11,j≠5→j≠6→S.U (Sum.inl j)=C.U j)
    (hV:∀j:Fin 11,j≠7→j≠8→S.V (Sum.inl j)=C.V j)
    (hW:∀j:Fin 11,j≠9→j≠10→S.W (Sum.inl j)=C.W j):
    (fillOwned S C).extend (fillResidual S)=S:=
  tape_eq_of_fields _ _ (funext (fill_U_eq S C hU)) (funext (fill_V_eq S C hV)) (funext (fill_W_eq S C hW))

#print axioms fill_tape_eq
end M3TwoTriangle
