import TwoTriangleScaledCover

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

def fillOwned (S:STape) (C:RawChart K):RawChart K:=
  ⟨C.x,S.U (Sum.inl 5),S.U (Sum.inl 6),S.V (Sum.inl 7),S.V (Sum.inl 8),S.W (Sum.inl 9),S.W (Sum.inl 10)⟩
def fillResidual (S:STape):RTape:=⟨fun i=>S.U (Sum.inr i),fun i=>S.V (Sum.inr i),fun i=>S.W (Sum.inr i)⟩

end M3TwoTriangle
