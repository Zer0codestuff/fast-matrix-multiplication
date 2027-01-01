import RawFillBase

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

theorem fillOwned_U_ne (S:STape) (C:RawChart K) (j:Fin 11) (h₀:j≠5) (h₁:j≠6):
    (fillOwned S C).U j=C.U j:=by
  fin_cases j
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.U]
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.U]
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.U]
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.U]
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.U]
  · exact False.elim (h₀ rfl)
  · exact False.elim (h₁ rfl)
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.U]
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.U]
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.U]
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.U]

theorem fill_U_eq (S:STape) (C:RawChart K)
    (hU:∀j:Fin 11,j≠5→j≠6→S.U (Sum.inl j)=C.U j) (i:TriangleSlots):
    ((fillOwned S C).extend (fillResidual S)).U i=S.U i:=by
  rcases i with j|j
  · by_cases h₀:j=5
    · subst j;simp [M3Foundation.TwoTriangle.Chart.extend,fillOwned,M3Foundation.TwoTriangle.Chart.U]
    · by_cases h₁:j=6
      · subst j;simp [M3Foundation.TwoTriangle.Chart.extend,fillOwned,M3Foundation.TwoTriangle.Chart.U]
      · change (fillOwned S C).U j=S.U (Sum.inl j)
        rw [fillOwned_U_ne S C j h₀ h₁]
        exact (hU j h₀ h₁).symm
  · simp [M3Foundation.TwoTriangle.Chart.extend,fillResidual]

#print axioms fillOwned_U_ne
#print axioms fill_U_eq
end M3TwoTriangle
