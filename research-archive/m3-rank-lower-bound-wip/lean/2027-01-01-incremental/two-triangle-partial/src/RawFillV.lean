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

theorem fillOwned_V_ne (S:STape) (C:RawChart K) (j:Fin 11) (h₀:j≠7) (h₁:j≠8):
    (fillOwned S C).V j=C.V j:=by
  fin_cases j
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.V]
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.V]
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.V]
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.V]
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.V]
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.V]
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.V]
  · exact False.elim (h₀ rfl)
  · exact False.elim (h₁ rfl)
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.V]
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.V]

theorem fill_V_eq (S:STape) (C:RawChart K)
    (hV:∀j:Fin 11,j≠7→j≠8→S.V (Sum.inl j)=C.V j) (i:TriangleSlots):
    ((fillOwned S C).extend (fillResidual S)).V i=S.V i:=by
  rcases i with j|j
  · by_cases h₀:j=7
    · subst j;simp [M3Foundation.TwoTriangle.Chart.extend,fillOwned,M3Foundation.TwoTriangle.Chart.V]
    · by_cases h₁:j=8
      · subst j;simp [M3Foundation.TwoTriangle.Chart.extend,fillOwned,M3Foundation.TwoTriangle.Chart.V]
      · change (fillOwned S C).V j=S.V (Sum.inl j)
        rw [fillOwned_V_ne S C j h₀ h₁]
        exact (hV j h₀ h₁).symm
  · simp [M3Foundation.TwoTriangle.Chart.extend,fillResidual]

#print axioms fillOwned_V_ne
#print axioms fill_V_eq
end M3TwoTriangle
