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

theorem fillOwned_W_ne (S:STape) (C:RawChart K) (j:Fin 11) (h₀:j≠9) (h₁:j≠10):
    (fillOwned S C).W j=C.W j:=by
  fin_cases j
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.W]
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.W]
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.W]
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.W]
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.W]
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.W]
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.W]
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.W]
  · simp [fillOwned,M3Foundation.TwoTriangle.Chart.W]
  · exact False.elim (h₀ rfl)
  · exact False.elim (h₁ rfl)

theorem fill_W_eq (S:STape) (C:RawChart K)
    (hW:∀j:Fin 11,j≠9→j≠10→S.W (Sum.inl j)=C.W j) (i:TriangleSlots):
    ((fillOwned S C).extend (fillResidual S)).W i=S.W i:=by
  rcases i with j|j
  · by_cases h₀:j=9
    · subst j;simp [M3Foundation.TwoTriangle.Chart.extend,fillOwned,M3Foundation.TwoTriangle.Chart.W]
    · by_cases h₁:j=10
      · subst j;simp [M3Foundation.TwoTriangle.Chart.extend,fillOwned,M3Foundation.TwoTriangle.Chart.W]
      · change (fillOwned S C).W j=S.W (Sum.inl j)
        rw [fillOwned_W_ne S C j h₀ h₁]
        exact (hW j h₀ h₁).symm
  · simp [M3Foundation.TwoTriangle.Chart.extend,fillResidual]

#print axioms fillOwned_W_ne
#print axioms fill_W_eq
end M3TwoTriangle
