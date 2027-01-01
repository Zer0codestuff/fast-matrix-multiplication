import TriangleSymmetryBase

/-! All eleven literal known factors normalize after cyclic or
transposed transport, including the arbitrary owned solo matrices.
This is equality of full tapes, not only of selected contractions. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem cycle_chart_W (C:RawChart K) (i:Fin 11):(chartCycle C).W i=C.U (triCyclePerm i):=by
  fin_cases i <;>simp [chartCycle,triCyclePerm,M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.Chart.W]

#print axioms cycle_chart_W
end M3TwoTriangle
