import TriangleCycleLiteralU
import TriangleCycleLiteralV
import TriangleCycleLiteralW
import TriangleSymmetryChartU
import TriangleSymmetryChartV
import TriangleSymmetryChartW

/-! All eleven literal known factors normalize after cyclic or
transposed transport, including the arbitrary owned solo matrices.
This is equality of full tapes, not only of selected contractions. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem cycle_chart_tape (C:RawChart K) (R:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 10)):
    (chartCycle C).extend R.rotate=(C.extend R).rotate.reindex cycleSlots:=by
  apply tape_eq_of_fields _ _
  · funext i;rcases i with i|i
    · exact cycle_chart_U C i
    · rfl
  · funext i;rcases i with i|i
    · exact cycle_chart_V C i
    · rfl
  · funext i;rcases i with i|i
    · exact cycle_chart_W C i
    · rfl

theorem trans_chart_tape (C:RawChart K) (R:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 10)):
    (chartTrans C).extend (conjugateTriangleTape R.reverse)=
      (conjugateTriangleTape (C.extend R).reverse).reindex transSlots:=by
  apply tape_eq_of_fields _ _
  · funext i;rcases i with i|i
    · exact trans_chart_U C i
    · rfl
  · funext i;rcases i with i|i
    · exact trans_chart_V C i
    · rfl
  · funext i;rcases i with i|i
    · exact trans_chart_W C i
    · rfl

#print axioms cycle_chart_tape
#print axioms trans_chart_tape
end M3TwoTriangle
