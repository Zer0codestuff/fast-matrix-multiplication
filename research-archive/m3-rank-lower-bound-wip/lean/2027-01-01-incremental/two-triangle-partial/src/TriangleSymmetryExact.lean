import TriangleSymmetrySupports
import TwoTriangleRebaseCover

/-! Exact chart transport under the true original maximum-count
bound. The six old atoms remain actual and the bound certifies
all covers. These are the physical cyclic/reflected charts needed
to turn one target's exclusion into all six oriented exclusions. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

noncomputable def cycleChart (hmax:AtomBound6 (K:=K)):ExactTriangleChart K:=
  chart_of_six_support_bound hmax (chartCycle D.C) D.R.rotate
    (by rw [cycle_chart_tape];exact D.exact.rotate.reindex cycleSlots)
    D.cycle_support_A D.cycle_support_B D.cycle_support_C

noncomputable def transChart (hmax:AtomBound6 (K:=K)):ExactTriangleChart K:=
  chart_of_six_support_bound hmax (chartTrans D.C) (conjugateTriangleTape D.R.reverse)
    (by rw [trans_chart_tape];exact (conjugateTriangleTape_exact D.exact.reverse).reindex transSlots)
    D.trans_support_A D.trans_support_B D.trans_support_C

theorem cycleChart_C (hmax:AtomBound6 (K:=K)):(D.cycleChart hmax).C=chartCycle D.C:=rfl
theorem cycleChart_R (hmax:AtomBound6 (K:=K)):(D.cycleChart hmax).R=D.R.rotate:=rfl
theorem transChart_C (hmax:AtomBound6 (K:=K)):(D.transChart hmax).C=chartTrans D.C:=rfl
theorem transChart_R (hmax:AtomBound6 (K:=K)):(D.transChart hmax).R=conjugateTriangleTape D.R.reverse:=rfl

end ExactTriangleChart
#print axioms ExactTriangleChart.cycleChart
#print axioms ExactTriangleChart.transChart
end M3TwoTriangle
