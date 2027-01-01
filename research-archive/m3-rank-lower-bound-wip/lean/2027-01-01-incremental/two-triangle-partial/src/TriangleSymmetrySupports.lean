import TriangleSymmetryChart
import TwoTriangleSupportTransport

/-! Six exact station-support transports under the chart's cyclic
and transpose normal form symmetries. Finite support permutations
are checked on the actual eleven labels, with unknown slots fixed. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem cycle_station_A (j:Fin 2):
    (stationSet (Aidx j)).map cycleSlots.toEmbedding=stationSet (Bidx (flip2 j)):=by
  fin_cases j <;>decide
theorem cycle_station_B (j:Fin 2):
    (stationSet (Bidx j)).map cycleSlots.toEmbedding=stationSet (Cidx j):=by
  fin_cases j <;>decide
theorem cycle_station_C (j:Fin 2):
    (stationSet (Cidx j)).map cycleSlots.toEmbedding=stationSet (Aidx (flip2 j)):=by
  fin_cases j <;>decide
theorem trans_station_A (j:Fin 2):
    (stationSet (Aidx j)).map transSlots.toEmbedding=stationSet (Cidx j):=by
  fin_cases j <;>decide
theorem trans_station_B (j:Fin 2):
    (stationSet (Bidx j)).map transSlots.toEmbedding=stationSet (Bidx (flip2 j)):=by
  fin_cases j <;>decide
theorem trans_station_C (j:Fin 2):
    (stationSet (Cidx j)).map transSlots.toEmbedding=stationSet (Aidx j):=by
  fin_cases j <;>decide

theorem normalA_eq_normalB_flip (j:Fin 2):(normalA j:Mat3 K)=normalB (flip2 j):=by fin_cases j <;>rfl
theorem normalC_eq_normalA_flip (j:Fin 2):(normalC j:Mat3 K)=normalA (flip2 j):=rfl
theorem triRef_normalC (j:Fin 2):triRef (normalC j:Mat3 K)=normalA j:=by
  fin_cases j
  · exact triRef_normal1
  · exact triRef_normal0
theorem triRef_normalB_flip (j:Fin 2):triRef (normalB (flip2 j):Mat3 K)=normalB j:=by
  fin_cases j
  · exact triRef_normal0
  · exact triRef_normal1
theorem triRef_normalA (j:Fin 2):triRef (normalA j:Mat3 K)=normalC j:=by
  fin_cases j
  · exact triRef_normal0
  · exact triRef_normal1

theorem conjugate_reverse_support {I:Type*} [Fintype I] [DecidableEq I]
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (C:Mat3 K):
    activeSlice (conjugateTriangleTape T.reverse.rotate) (triRef C)=activeSlice T C:=by
  classical
  ext i
  simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [triRef,conjugateTriangle_gamma,transpose_gamma]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

theorem cycle_support_A (j:Fin 2):
    activeSlice ((chartCycle D.C).extend D.R.rotate).rotate (normalA j)=stationSet (Aidx j):=by
  rw [cycle_chart_tape]
  change activeSlice ((D.C.extend D.R).rotate.rotate.reindex cycleSlots) (normalA j)=_
  apply Finset.map_injective cycleSlots.toEmbedding
  rw [activeSlice_reindex_map,cycle_station_A,normalA_eq_normalB_flip]
  exact D.B_support (flip2 j)

theorem cycle_support_B (j:Fin 2):
    activeSlice ((chartCycle D.C).extend D.R.rotate).rotate.rotate (normalB j)=stationSet (Bidx j):=by
  rw [cycle_chart_tape]
  change activeSlice ((D.C.extend D.R).reindex cycleSlots) (normalC j)=_
  apply Finset.map_injective cycleSlots.toEmbedding
  rw [activeSlice_reindex_map,cycle_station_B]
  exact D.C_support j

theorem cycle_support_C (j:Fin 2):
    activeSlice ((chartCycle D.C).extend D.R.rotate) (normalC j)=stationSet (Cidx j):=by
  rw [cycle_chart_tape]
  apply Finset.map_injective cycleSlots.toEmbedding
  rw [activeSlice_reindex_map,cycle_station_C,normalC_eq_normalA_flip]
  exact D.A_support (flip2 j)

theorem trans_support_A (j:Fin 2):
    activeSlice ((chartTrans D.C).extend (conjugateTriangleTape D.R.reverse)).rotate (normalA j)=stationSet (Aidx j):=by
  rw [trans_chart_tape]
  change activeSlice ((conjugateTriangleTape (D.C.extend D.R).reverse.rotate).reindex transSlots) (normalA j)=_
  apply Finset.map_injective transSlots.toEmbedding
  rw [activeSlice_reindex_map,trans_station_A,←triRef_normalC j,conjugate_reverse_support]
  exact D.C_support j

theorem trans_support_B (j:Fin 2):
    activeSlice ((chartTrans D.C).extend (conjugateTriangleTape D.R.reverse)).rotate.rotate (normalB j)=stationSet (Bidx j):=by
  rw [trans_chart_tape]
  change activeSlice ((conjugateTriangleTape (D.C.extend D.R).rotate.rotate.reverse.rotate).reindex transSlots) (normalB j)=_
  apply Finset.map_injective transSlots.toEmbedding
  rw [activeSlice_reindex_map,trans_station_B,←triRef_normalB_flip j,conjugate_reverse_support]
  exact D.B_support (flip2 j)

theorem trans_support_C (j:Fin 2):
    activeSlice ((chartTrans D.C).extend (conjugateTriangleTape D.R.reverse)) (normalC j)=stationSet (Cidx j):=by
  rw [trans_chart_tape]
  change activeSlice ((conjugateTriangleTape (D.C.extend D.R).rotate.reverse.rotate).reindex transSlots) (normalC j)=_
  apply Finset.map_injective transSlots.toEmbedding
  rw [activeSlice_reindex_map,trans_station_C,←triRef_normalA j,conjugate_reverse_support]
  exact D.A_support j

end ExactTriangleChart
#print axioms ExactTriangleChart.cycle_support_A
#print axioms ExactTriangleChart.cycle_support_B
#print axioms ExactTriangleChart.cycle_support_C
#print axioms ExactTriangleChart.trans_support_A
#print axioms ExactTriangleChart.trans_support_B
#print axioms ExactTriangleChart.trans_support_C
end M3TwoTriangle
