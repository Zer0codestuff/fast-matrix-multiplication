import TriangleRefEntries

/-! All eleven literal known factors normalize after cyclic or
transposed transport, including the arbitrary owned solo matrices.
This is equality of full tapes, not only of selected contractions. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem trans_chart_U (C:RawChart K) (i:Fin 11):(chartTrans C).U i=triRef (C.W (triTransPerm i)):=by
  fin_cases i <;>try rfl
  all_goals rw [triRef_formula] <;>ext j k <;>fin_cases j <;>fin_cases k <;>
    simp [chartTrans,triTransPerm,
      M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.vecMulVec_apply] <;>ring

#print axioms trans_chart_U
end M3TwoTriangle
