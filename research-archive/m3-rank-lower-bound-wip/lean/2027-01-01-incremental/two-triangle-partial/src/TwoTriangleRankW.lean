import ThirdProbeRankBase
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators

namespace ExactTriangleChart
variable {K:Type*} [Field K] (D:ExactTriangleChart K)

theorem residual_W_rank_lower:7≤Module.finrank K (bankSpan D.R.W):=by
  apply third_probe_rank_lower D.exact.rotate.rotate 9 10
  intro i hi hj
  fin_cases i
  · left;funext p;fin_cases p <;>simp [M3Foundation.TwoTriangle.Chart.extend,MatrixTape.rotate,
      M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,Matrix.mulVec,
      dotProduct,Fin.sum_univ_succ]
  · left;funext p;fin_cases p <;>simp [M3Foundation.TwoTriangle.Chart.extend,MatrixTape.rotate,
      M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,Matrix.mulVec,
      dotProduct,Fin.sum_univ_succ]
  · right;funext p;fin_cases p <;>simp [M3Foundation.TwoTriangle.Chart.extend,MatrixTape.rotate,
      M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,wRow,Matrix.vecMul,
      dotProduct,Fin.sum_univ_succ]
  · left;funext p;fin_cases p <;>simp [M3Foundation.TwoTriangle.Chart.extend,MatrixTape.rotate,
      M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,Matrix.mulVec,
      dotProduct,Fin.sum_univ_succ]
  · left;funext p;fin_cases p <;>simp [M3Foundation.TwoTriangle.Chart.extend,MatrixTape.rotate,
      M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,Matrix.mulVec,
      dotProduct,Fin.sum_univ_succ]
  · right;funext p;fin_cases p <;>simp [M3Foundation.TwoTriangle.Chart.extend,MatrixTape.rotate,
      M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,wRow,Matrix.vecMul,
      dotProduct,Fin.sum_univ_succ]
  · right;funext p;fin_cases p <;>simp [M3Foundation.TwoTriangle.Chart.extend,MatrixTape.rotate,
      M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,wRow,Matrix.vecMul,
      dotProduct,Fin.sum_univ_succ]
  · left;funext p;fin_cases p <;>simp [M3Foundation.TwoTriangle.Chart.extend,MatrixTape.rotate,
      M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,Matrix.mulVec,
      dotProduct,Fin.sum_univ_succ]
  · left;funext p;fin_cases p <;>simp [M3Foundation.TwoTriangle.Chart.extend,MatrixTape.rotate,
      M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,Matrix.mulVec,
      dotProduct,Fin.sum_univ_succ]
  · exact False.elim (hi rfl)
  · exact False.elim (hj rfl)

end ExactTriangleChart
#print axioms ExactTriangleChart.residual_W_rank_lower
end M3TwoTriangle
