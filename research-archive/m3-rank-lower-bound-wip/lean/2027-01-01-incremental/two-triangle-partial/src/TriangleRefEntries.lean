import TriangleSymmetryBase

/-! Exact nine entries of the reflected physical matrix. Reuse
this formula instead of unfolding two 3×3 products in every
literal-chart factor or mask transport proof. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem triRef_formula (M:Mat3 K):
    triRef M=
    !![M 1 1-M 1 0,M 0 1-M 0 0+M 1 1-M 1 0,M 2 1-M 2 0;
       M 1 0,M 0 0+M 1 0,M 2 0;
       M 1 2,M 0 2+M 1 2,M 2 2]:=by
  ext i j
  simp only [triRef,triConj,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.transpose_apply]
  fin_cases i <;>fin_cases j <;>simp [triJ,triJi] <;>ring

#print axioms triRef_formula
end M3TwoTriangle
