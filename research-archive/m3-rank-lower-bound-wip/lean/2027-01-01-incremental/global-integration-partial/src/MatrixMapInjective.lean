import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A finite matrix with injective multiplication has a literal
left inverse. Entrywise scalar extension preserves it, regardless
of characteristic or separability. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
variable {K L P Q:Type*} [Field K] [Field L] [Fintype P] [Fintype Q] [DecidableEq P]

theorem matrix_left_inverse_of_injective (A:Matrix Q P K)
    (hA:Function.Injective A.mulVecLin) :
    ∃ B:Matrix P Q K,B*A=1 := by
  obtain ⟨B,hB⟩:=A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hA)
  refine ⟨B.toMatrix',?_⟩
  have hh:=congrArg LinearMap.toMatrix' hB
  rw [LinearMap.toMatrix'_comp,Matrix.toMatrix'_mulVecLin,LinearMap.toMatrix'_id] at hh
  exact hh

theorem matrix_map_mulVecLin_injective (e:K→+*L) (A:Matrix Q P K)
    (hA:Function.Injective A.mulVecLin) :
    Function.Injective (A.map e).mulVecLin := by
  obtain ⟨B,hB⟩:=matrix_left_inverse_of_injective A hA
  have hB':B.map e*A.map e=1:=by
    ext p q
    have hh:=congrArg e (congrFun (congrFun hB p) q)
    by_cases hpq:p=q <;> simpa [Matrix.mul_apply,Matrix.one_apply,hpq,map_sum,map_mul] using hh
  intro x y he
  have hh:=congrArg (fun w:Q→L=>(B.map e).mulVec w) he
  simpa only [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,hB',Matrix.one_mulVec] using hh

set_option pp.fullNames true
#print axioms matrix_left_inverse_of_injective
#print axioms matrix_map_mulVecLin_injective
end M3Integration
