import NormalEvalPolynomialRank
import LowConicMoments

/-! Concrete affine evaluation of the three normal coordinates. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module Polynomial
variable {K:Type*} [Field K]
theorem normalQuadraticColumns_eval {J:Type*} (N:J→MatThree K) (z:K) (p:Fin 3) (j:J) :
    (normalQuadraticColumns N p j).eval z=(N j).transpose.mulVec (affineQuad z) p := by
  simp [normalQuadraticColumns,quadraticPoly,affineQuad,Matrix.mulVec,Matrix.transpose_apply,dotProduct,Fin.sum_univ_three] <;> ring

#print axioms normalQuadraticColumns_eval
end M3Integration
