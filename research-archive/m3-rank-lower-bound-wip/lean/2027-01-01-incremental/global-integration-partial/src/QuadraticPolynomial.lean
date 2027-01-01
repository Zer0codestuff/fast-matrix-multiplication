import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Small degree bounds for the actual normal determinant argument. -/
noncomputable section
open scoped Matrix BigOperators
namespace M3Integration
open Polynomial
variable {K:Type*} [Field K]

def quadraticPoly (a b c:K) : Polynomial K:=C a+C b*X+C c*X^2

theorem quadraticPoly_degree_le (a b c:K) : (quadraticPoly a b c).natDegree≤2 := by
  unfold quadraticPoly
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · simp
    · simpa only [pow_one] using (natDegree_C_mul_X_pow_le b 1).trans (by decide:1≤2)
  · exact natDegree_C_mul_X_pow_le c 2

theorem det_quadratic_degree_le (M:Matrix (Fin 3) (Fin 3) (Polynomial K))
    (hM:∀ i j,(M i j).natDegree≤2) : M.det.natDegree≤6 := by
  have hterm (i j k l m n:Fin 3):((M i j)*(M k l)*(M m n)).natDegree≤6 :=
    natDegree_mul_le_of_le (natDegree_mul_le_of_le (hM i j) (hM k l)) (hM m n)
  rw [Matrix.det_fin_three]
  exact natDegree_sub_le_of_le
    (natDegree_add_le_of_le (natDegree_add_le_of_le
      (natDegree_sub_le_of_le (natDegree_sub_le_of_le (hterm 0 0 1 1 2 2) (hterm 0 0 1 2 2 1))
          (hterm 0 1 1 0 2 2)) (hterm 0 1 1 2 2 0)) (hterm 0 2 1 0 2 1)) (hterm 0 2 1 1 2 0)


#print axioms quadraticPoly_degree_le
#print axioms det_quadratic_degree_le
end M3Integration
