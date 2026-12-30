import CoefficientMaps
import MMRank.Algorithm

/-! Direct bridge from six-index Brent identities to Ivanov's exact tape,
retaining literal U,V,W without a change of basis or field. -/
open scoped BigOperators
namespace M3Foundation
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem MatrixTape.alpha_eq_ivanovTrace (T : MatrixTape K P Q S I)
    (A : Matrix Q P K) (i : I) : T.alpha A i = Matrix.trace (T.U i * A) := by
  classical
  change (∑ q, ∑ p, A q p * T.U i p q) = ∑ p, ∑ q, T.U i p q * A q p
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem MatrixTape.beta_eq_ivanovTrace (T : MatrixTape K P Q S I)
    (B : Matrix S Q K) (i : I) : T.beta B i = Matrix.trace (T.V i * B) := by
  classical
  change (∑ s, ∑ q, B s q * T.V i q s) = ∑ q, ∑ s, T.V i q s * B s q
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

def MatrixTape.toIvanov (T : MatrixTape K P Q S I) (h : T.BrentExact) :
    MMRank.ExactAlgorithm K P Q S I where
  U := T.U
  V := T.V
  W := T.W
  exact_formula := by
    intro A B
    change B * A = ∑ i, (Matrix.trace (T.U i * A) * Matrix.trace (T.V i * B)) • T.W i
    simp_rw [← T.alpha_eq_ivanovTrace A, ← T.beta_eq_ivanovTrace B]
    exact (h.mul_eq A B).symm

#print axioms M3Foundation.MatrixTape.toIvanov
end M3Foundation
