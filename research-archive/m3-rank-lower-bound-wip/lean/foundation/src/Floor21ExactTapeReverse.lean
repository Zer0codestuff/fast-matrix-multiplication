import Floor21ExactTapeBridge

/-! Reverse literal bridge by testing the exact BA identity at matrix units. -/
open scoped BigOperators
namespace M3Foundation
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

def MatrixTape.ofIvanov (d : MMRank.ExactAlgorithm K P Q S I) :
    MatrixTape K P Q S I := ⟨d.U,d.V,d.W⟩

theorem MatrixTape.ofIvanov_exact (d : MMRank.ExactAlgorithm K P Q S I) :
    (MatrixTape.ofIvanov d).BrentExact := by
  classical
  intro p q q' s s' p'
  let A : Matrix Q P K := Matrix.single q p 1
  let B : Matrix S Q K := Matrix.single s q' 1
  have he := d.exact_formula A B
  change B * A = ∑ i, (Matrix.trace (d.U i * A) * Matrix.trace (d.V i * B)) • d.W i at he
  have hs := congrArg (fun M : Matrix S P K => M s' p') he
  have hr : (B * A) s' p' = ∑ i, d.U i p q * d.V i q' s * d.W i s' p' := by
    simpa [A, B, Matrix.sum_apply, Matrix.smul_apply, Matrix.trace_mul_single] using hs
  change (∑ i, d.U i p q * d.V i q' s * d.W i s' p') = _
  rw [← hr]
  by_cases hp : p = p' <;> by_cases hq : q = q' <;> by_cases hs : s = s' <;>
    simp [A, B, Matrix.mul_apply, Matrix.single, hp, hq, hs, eq_comm]

#print axioms M3Foundation.MatrixTape.ofIvanov_exact
end M3Foundation
