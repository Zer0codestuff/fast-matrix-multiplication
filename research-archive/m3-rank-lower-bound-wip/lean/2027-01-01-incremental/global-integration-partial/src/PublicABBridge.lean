import Tape
import Mathlib.Data.Matrix.Basis

/-! A direct bridge from an exact ordinary bilinear `AB` algorithm with
arbitrary input linear forms to literal Brent coordinates. This is purely
an interface theorem, not an asserted rank-22 lower bound. -/
namespace M3Integration
open M3Foundation
open scoped BigOperators Matrix

variable {K I : Type*} [Field K] [Fintype I]

noncomputable def ordinaryABTape
    (a b : I → (Matrix (Fin 3) (Fin 3) K →ₗ[K] K))
    (W : I → Matrix (Fin 3) (Fin 3) K) :
    MatrixTape K (Fin 3) (Fin 3) (Fin 3) I :=
  ⟨fun i p q => b i (Matrix.single q p 1),
    fun i q s => a i (Matrix.single s q 1), W⟩

/-- Evaluate the ordinary identity on the pair of elementary matrices.
This works over every field, including finite fields, and imposes no
nonzero or minimality condition. -/
theorem ordinaryABTape_exact
    (a b : I → (Matrix (Fin 3) (Fin 3) K →ₗ[K] K))
    (W : I → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      A * B = ∑ i, (a i A * b i B) • W i) :
    (ordinaryABTape a b W).BrentExact := by
  classical
  intro p q q' s s' p'
  have hh := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M s' p')
    (h (Matrix.single s q' 1) (Matrix.single q p 1))
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hh
  change (∑ i, b i (Matrix.single q p 1) * a i (Matrix.single s q' 1) * W i s' p') = _
  have hc : (∑ i, b i (Matrix.single q p 1) * a i (Matrix.single s q' 1) * W i s' p') =
      ∑ i, a i (Matrix.single s q' 1) * b i (Matrix.single q p 1) * W i s' p' := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_comm (b i (Matrix.single q p 1))]
  rw [hc, ← hh]
  by_cases hq : q' = q
  · subst q'
    rw [Matrix.single_mul_single_same, one_mul]
    by_cases hp : p = p' <;> by_cases hs : s = s' <;> simp [Matrix.single, hp, hs]
  · rw [Matrix.single_mul_single_of_ne (1:K) s q' q hq 1]
    simp [Ne.symm hq]

#print axioms ordinaryABTape_exact
end M3Integration
