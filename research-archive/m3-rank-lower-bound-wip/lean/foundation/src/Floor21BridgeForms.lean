import CoefficientMaps

/-! Exact interface from literal Brent coefficients to an ordinary AB bilinear
algorithm. Left input belongs to the original beta family and right input to
alpha, because the cyclic tape convention has native product B*A. -/
open scoped BigOperators
namespace M3Foundation
variable {K I : Type*} [Field K] [Fintype I]

def floor21Eval (i : I) : (I → K) →ₗ[K] K where
  toFun := fun f => f i
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def MatrixTape.floor21Left (T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (i : I) :
    Matrix (Fin 3) (Fin 3) K →ₗ[K] K :=
  (floor21Eval i).comp T.betaLin

def MatrixTape.floor21Right (T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (i : I) :
    Matrix (Fin 3) (Fin 3) K →ₗ[K] K :=
  (floor21Eval i).comp T.alphaLin

theorem MatrixTape.BrentExact.floor21_ab
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h : T.BrentExact)
    (A B : Matrix (Fin 3) (Fin 3) K) :
    A * B = ∑ i, (T.floor21Left i A * T.floor21Right i B) • T.W i := by
  rw [← h.mul_eq B A]
  apply Finset.sum_congr rfl
  intro i _
  change (T.alpha B i * T.beta A i) • T.W i =
    (T.beta A i * T.alpha B i) • T.W i
  rw [mul_comm]

#print axioms M3Foundation.MatrixTape.BrentExact.floor21_ab
end M3Foundation
