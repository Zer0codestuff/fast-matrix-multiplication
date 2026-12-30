import Tape
import Mathlib.Tactic.Ring
/-! Literal coefficient maps, injectivity, and native cyclic/product
identities for the conductor proof. -/
open scoped BigOperators
namespace M3Foundation
variable {K : Type*} [Field K] {P Q S I : Type*} [Fintype I]
variable [Fintype P] [Fintype Q] [Fintype S]

/-- Cyclic coefficient maps, with the same orientation as the tape. -/
def MatrixTape.alpha (T : MatrixTape K P Q S I) (A : Matrix Q P K) : I → K :=
  T.rotate.gamma A

def MatrixTape.beta (T : MatrixTape K P Q S I) (B : Matrix S Q K) : I → K :=
  T.rotate.rotate.gamma B

def MatrixTape.gammaLin (T : MatrixTape K P Q S I) :
    Matrix P S K →ₗ[K] (I → K) where
  toFun := T.gamma
  map_add' C D := by
    funext i
    simp [MatrixTape.gamma, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a C := by
    funext i
    simp [MatrixTape.gamma, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

def MatrixTape.alphaLin (T : MatrixTape K P Q S I) :
    Matrix Q P K →ₗ[K] (I → K) := T.rotate.gammaLin

def MatrixTape.betaLin (T : MatrixTape K P Q S I) :
    Matrix S Q K →ₗ[K] (I → K) := T.rotate.rotate.gammaLin

theorem MatrixTape.gammaLin_apply (T : MatrixTape K P Q S I)
    (C : Matrix P S K) : T.gammaLin C = T.gamma C := rfl
theorem MatrixTape.alphaLin_apply (T : MatrixTape K P Q S I)
    (A : Matrix Q P K) : T.alphaLin A = T.alpha A := rfl
theorem MatrixTape.betaLin_apply (T : MatrixTape K P Q S I)
    (B : Matrix S Q K) : T.betaLin B = T.beta B := rfl

/-- Injectivity of literal output test coefficients by one native slice.
No length premise. -/
theorem MatrixTape.BrentExact.gammaLin_injective [Nonempty Q]
    {T : MatrixTape K P Q S I} (h : T.BrentExact) :
    Function.Injective T.gammaLin := by
  classical
  intro C D he
  ext p s
  obtain ⟨q⟩ := (inferInstance : Nonempty Q)
  have he' : ∀ i, T.gamma C i = T.gamma D i := fun i => congrFun he i
  calc
    C p s = ∑ i, T.gamma C i * T.U i p q * T.V i q s := by
      simpa using (h.slice C p q q s).symm
    _ = ∑ i, T.gamma D i * T.U i p q * T.V i q s := by simp_rw [he']
    _ = D p s := by simpa using h.slice D p q q s

theorem MatrixTape.BrentExact.alphaLin_injective [Nonempty S]
    {T : MatrixTape K P Q S I} (h : T.BrentExact) :
    Function.Injective T.alphaLin := h.rotate.gammaLin_injective

theorem MatrixTape.BrentExact.betaLin_injective [Nonempty P]
    {T : MatrixTape K P Q S I} (h : T.BrentExact) :
    Function.Injective T.betaLin := h.rotate.rotate.gammaLin_injective

/-- Native first-test slice in the two other banks. -/
theorem MatrixTape.BrentExact.alpha_slice [DecidableEq S]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (A : Matrix Q P K) (q : Q) (s t : S) (p : P) :
    (∑ i, T.alpha A i * T.V i q s * T.W i t p) =
      if s = t then A q p else 0 := by
  classical
  exact h.rotate.slice A q s t p

theorem MatrixTape.BrentExact.beta_slice [DecidableEq P]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (B : Matrix S Q K) (s : S) (p t : P) (q : Q) :
    (∑ i, T.beta B i * T.W i s p * T.U i t q) =
      if p = t then B s q else 0 := by
  classical
  exact h.rotate.rotate.slice B s p t q

/-- Native bilinear BA identity as matrices rather than just the Brent
coefficient identities. -/
theorem MatrixTape.BrentExact.mul_eq
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (A : Matrix Q P K) (B : Matrix S Q K) :
    (∑ i, (T.alpha A i * T.beta B i) • T.W i) = B * A := by
  classical
  ext s p
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    (∑ i, T.alpha A i * T.beta B i * T.W i s p) =
        ∑ i, ∑ t, ∑ q, B t q * (T.alpha A i * T.V i q t * T.W i s p) := by
      simp only [MatrixTape.beta, MatrixTape.rotate, MatrixTape.gamma]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      congr 1
      funext i
      congr 1
      funext t
      congr 1
      funext q
      ring
    _ = ∑ t, ∑ q, B t q *
        (∑ i, T.alpha A i * T.V i q t * T.W i s p) := by
      rw [Finset.sum_comm]
      congr 1
      funext t
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = ∑ t, ∑ q, B t q * (if t = s then A q p else 0) := by
      congr 1
      funext t
      congr 1
      funext q
      rw [h.alpha_slice A q t s p]
    _ = (B * A) s p := by
      rw [Finset.sum_comm]
      simp_rw [mul_ite, mul_zero]
      simp [Matrix.mul_apply]

/-- Both cyclic native product identities, inherited without re-expansion. -/
theorem MatrixTape.BrentExact.mul_cycleCB
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (C : Matrix P S K) (B : Matrix S Q K) :
    (∑ i, (T.beta B i * T.gamma C i) • T.U i) = C * B := by
  exact h.rotate.mul_eq B C

theorem MatrixTape.BrentExact.mul_cycleAC
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (A : Matrix Q P K) (C : Matrix P S K) :
    (∑ i, (T.gamma C i * T.alpha A i) • T.V i) = A * C := by
  exact h.rotate.rotate.mul_eq C A

#print axioms MatrixTape.BrentExact.gammaLin_injective
#print axioms MatrixTape.BrentExact.alphaLin_injective
#print axioms MatrixTape.BrentExact.betaLin_injective
#print axioms MatrixTape.BrentExact.alpha_slice
#print axioms MatrixTape.BrentExact.beta_slice
#print axioms MatrixTape.BrentExact.mul_eq
#print axioms MatrixTape.BrentExact.mul_cycleCB
#print axioms MatrixTape.BrentExact.mul_cycleAC
end M3Foundation
