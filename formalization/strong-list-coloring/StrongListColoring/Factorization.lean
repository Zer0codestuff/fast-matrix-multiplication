module
public import StrongListColoring.Vertical

/-! The normalized projection and rank-one factorization on invariant tensors. -/
@[expose] public section
noncomputable section
namespace StrongListColoring
open MvPolynomial Finset Equiv
open scoped Classical
variable {K V : Type*} [Field K] [Fintype V]

def leftForm (d : V → ℕ) (g : MvPolynomial V K) : MvPolynomial V K →ₗ[K] K where
  toFun f := contract d f g
  map_add' _ _ := contract_add_left ..
  map_smul' c f := by rw [← C_mul', contract_scale_left]; rfl

def rightForm (d : V → ℕ) (f : MvPolynomial V K) : MvPolynomial V K →ₗ[K] K where
  toFun g := contract d f g
  map_add' _ _ := contract_add ..
  map_smul' c g := by rw [← C_mul', contract_scale]; rfl

variable {p : ℕ} [Fact p.Prime]

def π (p : ℕ) [Fact p.Prime] (V : Type*) [Fintype V] :
    MvPolynomial (V ⊕ V) (ZMod p) →ₗ[ZMod p] ZMod p :=
  (-1 : ZMod p)^Fintype.card V • rightForm (fun _ => p-2) (line p V)

theorem norm_prime : normFactor (ZMod p) (fun _ : V => p-2) = 1 := by
  have hp := (Fact.out : p.Prime).two_le
  have he := wilson_split (p := p) (p-2) 1 (by omega)
  have he' : ((p-2).factorial : ZMod p) = 1 := by simpa using he
  simp [normFactor,he']

theorem projection_formula (f : MvPolynomial (V ⊕ V) (ZMod p)) :
    π p V f = (-1 : ZMod p)^Fintype.card V * pairing (fun _ => p-2) (line p V) f := by
  rw [pairing, norm_prime, div_one]
  rfl

theorem projection_line : π p V (line p V) = 1 := by
  rw [projection_formula, pairing, norm_prime, div_one, line_norm, ← mul_pow]
  simp

theorem projection_invariant : Invariant (p-2) (π p V) := by
  intro f hf
  have hw := line_word (p := p) (V := V)
  have h := pairing_shift _ _ _ hw.span.bounded hf 1
  rw [hw.fixed] at h
  rw [projection_formula,projection_formula,h]

/-- Equation (2). The proof uses the even permutation interchanging two complete blocks. -/
theorem factorization (A : MvPolynomial (V ⊕ V) (ZMod p) →ₗ[ZMod p] ZMod p)
    (ha : Invariant (p-2) A) {Z : MvPolynomial (V ⊕ V) (ZMod p)}
    (hz : ConstantBound (p-2) Z) (hi : shift 1 Z = Z) :
    A Z = π p V Z * A (line p V) := by
  have hw := line_word (p := p) (V := V)
  have h := interchange ha projection_invariant hz hw.span.bounded hi (hw.fixed 1)
  rw [projection_line, mul_one, mul_comm (A (line p V))] at h
  exact h

/-- Equation (3). -/
theorem pairing_factorization {Z W : MvPolynomial (V ⊕ V) (ZMod p)}
    (hz : ConstantBound (p-2) Z) (hi : shift 1 Z = Z)
    (hw : ConstantBound (p-2) W) (hj : shift 1 W = W) :
    pairing (fun _ => p-2) Z W = (-1 : ZMod p)^Fintype.card V * π p V Z * π p V W := by
  have ha : Invariant (p-2) (leftForm (fun _ => p-2) W) := by
    intro f hf
    have h := contract_shift _ _ _ hf hw 1
    rw [hj] at h
    exact h
  have h := factorization _ ha hz hi
  change contract _ Z W = _ * contract _ (line p V) W at h
  rw [pairing, norm_prime, div_one, h, projection_formula W, pairing, norm_prime, div_one]
  have hs : (-1 : ZMod p)^Fintype.card V * (-1)^Fintype.card V = 1 := by rw [← mul_pow]; simp
  linear_combination -(π p V Z * contract (fun _ => p-2) (line p V) W) * hs

/-- Equation (4) for arbitrary permutations of the slots. -/
theorem projection_sign {Z : MvPolynomial (V ⊕ V) (ZMod p)}
    (hz : ConstantBound (p-2) Z) (hi : shift 1 Z = Z) (σ : Perm (V ⊕ V)) :
    π p V (rename σ Z) = sgn (ZMod p) σ * π p V Z := by
  obtain ⟨q,hq,h⟩ := sign_difference hz hi σ
  have hh := congrArg (π p V) h
  rw [map_sub,map_sub,projection_invariant _ hq,sub_self,C_mul',map_smul,smul_eq_mul] at hh
  rw [← sub_eq_zero.mp hh.symm, ← mul_assoc, sgn_sq, one_mul]

end StrongListColoring
