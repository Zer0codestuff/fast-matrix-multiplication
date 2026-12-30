import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
/-! Symmetric matrices supported in a physical plane, expressed by a
two-column factorization. This definition works in characteristic two. -/
namespace M3Pointcap
variable {K : Type*} [Field K]

def supportedSym (B : Matrix (Fin 3) (Fin 2) K)
    (R : Matrix (Fin 2) (Fin 3) K) :
    Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := { C | C.transpose = C ∧ B * R * C = C }
  zero_mem' := by simp
  add_mem' := by
    intro C D hC hD
    change C.transpose = C ∧ B * R * C = C at hC
    change D.transpose = D ∧ B * R * D = D at hD
    exact ⟨by simp [hC.1,hD.1], by simp [Matrix.mul_add,hC.2,hD.2]⟩
  smul_mem' := by
    intro a C hC
    change C.transpose = C ∧ B * R * C = C at hC
    exact ⟨by simp [hC.1], by simp [Matrix.mul_smul,hC.2]⟩

theorem supportedSym_reconstruct
    (B : Matrix (Fin 3) (Fin 2) K)
    (R : Matrix (Fin 2) (Fin 3) K)
    (C : Matrix (Fin 3) (Fin 3) K)
    (hC : C ∈ supportedSym B R) :
    B * (R * C * R.transpose) * B.transpose = C := by
  change C.transpose = C ∧ B * R * C = C at hC
  have ht := congrArg Matrix.transpose hC.2
  simp only [Matrix.transpose_mul, hC.1] at ht
  calc
    B * (R * C * R.transpose) * B.transpose =
        (B * R * C) * R.transpose * B.transpose := by
          simp only [Matrix.mul_assoc]
    _ = C * R.transpose * B.transpose := by rw [hC.2]
    _ = C := by simpa [Matrix.mul_assoc] using ht

/-- At most three degrees of freedom remain in any symmetric plane
support: its two-dimensional compression is symmetric. -/
theorem supportedSym_finrank_le
    (B : Matrix (Fin 3) (Fin 2) K)
    (R : Matrix (Fin 2) (Fin 3) K) :
    Module.finrank K (supportedSym B R) ≤ 3 := by
  let E := supportedSym B R
  let f : E →ₗ[K] (Fin 3 → K) :=
    { toFun := fun C => ![(R * C.val * R.transpose) 0 0,
        (R * C.val * R.transpose) 0 1, (R * C.val * R.transpose) 1 1]
      map_add' := by
        intro C D
        funext i
        fin_cases i <;> simp [Matrix.mul_add,Matrix.add_mul,Matrix.add_apply]
      map_smul' := by
        intro a C
        funext i
        fin_cases i <;> simp [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply] }
  have hf : Function.Injective f := by
    intro C D hCD
    have hCs : C.val.transpose = C.val := C.property.1
    have hDs : D.val.transpose = D.val := D.property.1
    let X := R * C.val * R.transpose
    let Y := R * D.val * R.transpose
    have hXs : X.transpose = X := by
      simp [X,Matrix.transpose_mul,hCs,Matrix.mul_assoc]
    have hYs : Y.transpose = Y := by
      simp [Y,Matrix.transpose_mul,hDs,Matrix.mul_assoc]
    have h00 : X 0 0 = Y 0 0 := by exact congrFun hCD 0
    have h01 : X 0 1 = Y 0 1 := by exact congrFun hCD 1
    have h11 : X 1 1 = Y 1 1 := by exact congrFun hCD 2
    have h10 : X 1 0 = Y 1 0 := by
      have hX := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) hXs
      have hY := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) hYs
      simpa [Matrix.transpose_apply] using hX.trans (h01.trans hY.symm)
    have hXY : X = Y := by
      ext i j
      fin_cases i <;> fin_cases j
      · exact h00
      · exact h01
      · exact h10
      · exact h11
    apply Subtype.ext
    calc
      C.val = B * X * B.transpose := (supportedSym_reconstruct B R C.val C.property).symm
      _ = B * Y * B.transpose := by rw [hXY]
      _ = D.val := supportedSym_reconstruct B R D.val D.property
  have hdim := LinearMap.finrank_le_finrank_of_injective hf
  simpa [E,Module.finrank_fin_fun] using hdim

/-- Two such supported symmetric spaces with a nonzero common matrix
cannot span more than five dimensions. -/
theorem supportedSym_pair_finrank_le
    (B₁ B₂ : Matrix (Fin 3) (Fin 2) K)
    (R₁ R₂ : Matrix (Fin 2) (Fin 3) K)
    (C : Matrix (Fin 3) (Fin 3) K) (hC : C ≠ 0)
    (h₁ : C ∈ supportedSym B₁ R₁) (h₂ : C ∈ supportedSym B₂ R₂) :
    Module.finrank K (supportedSym B₁ R₁ ⊔ supportedSym B₂ R₂ :
      Submodule K (Matrix (Fin 3) (Fin 3) K)) ≤ 5 := by
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (supportedSym B₁ R₁)
    (supportedSym B₂ R₂)
  have hdim₁ := supportedSym_finrank_le B₁ R₁
  have hdim₂ := supportedSym_finrank_le B₂ R₂
  have hne : (supportedSym B₁ R₁ ⊓ supportedSym B₂ R₂) ≠ ⊥ := by
    intro hz
    have hm : C ∈ supportedSym B₁ R₁ ⊓ supportedSym B₂ R₂ := ⟨h₁,h₂⟩
    rw [hz] at hm
    exact hC (by simpa using hm)
  have hpos : Module.finrank K (supportedSym B₁ R₁ ⊓ supportedSym B₂ R₂ :
      Submodule K (Matrix (Fin 3) (Fin 3) K)) ≠ 0 :=
    fun h => hne (Submodule.finrank_eq_zero.mp h)
  omega

#print axioms supportedSym_reconstruct
#print axioms supportedSym_finrank_le
#print axioms supportedSym_pair_finrank_le
end M3Pointcap
