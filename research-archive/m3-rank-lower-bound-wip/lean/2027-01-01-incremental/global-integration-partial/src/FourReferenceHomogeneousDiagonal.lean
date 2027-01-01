import FourReferenceHomogeneousProduct
noncomputable section
namespace M3Atoms
open Matrix
open scoped Matrix BigOperators
variable {K X : Type*} [Field K]

theorem reference_homogeneous_diag_const
    (v:Fin 3→MvPolynomial X K) (b:Fin 3→K) (d:Nat)
    (hv:∀i,(v i).IsHomogeneous d):
    ∀i j,(Matrix.diagonal (fun k=>v k*MvPolynomial.C (b k)) i j).IsHomogeneous d := by
  intro i j
  by_cases hij:i=j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    simpa using (hv i).mul (MvPolynomial.isHomogeneous_C _ (b i))
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact MvPolynomial.isHomogeneous_zero (σ:=X) (R:=K) d

set_option pp.fullNames true
#print axioms reference_homogeneous_diag_const
end M3Atoms
