import HinvMatrixPolynomial
noncomputable section
namespace M3Atoms
open Matrix
open scoped Matrix BigOperators
variable {K X : Type*} [Field K]

theorem reference_homogeneous_mul
    (A B:Matrix (Fin 3) (Fin 3) (MvPolynomial X K)) (a b:Nat)
    (hA:∀i j,(A i j).IsHomogeneous a) (hB:∀i j,(B i j).IsHomogeneous b):
    ∀i j,((A*B) i j).IsHomogeneous (a+b) := by
  intro i j
  change (∑k:Fin 3,A i k*B k j).IsHomogeneous (a+b)
  apply MvPolynomial.IsHomogeneous.sum
  intro k hk
  exact (hA i k).mul (hB k j)

theorem reference_homogeneous_mulVec
    (A:Matrix (Fin 3) (Fin 3) (MvPolynomial X K)) (f:Fin 3→MvPolynomial X K) (a b:Nat)
    (hA:∀i j,(A i j).IsHomogeneous a) (hf:∀i,(f i).IsHomogeneous b):
    ∀i,(A.mulVec f i).IsHomogeneous (a+b) := by
  intro i
  change (∑k:Fin 3,A i k*f k).IsHomogeneous (a+b)
  apply MvPolynomial.IsHomogeneous.sum
  intro k hk
  exact (hA i k).mul (hf k)

set_option pp.fullNames true
#print axioms reference_homogeneous_mul
#print axioms reference_homogeneous_mulVec
end M3Atoms
