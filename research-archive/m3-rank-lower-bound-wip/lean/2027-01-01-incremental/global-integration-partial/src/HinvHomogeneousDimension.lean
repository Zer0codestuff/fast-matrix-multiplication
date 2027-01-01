import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic

/-! Exact dimensions for the homogeneous relation-space obstruction.
Finite antidiagonals provide the monomial count with no native decision
procedure or external algebraic geometry. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
open scoped BigOperators
variable {K : Type*} [Field K]

def homogeneousExponentEquiv (n d : Nat) :
    {a : Fin n →₀ Nat // a.degree=d} ≃ (Finset.finAntidiagonal n d : Finset (Fin n→Nat)) :=
  Finsupp.equivFunOnFinite.subtypeEquiv (fun f => by
    change f.degree=d ↔ (Finsupp.equivFunOnFinite f)∈Finset.finAntidiagonal n d
    rw [Finset.mem_finAntidiagonal,Finsupp.degree_eq_sum]
    rfl)

theorem homogeneous_dimension (n d :Nat) :
    Module.finrank K (homogeneousSubmodule (Fin n) K d) =
      (Finset.finAntidiagonal n d).card := by
  let e:=homogeneousExponentEquiv n d
  letI : Fintype {a:Fin n→₀ Nat // a.degree=d}:=Fintype.ofEquiv _ e.symm
  rw [homogeneousSubmodule_eq_finsupp_supported]
  change Module.finrank K (restrictSupport K {a:Fin n→₀ Nat | a.degree=d})=_
  rw [Module.finrank_eq_card_basis (basisRestrictSupport K _)]
  exact (Fintype.card_congr e).trans (Fintype.card_coe _)

theorem homogeneous_finite (n d :Nat) :
    Module.Finite K (homogeneousSubmodule (Fin n) K d) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin n) K d)

set_option maxRecDepth 8192 in
theorem homogeneous_4_at_degrees :
    Module.finrank K (homogeneousSubmodule (Fin 4) K 10)=286 ∧
    Module.finrank K (homogeneousSubmodule (Fin 4) K 8)=165 ∧
    Module.finrank K (homogeneousSubmodule (Fin 4) K 7)=120 ∧
    Module.finrank K (homogeneousSubmodule (Fin 4) K 5)=56 := by
  simp only [homogeneous_dimension]
  decide

theorem homogeneous_3_at_degrees :
    Module.finrank K (homogeneousSubmodule (Fin 3) K 10)=66 ∧
    Module.finrank K (homogeneousSubmodule (Fin 3) K 7)=36 := by
  simp only [homogeneous_dimension]
  decide

theorem degreeLT_dimension (d : Nat) :
    Module.finrank K (Polynomial.degreeLT K d)=d := by
  rw [(Polynomial.degreeLTEquiv K d).finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

set_option pp.fullNames true
#print axioms homogeneous_dimension
#print axioms homogeneous_finite
#print axioms homogeneous_4_at_degrees
#print axioms homogeneous_3_at_degrees
#print axioms degreeLT_dimension
end M3Integration
