import HinvWeightedPrimitiveVector
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Exact substitution degrees for multihomogeneous polynomial maps. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial Finsupp
open scoped BigOperators
variable {K X Y :Type*} [Field K]

theorem homogeneous_finset_prod {J:Type*}
    (S:Finset J) (p:J→MvPolynomial Y K) (d:J→Nat)
    (h:∀j∈S,(p j).IsHomogeneous (d j)):
    (∏j∈S,p j).IsHomogeneous (∑j∈S,d j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isHomogeneous_one Y K
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj,Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih fun i hi=>h i (Finset.mem_insert_of_mem hi))

theorem homogeneous_substitution_weighted [Fintype X]
    (w:X→Nat) (p:MvPolynomial X K) (k:X→MvPolynomial Y K) (h:Nat)
    (hp:p.IsWeightedHomogeneous w h) (hk:∀i,(k i).IsHomogeneous (w i)):
    (aeval k p).IsHomogeneous h := by
  rw [p.as_sum,map_sum]
  change (∑ d∈p.support,aeval k (monomial d (p.coeff d)))∈homogeneousSubmodule Y K h
  apply Submodule.sum_mem
  intro d hd
  rw [mem_homogeneousSubmodule,aeval_monomial]
  have hdeg:∑ i:X,d i*w i=h:=by
    have hh:=hp (MvPolynomial.mem_support_iff.mp hd)
    rw [weight_eq_sum] at hh
    simpa [nsmul_eq_mul] using hh
  have hprod:(∏i:X,k i^(d i)).IsHomogeneous h:=by
    rw [←hdeg]
    exact homogeneous_finset_prod Finset.univ _ _ (fun i _=>by
      simpa [Nat.mul_comm] using (hk i).pow (d i))
  rw [Finsupp.prod_fintype _ _ (fun _=>pow_zero _)]
  exact hprod.C_mul _

set_option pp.fullNames true
#print axioms homogeneous_finset_prod
#print axioms homogeneous_substitution_weighted
end M3Integration
