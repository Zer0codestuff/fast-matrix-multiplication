import HinvBinaryDegreeRigidity
import MMRank.GenericMatrixDirections
import Mathlib.Algebra.Polynomial.Roots

/-! Choose two degree-d affine combinations from a basepoint-free
binary homogeneous coordinate bank, avoiding all roots of one and
the common point at infinity. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
open scoped BigOperators
variable {F I:Type*} [Field F] [IsAlgClosed F] [Fintype I]

theorem binaryAffine_degree_le (p:MvPolynomial (Fin 2) F) (d:Nat)
    (hp:p.IsHomogeneous d):(binaryAffine p).natDegree≤d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [p.as_sum]
  change ((aeval (![Polynomial.X,1]:Fin 2→Polynomial F)) _).coeff n=0
  rw [map_sum,Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro a ha
  change (binaryAffine (monomial a (p.coeff a))).coeff n=0
  rw [binaryAffine_monomial,Polynomial.coeff_monomial_apply]
  have hdeg:a 0+a 1=d:=by
    have hh:=hp (MvPolynomial.mem_support_iff.mp ha)
    change Finsupp.weight (1:Fin 2→Nat) a=d at hh
    simpa [Finsupp.weight_eq_sum,Fin.sum_univ_two,Nat.nsmul_eq_mul] using hh
  rw [if_neg (by omega)]

theorem binaryAffine_degree_eq_of_infty (p:MvPolynomial (Fin 2) F) (d:Nat)
    (hp:p.IsHomogeneous d) (hi:eval ![1,0] p≠0):
    (binaryAffine p).natDegree=d := by
  apply le_antisymm (binaryAffine_degree_le p d hp)
  apply Polynomial.le_natDegree_of_ne_zero
  rwa [binaryAffine_leading_coeff p d hp]

theorem finite_nonzero_dot_exists {J:Type*} [Fintype J] (v:J→I→F) (hv:∀j,v j≠0):
    ∃ c:I→F,∀j,dotProduct (v j) c≠0 := by
  classical
  let q:J→MvPolynomial I F:=fun j=>∑ i:I,C (v j i)*X i
  have hEval(j:J)(c:I→F):eval c (q j)=dotProduct (v j) c:=by simp [q,dotProduct]
  have hq(j:J):q j≠0:=by
    intro hz
    obtain ⟨i,hi⟩:∃i,v j i≠0:=by
      by_contra hn
      push Not at hn
      exact hv j (funext hn)
    have hh:=hEval j (Pi.single i (1:F))
    rw [hz,map_zero,dotProduct_single,mul_one] at hh
    exact hi hh.symm
  obtain ⟨c,hc⟩:=MMRank.exists_eval_all_ne_zero q hq
  exact ⟨c,fun j=>by rw [←hEval];exact hc j⟩

def binaryLinearCombination (f:I→MvPolynomial (Fin 2) F) (c:I→F):
    MvPolynomial (Fin 2) F :=∑i:I,MvPolynomial.C (c i)*f i

theorem binaryLinearCombination_homogeneous (f:I→MvPolynomial (Fin 2) F) (c:I→F) (d:Nat)
    (hf:∀i,(f i).IsHomogeneous d):
    (binaryLinearCombination f c).IsHomogeneous d := by
  change binaryLinearCombination f c∈homogeneousSubmodule (Fin 2) F d
  exact Submodule.sum_mem _ (fun i _=>(hf i).C_mul _)

theorem binaryLinearCombination_eval (f:I→MvPolynomial (Fin 2) F) (c:I→F) (x:Fin 2→F):
    eval x (binaryLinearCombination f c)=dotProduct (fun i=>eval x (f i)) c := by
  simp [binaryLinearCombination,map_sum,map_mul,dotProduct,mul_comm]

theorem binaryLinearCombination_affine (f:I→MvPolynomial (Fin 2) F) (c:I→F):
    binaryAffine (binaryLinearCombination f c)=∑i:I,Polynomial.C (c i)*binaryAffine (f i) := by
  simp [binaryAffine,binaryLinearCombination,map_sum,map_mul]

theorem binary_basepointfree_coprime_affine
    (f:I→MvPolynomial (Fin 2) F) (d:Nat) (hd:0<d)
    (hf:∀i,(f i).IsHomogeneous d) (hbase:BinaryBasepointFree f):
    ∃ i:I,∃ c:I→F,
      (binaryAffine (f i)).natDegree=d∧
      (binaryAffine (binaryLinearCombination f c)).natDegree=d∧
      IsCoprime (binaryAffine (f i)) (binaryAffine (binaryLinearCombination f c)) := by
  obtain ⟨i0,hi0⟩:=hbase ![1,0] (by intro hz;have h0:=congrFun hz 0;simp at h0)
  let L:=binaryAffine (f i0)
  have hL:L.natDegree=d:=binaryAffine_degree_eq_of_infty (f i0) d (hf i0) hi0
  have hL0:L≠0:=by intro hz;rw [hz,Polynomial.natDegree_zero] at hL;omega
  let J:=Sum Unit {t:F // t∈L.roots.toFinset}
  let x:J→Fin 2→F:=Sum.elim (fun _=>![1,0]) (fun t=>![t.val,1])
  have hx(j:J):x j≠0:=by
    cases j with
    | inl j=>intro hz;have hh:=congrFun hz 0;simp [x] at hh
    | inr j=>intro hz;have hh:=congrFun hz 1;simp [x] at hh
  let v:J→I→F:=fun j i=>eval (x j) (f i)
  have hv(j:J):v j≠0:=by
    obtain ⟨i,hi⟩:=hbase (x j) (hx j)
    intro hz
    exact hi (congrFun hz i)
  obtain ⟨c,hc⟩:=finite_nonzero_dot_exists v hv
  have hMc:eval ![1,0] (binaryLinearCombination f c)≠0:=by
    rw [binaryLinearCombination_eval]
    exact hc (Sum.inl ())
  let M:=binaryAffine (binaryLinearCombination f c)
  have hM:M.natDegree=d:=binaryAffine_degree_eq_of_infty _ d
    (binaryLinearCombination_homogeneous f c d hf) hMc
  refine ⟨i0,c,hL,hM,?_⟩
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k:=F) F L M).mpr
  intro t
  change L.eval t≠0∨M.eval t≠0
  by_cases ht:L.eval t=0
  · right
    have hm:t∈L.roots.toFinset:=Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hL0).mpr ht)
    change (binaryAffine (binaryLinearCombination f c)).eval t≠0
    rw [binaryAffine_eval,binaryLinearCombination_eval]
    exact hc (Sum.inr ⟨t,hm⟩)
  · exact Or.inl ht

set_option pp.fullNames true
#print axioms binaryAffine_degree_le
#print axioms binaryAffine_degree_eq_of_infty
#print axioms finite_nonzero_dot_exists
#print axioms binaryLinearCombination_homogeneous
#print axioms binaryLinearCombination_eval
#print axioms binaryLinearCombination_affine
#print axioms binary_basepointfree_coprime_affine
end M3Integration
