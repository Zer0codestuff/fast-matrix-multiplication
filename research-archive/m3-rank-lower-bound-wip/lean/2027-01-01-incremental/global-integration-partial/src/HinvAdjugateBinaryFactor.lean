import HinvBinaryDegreeRigidity
import Mathlib.Algebra.MvPolynomial.Funext

/-! Known primitive quadratic right-kernel coordinates divide every
column of the sextic matrix's evaluated adjugate. The remaining
homogeneous row has degree ten and no projective basepoint. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
open scoped Matrix
variable {F:Type*} [Field F] [IsAlgClosed F]

theorem adjugate_binary_factor
    (A:Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2) F))
    (hHom:∀i j,(A i j).IsHomogeneous 12)
    (hbase:∀x:Fin 2→F,x≠0→∃i j,eval x (A i j)≠0)
    (hcross:∀ x:Fin 2→F,x≠0→∀i i' j,
      eval x (binaryVeronese i)*eval x (A i' j)=
      eval x (binaryVeronese i')*eval x (A i j)) :
    ∃ell:Fin 3→MvPolynomial (Fin 2) F,
      BinaryBasepointFree ell∧(∀j,(ell j).IsHomogeneous 10)∧
      ∀i j,A i j=binaryVeronese i*ell j := by
  let a:=binaryVeronese (K:=F)
  have ha0:=binary_basepointfree_nonzero a binaryVeronese_basepointFree
  have hap:=binary_basepointfree_primitive a 2 binaryVeronese_homogeneous binaryVeronese_basepointFree
  have hx(j:Fin 3):∃c:MvPolynomial (Fin 2) F,∀i,A i j=c*a i:=by
    apply primitiveVector_proportional a (A.col j) ha0 hap
    intro i i'
    apply MvPolynomial.funext
    intro x
    simp only [map_mul,Matrix.col]
    by_cases hz:x=0
    · have hzero(k:Fin 3):eval x (a k)=0:=by
        rw [hz];fin_cases k <;> simp [a,binaryVeronese,eval_zero]
      rw [hzero,hzero,zero_mul,zero_mul]
    · exact hcross x hz i i' j
  choose ell hell using hx
  have he(i j:Fin 3):A i j=a i*ell j:=(hell j i).trans (mul_comm _ _)
  have hbaseEll:BinaryBasepointFree ell:=by
    intro x hx0
    obtain ⟨i,j,hij⟩:=hbase x hx0
    refine ⟨j,?_⟩
    intro hz
    exact hij (by rw [he,map_mul,hz,mul_zero])
  have ha00:a 0≠0:=by
    intro hz
    have hh:=congrArg (eval (![1,0]:Fin 2→F)) hz
    simp [a,binaryVeronese] at hh
  have hdegA:(a 0).totalDegree=2:=(binaryVeronese_homogeneous 0).totalDegree ha00
  have hEll(j:Fin 3):(ell j).IsHomogeneous 10:=by
    by_cases hz:ell j=0
    · rw [hz];exact isHomogeneous_zero _ _ _
    have hProd:(a 0*ell j).IsHomogeneous 12:=by rw [←he];exact hHom 0 j
    have hh:=hProd.totalDegree (mul_ne_zero ha00 hz)
    rw [totalDegree_mul_of_isDomain ha00 hz,hdegA] at hh
    have hdeg:(ell j).totalDegree=10:=by omega
    rw [←hdeg]
    exact (M3Atoms.homogeneous_factors ha00 hz hProd).2
  exact ⟨ell,hbaseEll,hEll,he⟩

set_option pp.fullNames true
#print axioms adjugate_binary_factor
end M3Integration
