import HinvPrimitiveRankOne
import HomogeneousFactor
import FixedReferenceArbitraryGauge

/-! Primitive homogeneous gauge by one UFD gcd extraction, not an
induction over common irreducibles. Fixed-reference cross equations
are scalar invariant for arbitrary constant vectors. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial M3Atoms
open scoped Matrix BigOperators
variable {K X I:Type*} [Field K]

theorem primitive_homogeneous_matrix_extract
    (P:Matrix (Fin 3) (Fin 3) (MvPolynomial X K)) (d:Nat)
    (hP:∀i j,(P i j).IsHomogeneous d) (hDet:P.det≠0):
    ∃ (g:MvPolynomial X K)(Q:Matrix (Fin 3) (Fin 3) (MvPolynomial X K))(e:Nat),
      g≠0∧e≤d∧Q.det≠0∧P=g • Q∧(∀i j,(Q i j).IsHomogeneous e)∧
      (∀p: MvPolynomial X K,Irreducible p→¬∀i j,p∣Q i j) := by
  let v:Fin 3×Fin 3→MvPolynomial X K:=fun j=>P j.1 j.2
  have hv:v≠0:=by
    intro hz
    have he:P=0:=Matrix.ext (fun i j=>congrFun hz (i,j))
    exact hDet (by rw [he];simp)
  obtain ⟨g,u,hg,hu,hprim,he⟩:=primitiveVector_extract v hv
  let Q:Matrix (Fin 3) (Fin 3) (MvPolynomial X K):=fun i j=>u (i,j)
  have hPQ:P=g • Q:=by
    apply Matrix.ext
    intro i j
    change P i j=g*Q i j
    exact he (i,j)
  have hQ:Q.det≠0:=by intro hz;apply hDet;rw [hPQ,Matrix.det_smul,hz,mul_zero]
  let e:=d-g.totalDegree
  refine ⟨g,Q,e,hg,by omega,hQ,hPQ,?_,?_⟩
  · intro i j
    by_cases hz:Q i j=0
    · rw [hz];exact MvPolynomial.isHomogeneous_zero _ _ e
    · have hp:(g*Q i j).IsHomogeneous d:=by rw [←show P i j=g*Q i j from he (i,j)];exact hP i j
      have hd:=hp.totalDegree (mul_ne_zero hg hz)
      rw [totalDegree_mul_of_isDomain hg hz] at hd
      have hdeg:(Q i j).totalDegree=e:=by dsimp [e];omega
      rw [←hdeg]
      exact (homogeneous_factors hg hz hp).2
  · intro p hp h
    apply hp.not_isUnit
    exact hprim p (fun j=>h j.1 j.2)

theorem arbitrary_reference_cross_cancel
    (P Q:Matrix (Fin 3) (Fin 3) (MvPolynomial X K))
    (g:MvPolynomial X K) (hg:g≠0) (hPQ:P=g • Q)
    (v:I→Fin 3→K) (f:I→Fin 3→MvPolynomial X K)
    (h:∀i r s,f i r*(P.mulVec (fun j=>MvPolynomial.C (v i j))) s=
      (P.mulVec (fun j=>MvPolynomial.C (v i j))) r*f i s):
    ∀i r s,f i r*(Q.mulVec (fun j=>MvPolynomial.C (v i j))) s=
      (Q.mulVec (fun j=>MvPolynomial.C (v i j))) r*f i s := by
  intro i r s
  apply mul_left_cancel₀ hg
  have hh:=h i r s
  rw [hPQ,Matrix.smul_mulVec] at hh
  simp only [Pi.smul_apply,smul_eq_mul] at hh
  linear_combination hh

set_option pp.fullNames true
#print axioms primitive_homogeneous_matrix_extract
#print axioms arbitrary_reference_cross_cancel
end M3Integration
