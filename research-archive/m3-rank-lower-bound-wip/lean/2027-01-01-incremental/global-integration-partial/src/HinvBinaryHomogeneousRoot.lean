import HinvWeightedSubstitution
import HomogeneousFactor
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! A nonconstant homogeneous binary polynomial over an algebraically
closed field has a projective zero, and a basepoint-free homogeneous
binary vector has no common nonunit divisor. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial Finsupp
open scoped BigOperators
variable {K:Type*} [Field K]

def binaryAffine (p:MvPolynomial (Fin 2) K):Polynomial K :=
  aeval (![Polynomial.X,1]:Fin 2→Polynomial K) p

theorem binaryAffine_monomial (d:Fin 2→₀ Nat) (c:K) :
    binaryAffine (monomial d c)=Polynomial.monomial (d 0) c := by
  rw [binaryAffine,aeval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_two]
  simp [Polynomial.C_mul_X_pow_eq_monomial]

theorem binaryAffine_eval (p:MvPolynomial (Fin 2) K) (t:K) :
    (binaryAffine p).eval t= MvPolynomial.eval ![t,1] p := by
  rw [p.as_sum]
  change (Polynomial.evalRingHom t) (aeval (![Polynomial.X,1]:Fin 2→Polynomial K) _)=_
  rw [map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  change (binaryAffine (monomial d (p.coeff d))).eval t=_
  rw [binaryAffine_monomial,Polynomial.eval_monomial,MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_two]
  simp

theorem binaryInfinity_monomial (d:Fin 2→₀ Nat) (c:K):
    MvPolynomial.eval ![(1:K),0] (monomial d c)=if d 1=0 then c else 0 := by
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_two]
  by_cases h:d 1=0 <;> simp [h,zero_pow]

theorem binaryAffine_leading_coeff (p:MvPolynomial (Fin 2) K) (h:Nat)
    (hp:p.IsHomogeneous h):
    (binaryAffine p).coeff h=MvPolynomial.eval ![1,0] p := by
  rw [p.as_sum]
  change ((aeval (![Polynomial.X,1]:Fin 2→Polynomial K)) _).coeff h=_
  rw [map_sum, map_sum,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro d hd
  change (binaryAffine (monomial d (p.coeff d))).coeff h=_
  rw [binaryAffine_monomial,binaryInfinity_monomial,Polynomial.coeff_monomial_apply]
  have hdeg:d 0+d 1=h:=by
    have hh:=hp (MvPolynomial.mem_support_iff.mp hd)
    change Finsupp.weight (1:Fin 2→Nat) d=h at hh
    simpa [Finsupp.weight_eq_sum,Fin.sum_univ_two,Nat.nsmul_eq_mul] using hh
  have he:d 0=h↔d 1=0:=by omega
  by_cases hzero:d 1=0
  · simp [hzero,(he.mpr hzero).symm]
  · have hn:h≠d 0:=Ne.symm (fun hq=>hzero (he.mp hq))
    simp [hzero,hn]

theorem homogeneous_binary_projective_root [IsAlgClosed K]
    (p:MvPolynomial (Fin 2) K) (h:Nat) (hp:p.IsHomogeneous h) (hh:0<h):
    ∃ x:Fin 2→K,x≠0∧MvPolynomial.eval x p=0 := by
  by_cases hz:MvPolynomial.eval ![1,0] p=0
  · refine ⟨![1,0],?_,hz⟩
    intro he
    have h0:=congrFun he 0
    simp at h0
  have hc:(binaryAffine p).coeff h≠0:=by rwa [binaryAffine_leading_coeff p h hp]
  have hnat:=Polynomial.le_natDegree_of_ne_zero hc
  have hpd:(binaryAffine p).degree≠0:=by
    intro he
    -- A polynomial of degree zero has natural degree zero.
    have he':(binaryAffine p).natDegree=0:=Polynomial.natDegree_eq_of_degree_eq_some he
    omega
  obtain ⟨t,ht⟩:=IsAlgClosed.exists_root (binaryAffine p) hpd
  refine ⟨![t,1],?_,?_⟩
  · intro he
    have h1:=congrFun he 1
    simp at h1
  · rw [←binaryAffine_eval]
    exact ht

theorem binary_basepointfree_primitive [IsAlgClosed K] {J:Type*}
    (v:J→MvPolynomial (Fin 2) K) (h:Nat) (hv:∀i,(v i).IsHomogeneous h)
    (hbase:∀x:Fin 2→K,x≠0→∃i,MvPolynomial.eval x (v i)≠0):
    PrimitiveVector v := by
  intro c hc
  obtain ⟨i0,hi0⟩:=hbase ![1,0] (by intro he;have h0:=congrFun he 0;simp at h0)
  have hv0:v i0≠0:=by intro he;exact hi0 (by rw [he,map_zero])
  obtain ⟨q,hq⟩:=hc i0
  have hprod:c*q≠0:=by rwa [←hq]
  have hc0:c≠0:=left_ne_zero_of_mul hprod
  have hq0:q≠0:=right_ne_zero_of_mul hprod
  have hhom:(c*q).IsHomogeneous h:=by rw [←hq];exact hv i0
  have hh:=(M3Atoms.homogeneous_factors hc0 hq0 hhom).1
  by_contra hn
  have hdeg:0<c.totalDegree:=by
    apply Nat.pos_of_ne_zero
    intro hzero
    have hconst:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hzero
    rw [hconst] at hc0 hn
    exact hn (IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr (fun hz=>hc0 (by simp [hz]))))
  obtain ⟨x,hx,hx0⟩:=homogeneous_binary_projective_root c c.totalDegree hh hdeg
  obtain ⟨i,hi⟩:=hbase x hx
  obtain ⟨r,hr⟩:=hc i
  exact hi (by rw [hr,map_mul,hx0,zero_mul])

set_option pp.fullNames true
#print axioms binaryAffine_eval
#print axioms binaryAffine_monomial
#print axioms binaryInfinity_monomial
#print axioms binaryAffine_leading_coeff
#print axioms homogeneous_binary_projective_root
#print axioms binary_basepointfree_primitive
end M3Integration
