import HinvWeightedSubstitution
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The cone (x²,xy,y²,z) has weights (1,1,2). A homogeneous
primitive kernel coordinate nonzero at its vertex must have even
weight; every monomial of that weight descends to an ordinary
homogeneous polynomial in the four cone coordinates. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial Finsupp
open scoped BigOperators
variable {K:Type*} [Field K]

def coneWeight : Fin 3→Nat := ![1,1,2]

def coneParam : Fin 4→MvPolynomial (Fin 3) K :=
  ![X 0^2,X 0*X 1,X 1^2,X 2]

theorem cone_weight_formula (d:Fin 3→₀ Nat):
    weight coneWeight d=d 0+d 1+2*d 2 := by
  simp [weight_eq_sum,Fin.sum_univ_three,coneWeight,Nat.nsmul_eq_mul,Nat.mul_comm]

theorem cone_weight_even_of_vertex
    (p:MvPolynomial (Fin 3) K) (d:Nat) (hp:p.IsWeightedHomogeneous coneWeight d)
    (hv:eval ![0,0,1] p≠0) : d%2=0 := by
  have hh:=hv
  rw [p.as_sum,map_sum] at hh
  obtain ⟨m,hm,hne⟩:=Finset.exists_ne_zero_of_sum_ne_zero hh
  rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_three] at hne
  have h0:m 0=0:=by
    by_contra hn
    simp [zero_pow hn] at hne
  have h1:m 1=0:=by
    by_contra hn
    simp [zero_pow hn] at hne
  have hdeg:=hp (MvPolynomial.mem_support_iff.mp hm)
  rw [cone_weight_formula,h0,h1,zero_add] at hdeg
  omega

def coneLiftExponent (a:Fin 3→₀ Nat):Fin 4→₀ Nat:=
  Finsupp.equivFunOnFinite.symm ![a 0/2,a 0%2,a 1/2,a 2]

theorem coneLiftExponent_cells (a:Fin 3→₀ Nat):
    coneLiftExponent a 0=a 0/2∧coneLiftExponent a 1=a 0%2∧
    coneLiftExponent a 2=a 1/2∧coneLiftExponent a 3=a 2 := by
  simp [coneLiftExponent]

theorem coneLiftExponent_degree (a:Fin 3→₀ Nat) (d:Nat)
    (ha:weight coneWeight a=2*d): (coneLiftExponent a).degree=d := by
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_four]
  obtain ⟨h0,h1,h2,h3⟩:=coneLiftExponent_cells a
  rw [h0,h1,h2,h3]
  rw [cone_weight_formula] at ha
  omega

theorem coneLiftExponent_eval (a:Fin 3→₀ Nat) (c:K) (d:Nat)
    (ha:weight coneWeight a=2*d):
    aeval (coneParam (K:=K)) (monomial (coneLiftExponent a) c)=monomial a c := by
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_four,
    monomial_eq,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_three]
  obtain ⟨h0,h1,h2,h3⟩:=coneLiftExponent_cells a
  rw [h0,h1,h2,h3]
  change C c*((X (0:Fin 3)^2)^(a 0/2)*(X 0*X 1)^(a 0%2)*
    (X 1^2)^(a 1/2)*X 2^(a 2))=C c*(X 0^(a 0)*X 1^(a 1)*X 2^(a 2))
  rw [←pow_mul,←pow_mul,mul_pow]
  rw [cone_weight_formula] at ha
  have hpar:a 0%2=a 1%2:=by omega
  calc
    _=C c*(X (0:Fin 3)^(2*(a 0/2))*X 0^(a 0%2))*
        (X (1:Fin 3)^(2*(a 1/2))*X 1^(a 0%2))*X 2^(a 2):=by ring
    _=_:=by
      rw [←pow_add,←pow_add,show 2*(a 0/2)+a 0%2=a 0 by omega,
        show 2*(a 1/2)+a 0%2=a 1 by omega]
      ring

theorem cone_weighted_descent (p:MvPolynomial (Fin 3) K) (d:Nat)
    (hp:p.IsWeightedHomogeneous coneWeight (2*d)):
    ∃q:MvPolynomial (Fin 4) K,q.IsHomogeneous d∧aeval (coneParam (K:=K)) q=p := by
  let q:MvPolynomial (Fin 4) K:=∑a∈p.support,monomial (coneLiftExponent a) (p.coeff a)
  refine ⟨q,?_,?_⟩
  · change q∈homogeneousSubmodule (Fin 4) K d
    unfold q
    apply Submodule.sum_mem
    intro a ha
    exact isHomogeneous_monomial _ (coneLiftExponent_degree a d (hp (MvPolynomial.mem_support_iff.mp ha)))
  · unfold q
    rw [map_sum]
    conv_rhs=>rw [p.as_sum]
    exact Finset.sum_congr rfl fun a ha=>coneLiftExponent_eval a (p.coeff a) d (hp (MvPolynomial.mem_support_iff.mp ha))

set_option pp.fullNames true
#print axioms cone_weight_formula
#print axioms cone_weight_even_of_vertex
#print axioms coneLiftExponent_cells
#print axioms coneLiftExponent_degree
#print axioms coneLiftExponent_eval
#print axioms cone_weighted_descent
end M3Integration
