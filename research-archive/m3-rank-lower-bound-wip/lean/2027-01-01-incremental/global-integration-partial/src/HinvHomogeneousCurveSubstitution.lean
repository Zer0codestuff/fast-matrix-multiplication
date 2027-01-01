import HinvWeightedSubstitution
import HinvBinaryDegreeRigidity

/-! Composition and weighted degrees for the elementary plane,
smooth quadric, and cone kernel obstruction. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial Finsupp
open scoped BigOperators
variable {K X Y:Type*} [Field K] [Fintype X]

theorem eval_comp_substitution (k:X→MvPolynomial Y K) (x:Y→K) (p:MvPolynomial X K):
    eval x (aeval k p)=eval (fun i=>eval x (k i)) p := by
  change (aeval x) (aeval k p)=_
  rw [MvPolynomial.comp_aeval_apply]
  rfl

theorem homogeneous_substitution_uniform
    (p:MvPolynomial X K) (k:X→MvPolynomial Y K) (d h:Nat)
    (hp:p.IsHomogeneous d) (hk:∀i,(k i).IsHomogeneous h):
    (aeval k p).IsHomogeneous (h*d) := by
  apply homogeneous_substitution_weighted (fun _=>h) p k (h*d) _ hk
  intro m hm
  have hh:=hp hm
  change weight (1:X→Nat) m=d at hh
  rw [weight_eq_sum] at hh ⊢
  simp only [nsmul_eq_mul,Pi.one_apply,Nat.mul_one] at hh
  change (∑ i:X,m i)=d at hh
  simp only [nsmul_eq_mul,mul_comm _ h,←Finset.mul_sum]
  change h*(∑ i:X,m i)=h*d
  rw [hh]

theorem two_weight_homogeneous_combination
    (p:MvPolynomial X K) (w v:X→Nat) (a b m n:Nat)
    (hp:p.IsWeightedHomogeneous w a) (hq:p.IsWeightedHomogeneous v b):
    p.IsWeightedHomogeneous (fun i=>m*w i+n*v i) (m*a+n*b) := by
  intro d hd
  have ha:=hp hd
  have hb:=hq hd
  rw [weight_eq_sum] at ha hb ⊢
  simp only [nsmul_eq_mul] at ha hb ⊢
  change (∑ i:X,d i*w i)=a at ha
  change (∑ i:X,d i*v i)=b at hb
  change (∑ i:X,d i*(m*w i+n*v i))=m*a+n*b
  calc
    _= m*(∑ i:X,d i*w i)+n*(∑ i:X,d i*v i):=by
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _=_:=by rw [ha,hb]

theorem zero_weight_eval_independent
    (p:MvPolynomial X K) (w:X→Nat)
    (hp:p.IsWeightedHomogeneous w 0) (a b:X→K)
    (he:∀i,w i=0→a i=b i) :
    eval a p=eval b p := by
  rw [p.as_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [eval_monomial,eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
    Finsupp.prod_fintype _ _ (fun _=>pow_zero _)]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hw:w i=0
  · rw [he i hw]
  · have hdi:d i=0:=by
      by_contra hn
      have hh:=le_weight_of_ne_zero' (w:=w) hn
      rw [hp (MvPolynomial.mem_support_iff.mp hd)] at hh
      omega
    rw [hdi,pow_zero,pow_zero]

set_option pp.fullNames true
#print axioms eval_comp_substitution
#print axioms homogeneous_substitution_uniform
#print axioms two_weight_homogeneous_combination
#print axioms zero_weight_eval_independent
end M3Integration
