import OddPlaneEightCount

/-! Four positive groups, one of rank two and three of rank one,
are forced by exact stationary-R mass and the fullpoint four bound. -/
namespace M3Odd222
open scoped BigOperators
variable {A:Type*} [DecidableEq A]

theorem stationary_R_seven_count666 (F:Finset A) (n m:A→Nat) (z:Nat)
    (hz:z≤3) (hn:∀a∈F,1≤n a) (hm:∀a∈F,m a=n a+2)
    (hone:∀a∈F,n a=1→m a+z≤5)
    (hs:∑a∈F,n a=5) (hc:(∑a∈F,m a)+z=14):
    z=1∧F.card=4∧(∀a∈F,n a≤2):=by
  classical
  have he:(∑a∈F,m a)=(∑a∈F,n a)+2*F.card:=by
    calc
      _=∑a∈F,(n a+2):=Finset.sum_congr rfl hm
      _=_:=by simp [Finset.sum_add_distrib,mul_comm]
  have hcard:2*F.card+z=9:=by omega
  have hz1:z=1:=by
    by_contra h
    have hz3:z=3:=by omega
    have hF3:F.card=3:=by omega
    have h2:∀a∈F,2≤n a:=by
      intro a ha
      specialize hn a ha
      have hh:=hm a ha
      by_contra! hsmall
      have hn1:n a=1:=by omega
      have hcap:=hone a ha hn1
      omega
    have hsum:∑a∈F,2≤∑a∈F,n a:=Finset.sum_le_sum h2
    rw [hs] at hsum
    simp [hF3] at hsum
  refine ⟨hz1,by omega,?_⟩
  intro a ha
  have hF4:F.card=4:=by omega
  have hsum:=Finset.sum_erase_add F n ha
  have hle:∑b∈F.erase a,1≤∑b∈F.erase a,n b:=Finset.sum_le_sum
    (fun b hb=>hn b (Finset.mem_of_mem_erase hb))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_erase_of_mem ha,hF4] at hle
  omega

#print axioms stationary_R_seven_count666
end M3Odd222
