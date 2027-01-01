import FoundationIntegration

/-! Native sandwich contraction of an exact Brent tape. This is a
coordinate identity, not a rank estimate or a new structural axiom. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation
variable {K P Q S I:Type*} [Field K] [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq Q]

theorem native_sandwich
    (T:MatrixTape K P Q S I) (hT:T.BrentExact) (X:Matrix S P K) (q r:Q) :
    ∑ i,(T.V i*X*T.U i) r q • T.W i=if q=r then X else 0 := by
  classical
  ext s' p'
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.ite_apply,Matrix.zero_apply]
  calc
    (∑ i,(∑ p,(∑ s,T.V i r s*X s p)*T.U i p q)*T.W i s' p') =
        ∑ p:P,∑ s:S,X s p*(∑ i,T.U i p q*T.V i r s*T.W i s' p') := by
      simp_rw [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      have hsum:(∑ p:P,∑ s:S,X s p*(∑ i,T.U i p q*T.V i r s*T.W i s' p'))=
          ∑ p:P,∑ s:S,X s p*(if p=p' ∧ q=r ∧ s=s' then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro s _
        congr 1
        have hh:=hT p q r s s' p'
        by_cases hd:p=p' ∧ q=r ∧ s=s' <;> simpa [hd] using hh
      rw [hsum]
      change (∑ p:P,∑ s:S,X s p*(if p=p' ∧ q=r ∧ s=s' then 1 else 0))=(if q=r then X s' p' else 0)
      by_cases h:q=r
      · rw [if_pos h]
        simp [h,ite_and,mul_ite,Finset.sum_ite_eq']
      · rw [if_neg h]
        simp [h,Matrix.zero_apply]

#print axioms native_sandwich
end M3Integration
