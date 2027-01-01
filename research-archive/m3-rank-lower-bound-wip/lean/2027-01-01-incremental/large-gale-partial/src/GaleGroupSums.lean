import GaleAffineDyads

/-! First/last corner projection algebra. A weighted moment with zero
total mass and two possible literal direction ratios can be expressed
using the coefficients of either subgroup separately. No ratio
separation assumption is needed for containment. -/
namespace M3TwoTriangle
open scoped BigOperators
variable {K J:Type*} [Field K] [Fintype J] [DecidableEq J]

theorem two_group_weighted_sum (G:Finset J) (w r:J→K) (s t:K)
    (hr:∀i,r i=if i∈G then t else s) (hz:∑ i:J,w i=0):
    (∑ i:J,r i*w i)=(t-s)*∑ i∈G,w i:=by
  classical
  calc
    _=∑ i:J,(s*w i+if i∈G then (t-s)*w i else 0):=by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hr i]
      by_cases hg:i∈G <;>simp [hg] <;>ring
    _=s*(∑ i:J,w i)+(t-s)*∑ i∈G,w i:=by
      rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
      congr 1
      symm
      calc
        _=∑ i∈G,(if i∈G then (t-s)*w i else 0):=by
          apply Finset.sum_congr rfl
          intro i hi;simp [hi]
        _=∑ i:J,(if i∈G then (t-s)*w i else 0):=by
          apply Finset.sum_subset (Finset.subset_univ G)
          intro i _ hi;simp [hi]
    _=_:=by rw [hz,mul_zero,zero_add]

theorem two_group_weighted_both (G:Finset J) (w r:J→K) (s t:K)
    (hr:∀i,r i=if i∈G then t else s) (hz:∑ i:J,w i=0):
    (∑ i:J,r i*w i)=(t-s)*∑ i∈G,w i ∧
      (∑ i:J,r i*w i)=(s-t)*∑ i∈Finset.univ\G,w i:=by
  refine ⟨two_group_weighted_sum G w r s t hr hz,?_⟩
  apply two_group_weighted_sum (Finset.univ\G) w r t s
  · intro i
    rw [hr i]
    by_cases hi:i∈G <;>simp [hi]
  · exact hz

#print axioms two_group_weighted_sum
#print axioms two_group_weighted_both
end M3TwoTriangle
