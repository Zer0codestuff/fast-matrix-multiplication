import PlaneSmallRank730
/-! An exact-six nonold ratio partition has precisely the 7+5
split, with projected ranks 3+2 respectively. -/
open scoped BigOperators
namespace M3Low223
variable {L:Type*} [DecidableEq L]

theorem exact_six_counts730 (F:Finset L) (n m:L→ℕ)
    (hn:∀l∈F,2≤n l) (hm:∀l∈F,m l≤7) (h2:∀l∈F,n l=2→m l≤5)
    (hns:∑l∈F,n l=5) (hms:∑l∈F,m l=12):
    ∃a b:L,a≠b∧F={a,b}∧n a=3∧n b=2∧m a=7∧m b=5:=by
  classical
  have hnle:=Finset.sum_le_sum hn
  have hmle:=Finset.sum_le_sum hm
  rw [Finset.sum_const,smul_eq_mul,hns] at hnle
  rw [Finset.sum_const,smul_eq_mul,hms] at hmle
  have hc:F.card=2:=by omega
  obtain ⟨a,b,hab,hF⟩:=Finset.card_eq_two.mp hc
  have ha:a∈F:=by rw [hF];simp
  have hb:b∈F:=by rw [hF];simp
  have hna:=hn a ha
  have hnb:=hn b hb
  have hma:=hm a ha
  have hmb:=hm b hb
  rw [hF,Finset.sum_pair hab] at hns hms
  by_cases hb2:n b=2
  · have hm2:=h2 b hb hb2
    exact ⟨a,b,hab,hF,by omega,hb2,by omega,by omega⟩
  · have ha2:n a=2:=by omega
    have hm2:=h2 a ha ha2
    exact ⟨b,a,Ne.symm hab,by rw [hF];ext i;simp [or_comm],by omega,ha2,by omega,by omega⟩

#print axioms exact_six_counts730
end M3Low223
