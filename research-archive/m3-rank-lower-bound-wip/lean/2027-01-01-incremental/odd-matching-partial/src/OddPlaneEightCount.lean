import ArbitraryPlaneCount730

/-! Exact group-count alternatives in an arbitrary saturated eight plane.
No station assumption: this extends the existing high-group count to
include the four rank-one-group patterns of odd matching [6,6,6]. -/
namespace M3Odd222
open scoped BigOperators
open M3Low223
variable {L:Type*} [DecidableEq L]

theorem odd_plane8_count666 (F:Finset L) (n m:L→Nat) (z:Nat)
    (hz:z≤3) (hn:∀l∈F,1≤n l) (hm:∀l∈F,m l≤5)
    (hone:∀l∈F,n l=1→m l≤3∧m l+z≤5)
    (hsn:∑l∈F,n l=4) (hsm:(∑l∈F,m l)+z=13):
    (z=1∧F.card=4∧∀l∈F,n l=1∧m l=3)∨
    (z=2∧∃l∈F,n l=1∧m l=2)∨
    (z=2∧∃l∈F,n l=2∧m l=5)∨
    (z=3∧F.card=2∧∀l∈F,n l=2∧m l=5):=by
  classical
  by_cases hh:∃l∈F,2≤n l
  · obtain ⟨l,hl,hhigh⟩:=hh
    rcases arbitrary_plane_group_count730 F n m z hz hn hm hone hsn hsm l hl hhigh with ha|hb
    · exact Or.inr (Or.inr (Or.inl ⟨ha.1,l,hl,ha.2⟩))
    · exact Or.inr (Or.inr (Or.inr hb))
  · have h1 (l:L) (hl:l∈F):n l=1:=by
      have he:=hn l hl
      have he':¬2≤n l:=fun h=>hh ⟨l,hl,h⟩
      omega
    have hcard:F.card=4:=by
      have he:∑l∈F,n l=∑l∈F,(1:Nat):=Finset.sum_congr rfl h1
      rw [hsn] at he
      simpa using he.symm
    have hml (l:L) (hl:l∈F):m l≤3:=(hone l hl (h1 l hl)).1
    have hsum:∑l∈F,m l≤F.card*3:=by
      simpa using Finset.sum_le_sum (s:=F) hml
    rw [hcard] at hsum
    have hzlo:1≤z:=by omega
    have hzhi:z≤2:=by
      by_contra! h
      have hz3:z=3:=by omega
      have he:∑l∈F,m l≤F.card*2:=by
        have hl (l:L) (hl:l∈F):m l≤2:=by
          have hh:=(hone l hl (h1 l hl)).2
          omega
        simpa using Finset.sum_le_sum (s:=F) hl
      rw [hcard] at he
      omega
    have hother (l:L) (hl:l∈F):∑j∈F.erase l,m j≤9:=by
      have he:∑j∈F.erase l,m j≤(F.erase l).card*3:=by
        simpa using Finset.sum_le_sum (s:=F.erase l) (fun j hj=>hml j (Finset.mem_of_mem_erase hj))
      rw [Finset.card_erase_of_mem hl,hcard] at he
      exact he
    by_cases h:z=1
    · refine Or.inl ⟨h,hcard,fun l hl=>⟨h1 l hl,?_⟩⟩
      have he:=Finset.sum_erase_add F m hl
      have ho:=hother l hl
      have hm':=hml l hl
      omega
    · have h2:z=2:=by omega
      refine Or.inr (Or.inl ⟨h2,?_⟩)
      by_contra! he
      have hall (l:L) (hl:l∈F):m l=3:=by
        have hle:=hml l hl
        have hnot: m l≠2:=fun h=>he l hl (h1 l hl) h
        have hsum':=Finset.sum_erase_add F m hl
        have ho:=hother l hl
        omega
      have ht:∑l∈F,m l=∑l∈F,(3:Nat):=Finset.sum_congr rfl hall
      simp [hcard] at ht
      omega

#print axioms odd_plane8_count666
end M3Odd222
