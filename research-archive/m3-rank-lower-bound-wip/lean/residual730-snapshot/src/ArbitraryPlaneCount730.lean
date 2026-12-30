import Chart730Planes

/-! Exact integer stationary group census for an arbitrary saturated
plane of eight labels. The high group is supplied by one full actual
opposite station in the complement. -/
namespace M3Low223
open scoped BigOperators
variable {L:Type*} [DecidableEq L]

theorem arbitrary_plane_group_count730 (F:Finset L) (n m:L→Nat) (z:Nat)
    (hz:z≤3) (hn:∀l∈F,1≤n l) (hm:∀l∈F,m l≤5)
    (hone:∀l∈F,n l=1→m l≤3∧m l+z≤5)
    (hsn:∑l∈F,n l=4) (hsm:(∑l∈F,m l)+z=13)
    (l0:L) (hl0:l0∈F) (hhigh:2≤n l0):
    (z=2∧n l0=2∧m l0=5)∨
      (z=3∧F.card=2∧∀l∈F,n l=2∧m l=5):=by
  classical
  have hle (l:L) (hl:l∈F):m l≤3*n l:=by
    by_cases h:n l=1
    · have hh:=(hone l hl h).1;omega
    · have h' := hn l hl
      have hh:=hm l hl
      omega
  have hsle:=Finset.sum_le_sum (s:=F.erase l0) (fun l hl=>hle l (Finset.mem_of_mem_erase hl))
  rw [←Finset.mul_sum] at hsle
  have hsne:=Finset.sum_erase_add F n hl0
  have hsme:=Finset.sum_erase_add F m hl0
  rw [hsn] at hsne
  have hbig:=hm l0 hl0
  have hzlo:2≤z:=by omega
  by_cases h:z=2
  · exact Or.inl ⟨h,by omega,by omega⟩
  have hz3:z=3:=by omega
  have hs:∀l∈F,2*m l≤5*n l:=by
    intro l hl
    by_cases h1:n l=1
    · have he:=(hone l hl h1).2
      omega
    · have hh:=hm l hl
      have hn' := hn l hl
      omega
  have he:∀l∈F,2*m l=5*n l:=by
    intro l hl
    have hsle:=Finset.sum_le_sum (s:=F.erase l) (fun j hj=>hs j (Finset.mem_of_mem_erase hj))
    simp_rw [←Finset.mul_sum] at hsle
    have hne:=Finset.sum_erase_add F n hl
    have hme:=Finset.sum_erase_add F m hl
    rw [hsn] at hne
    have hh:=hs l hl
    omega
  have hh:∀l∈F,n l=2∧m l=5:=by
    intro l hl
    have hne:=he l hl
    have hnl:=hn l hl
    have hml:=hm l hl
    omega
  have hcard:F.card=2:=by
    have he:∑l∈F,n l=∑l∈F,(2:Nat):=Finset.sum_congr rfl (fun l hl=>(hh l hl).1)
    rw [hsn] at he
    simp at he
    omega
  exact Or.inr ⟨hz3,hcard,hh⟩

#print axioms arbitrary_plane_group_count730
end M3Low223
