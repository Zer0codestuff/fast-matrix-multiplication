import CriticalProjection

/-! Small natural-number bounds, with no field characteristic dependency. -/
namespace M3CriticalFive
open scoped BigOperators

theorem small_end_square_budget {k d:ℕ} (h:k+d=5) (hk:k≤2) :
    2*d+1+k+(k+1).choose 2≤12 := by
  interval_cases k <;> norm_num at * <;> omega

theorem split_three_square_budget {J:Type*} [Fintype J] (g:J→ℕ)
    (hs : ∑ j,g j=3) (hm:∀ j,g j≤2) :
    (∑j,(g j+1).choose 2)≤4 := by
  have hlocal (j:J) : 2*(g j+1).choose 2≤3*g j := by
    have hh:=hm j
    interval_cases h : g j <;> norm_num
  have hh:=Finset.sum_le_sum (fun j (_:j∈Finset.univ)=>hlocal j)
  simp_rw [← Finset.mul_sum] at hh
  omega

theorem positive_fiber_square_budget {g b:ℕ} (hg:0<g) (hg4:g≤4)
    (hb8:b≤8) (hb:b≤(g+2).choose 2) : b≤3*g := by
  interval_cases g <;> norm_num [Nat.choose] at * <;> omega

theorem localized_four_budget {J:Type*} [Fintype J] (g b:J→ℕ)
    (hs:∑j,g j=4) (h8:∀ j,b j≤8)
    (hb:∀ j,b j≤g j+(g j+1).choose 2) :
    ∑j,b j≤10 := by
  classical
  by_cases h : ∃ a,3≤g a
  · obtain ⟨a,ha⟩:=h
    have hsumg := Finset.sum_erase_add (Finset.univ:Finset J) g (Finset.mem_univ a)
    have hrest : (∑j∈Finset.univ.erase a,g j)≤1 := by omega
    have hl (j:J) (hj:j∈Finset.univ.erase a) : b j≤2*g j := by
      have hh := Finset.single_le_sum_of_canonicallyOrdered (f:=g) hj
      have hg1 : g j≤1 := hh.trans hrest
      have hbj:=hb j
      interval_cases h : g j <;> norm_num at * <;> omega
    have hh:=Finset.sum_le_sum hl
    rw [← Finset.mul_sum] at hh
    have hsumb:=Finset.sum_erase_add (Finset.univ:Finset J) b (Finset.mem_univ a)
    have hba:=h8 a
    omega
  · push_neg at h
    have hl(j:J) : 2*b j≤5*g j := by
      have hj:=h j
      have hbj:=hb j
      interval_cases h : g j <;> norm_num at * <;> omega
    have hh:=Finset.sum_le_sum (fun j (_:j∈Finset.univ)=>hl j)
    simp_rw [← Finset.mul_sum] at hh
    omega

#print axioms small_end_square_budget
#print axioms split_three_square_budget
#print axioms localized_four_budget
end M3CriticalFive
