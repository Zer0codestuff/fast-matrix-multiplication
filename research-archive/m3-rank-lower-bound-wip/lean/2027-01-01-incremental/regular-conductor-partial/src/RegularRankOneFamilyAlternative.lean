import BinaryRowFamilyAlternative
/-! Dimension-free form of the existing rank-one family argument:
if the common domain has dimension at least two, the alternative
common kernel is nonzero. -/
namespace M3Foundation
open Module
variable {K V S Y:Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
theorem rankOne_family_line_or_nonzero_kernel (A:V→ₗ[K](S→ₗ[K]Y)) (hS:2≤Module.finrank K S)
    (hA:∀ u,Module.finrank K (A u).range≤1):
    (∃ H:Submodule K Y,Module.finrank K H≤1 ∧ ∀ u,(A u).range≤H) ∨
    (∃ E:Submodule K S,E≠⊥ ∧ ∀ u,E≤(A u).ker) := by
  classical
  by_cases h0:∀ u,(A u).range=⊥
  · exact Or.inl ⟨⊥,by simp,fun u=>by rw [h0 u]⟩
  push_neg at h0
  obtain ⟨u0,hu0⟩:=h0
  let H:=(A u0).range
  have hH:Module.finrank K H=1:=by
    change Module.finrank K (A u0).range=1
    have hh:=hA u0
    by_contra hn
    exact hu0 (Submodule.finrank_eq_zero.mp (by omega))
  by_cases hgood:∀ u,(A u).range≤H
  · exact Or.inl ⟨H,hH.le,hgood⟩
  push_neg at hgood
  obtain ⟨v,hv⟩:=hgood
  have hv1:Module.finrank K (A v).range=1:=by
    have hh:=hA v
    by_contra hn
    have hbot:(A v).range=⊥:=Submodule.finrank_eq_zero.mp (by omega)
    exact hv (by rw [hbot];exact bot_le)
  have heq:(A u0).ker=(A v).ker:=rankOne_distinct_kernel_eq _ _ hH hv1
    (fun he=>hv he.symm.le) (by rw [←map_add];exact hA _)
  let E:=(A u0).ker
  have hE:E≠⊥:=by
    intro hz
    have hd:=LinearMap.finrank_range_add_finrank_ker (A u0)
    change Module.finrank K H+Module.finrank K E=Module.finrank K S at hd
    rw [hz,finrank_bot] at hd
    omega
  refine Or.inr ⟨E,hE,fun w=>?_⟩
  by_cases hw:(A w).range=⊥
  · apply (show E≤⊤ from le_top).trans
    intro x hx
    have hh:A w x∈(A w).range:=⟨_,rfl⟩
    rwa [hw,Submodule.mem_bot] at hh
  have hw1:Module.finrank K (A w).range=1:=by
    have hh:=hA w
    by_contra hn
    exact hw (Submodule.finrank_eq_zero.mp (by omega))
  by_cases he:(A w).range=H
  · have hh:(A v).range≠(A w).range:=by rw [he];exact fun he=>hv he.le
    have hk:=rankOne_distinct_kernel_eq _ _ hv1 hw1 hh (by rw [←map_add];exact hA _)
    change (A u0).ker≤_
    rw [heq,hk]
  · have hk:=rankOne_distinct_kernel_eq _ _ hH hw1 (fun h=>he h.symm) (by rw [←map_add];exact hA _)
    exact hk.le

#print axioms rankOne_family_line_or_nonzero_kernel
end M3Foundation
