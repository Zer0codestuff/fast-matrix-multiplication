import SmallQuadricNet
/-! Elementary clique classification for pairwise intersecting vector
planes: they share a common line or lie in a common three-space. -/
namespace M3Foundation
open Module
variable {K X J : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]

theorem pairwise_plane_clique (P:J→Submodule K X)
    (h2:∀ j,Module.finrank K (P j)=2)
    (hpair:∀ i j,Module.finrank K (P i⊔P j : Submodule K X)≤3) :
    (∃ H:Submodule K X,Module.finrank K H≤3 ∧ ∀ j,P j≤H) ∨
    (∃ L:Submodule K X,Module.finrank K L=1 ∧ ∀ j,L≤P j) := by
  classical
  by_cases hJ:Nonempty J
  · let i:J:=Classical.choice hJ
    by_cases hsame:∀ j,P j=P i
    · exact Or.inl ⟨P i,(h2 i).le.trans (by decide),fun j=>(hsame j).le⟩
    push_neg at hsame
    obtain ⟨j,hij⟩:=hsame
    let E:=P i⊔P j
    let L:=P i⊓P j
    have hE:Module.finrank K E=3 := by
      have hh:=hpair i j
      change Module.finrank K E≤3 at hh
      by_contra hn
      have hEi : Module.finrank K E≤2 := by omega
      have hi:P i=E:=Submodule.eq_of_le_of_finrank_le le_sup_left (by rw [h2];exact hEi)
      have hj:P j=E:=Submodule.eq_of_le_of_finrank_le le_sup_right (by rw [h2];exact hEi)
      exact hij (hj.trans hi.symm)
    have hL:Module.finrank K L=1 := by
      have hdim:=Submodule.finrank_sup_add_finrank_inf_eq (P i) (P j)
      change Module.finrank K E+Module.finrank K L=_ at hdim
      rw [hE,h2,h2] at hdim
      omega
    by_cases hinside:∀ k,P k≤E
    · exact Or.inl ⟨E,hE.le,hinside⟩
    push_neg at hinside
    obtain ⟨k,hk⟩:=hinside
    have houtside (m:J) (hm:¬P m≤E):P m⊓E=L := by
      let Q:=P m⊓E
      have hQ:Module.finrank K Q≤1 := by
        by_contra! hbad
        have heq:Q=P m:=Submodule.eq_of_le_of_finrank_le inf_le_left (by rw [h2];omega)
        exact hm (heq ▸ inf_le_right)
      have hI : P m⊓P i≤Q := inf_le_inf le_rfl le_sup_left
      have hJ' : P m⊓P j≤Q := inf_le_inf le_rfl le_sup_right
      have hmi:=Submodule.finrank_sup_add_finrank_inf_eq (P m) (P i)
      have hmj:=Submodule.finrank_sup_add_finrank_inf_eq (P m) (P j)
      rw [h2,h2] at hmi hmj
      have hpi:=hpair m i
      have hpj:=hpair m j
      have hIeq:P m⊓P i=Q:=Submodule.eq_of_le_of_finrank_le hI (by omega)
      have hJeq:P m⊓P j=Q:=Submodule.eq_of_le_of_finrank_le hJ' (by omega)
      have hQL:Q≤L:=le_inf (hIeq ▸ inf_le_right) (hJeq ▸ inf_le_right)
      have hQdim:1≤Module.finrank K Q := by
        rw [← hIeq];omega
      exact Submodule.eq_of_le_of_finrank_le hQL (by rw [hL];omega)
    have hkL:=houtside k hk
    refine Or.inr ⟨L,hL,fun m=>?_⟩
    by_cases hm:P m≤E
    · have hle:P m⊓P k≤L := by
        rw [← hkL,inf_comm (P m) (P k)]
        exact inf_le_inf le_rfl hm
      have hd:=Submodule.finrank_sup_add_finrank_inf_eq (P m) (P k)
      rw [h2,h2] at hd
      have hp:=hpair m k
      have heq:P m⊓P k=L:=Submodule.eq_of_le_of_finrank_le hle (by rw [hL];omega)
      exact heq ▸ inf_le_left
    · exact (houtside m hm) ▸ inf_le_left
  · haveI : IsEmpty J := not_nonempty_iff.mp hJ
    exact Or.inl ⟨⊥,by simp,fun j=>isEmptyElim j⟩

#print axioms pairwise_plane_clique
end M3Foundation
