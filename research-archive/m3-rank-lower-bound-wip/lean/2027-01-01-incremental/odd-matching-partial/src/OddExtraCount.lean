import OddRaw

/-! Literal combinatorics of the two extra labels in an old-axis
saturated plane. The support sets of the known atoms are exact, and
the two extras cannot be unassigned. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223

def oddBunion : Finset (Fin 21) := oddSetsB 0 ∪ oddSetsB 1

theorem oddBunion_card666 : oddBunion.card=6:=by decide

theorem oddBunion_subset666 (I₀:Finset (Fin 21)) (hB:∀j,oddSetsB j⊆I₀):
    oddBunion⊆I₀:=Finset.union_subset (hB 0) (hB 1)

theorem odd_plane8_extra_cases666 (I₀:Finset (Fin 21)) (h8:I₀.card=8)
    (hB:∀j,oddSetsB j⊆I₀) (hC:∀j,(oddSetsC j\I₀).card≤1):
    I₀=oddBunion∪{1,3}∨I₀=oddBunion∪{10,11}∨
      I₀=oddBunion∪{1,10}∨I₀=oddBunion∪{3,11}:=by
  classical
  have hc0:3∈I₀∨10∈I₀:=by
    by_contra! hn
    have hs:({3,10}:Finset (Fin 21))⊆oddSetsC 0\I₀:=by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact Finset.mem_sdiff.mpr ⟨by decide,hn.1⟩
      · have he:i=10:=Finset.mem_singleton.mp hi
        subst i
        exact Finset.mem_sdiff.mpr ⟨by decide,hn.2⟩
    have hc:=Finset.card_le_card hs
    have hd:({3,10}:Finset (Fin 21)).card=2:=by decide
    rw [hd] at hc
    have hcap:=hC 0
    omega
  have hc1:1∈I₀∨11∈I₀:=by
    by_contra! hn
    have hs:({1,11}:Finset (Fin 21))⊆oddSetsC 1\I₀:=by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact Finset.mem_sdiff.mpr ⟨by decide,hn.1⟩
      · have he:i=11:=Finset.mem_singleton.mp hi
        subst i
        exact Finset.mem_sdiff.mpr ⟨by decide,hn.2⟩
    have hc:=Finset.card_le_card hs
    have hd:({1,11}:Finset (Fin 21)).card=2:=by decide
    rw [hd] at hc
    have hcap:=hC 1
    omega
  have he (i j:Fin 21) (hi:i∈I₀) (hj:j∈I₀)
      (hd:(oddBunion∪{i,j}).card=8):I₀=oddBunion∪{i,j}:=by
    apply (Finset.eq_of_subset_of_card_le (Finset.union_subset
      (oddBunion_subset666 I₀ hB) ?_) (by rw [h8,hd])).symm
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact hi
    · exact (Finset.mem_singleton.mp hk).symm ▸ hj
  rcases hc0 with h3|h10 <;> rcases hc1 with h1|h11
  · exact Or.inl (he 1 3 h1 h3 (by decide))
  · exact Or.inr (Or.inr (Or.inr (he 3 11 h3 h11 (by decide))))
  · exact Or.inr (Or.inr (Or.inl (he 1 10 h1 h10 (by decide))))
  · exact Or.inr (Or.inl (he 10 11 h10 h11 (by decide)))

#print axioms odd_plane8_extra_cases666
end M3Odd222
