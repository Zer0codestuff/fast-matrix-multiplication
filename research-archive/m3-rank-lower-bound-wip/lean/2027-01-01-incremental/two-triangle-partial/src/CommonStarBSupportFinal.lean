import CommonStarBExtraRanks

/-! The exact five/seven count and native U/W span bounds force
the sole active old B solo to be slot7. Its coefficient is
nonzero, so the complete B* support is {5,6,7}+two pure
residual labels, with both held spans exactly dimension4. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
namespace StarBData
variable {D:ExactTriangleChart K} (B:StarBData D)

theorem Bstar_pure_card_ge3_of_no7 (l:Vec2 K) (hx:D.C.x 1=0) (heq:D.starOut l=D.fwdZeroU)
    (h5:5≤B.Bsupport.card) (h7:Sum.inl (7:Fin 11)∉B.Bsupport):
    3≤(B.BpureActive l).card:=by
  classical
  let J:=B.BpureActive l
  let O:Finset TriangleSlots:={Sum.inl 5,Sum.inl 6}
  have hsub:B.Bsupport⊆J∪O:=by
    intro i hi
    have hh:=B.Bstar_zero_shear_subset hx hi
    by_cases hJ:i∈D.thirdPure l
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hi,hJ⟩))
    · apply Finset.mem_union.mpr
      right
      rcases i with i|i
      · have hk:i∈({5,6,7,8}:Finset (Fin 11)):=(oldKnownSet_inl_iff _ _ _).mp hh
        have hn8:i≠8:=fun he=>hJ ((oldKnownSet_inl_iff _ _ _).mpr (by simp [he]))
        have hn7:i≠7:=fun he=>h7 (he ▸ hi)
        simp [O]
        simp at hk
        omega
      · exact False.elim (hJ ((oldKnownSet_inr_iff _ _ _).mpr (heq.symm ▸ (oldKnownSet_inr_iff _ _ _).mp hh)))
  have hh:=Finset.card_le_card hsub
  have hc:=Finset.card_union_le J O
  have hO:O.card=2:=by decide
  change 3≤J.card
  omega

theorem Bstar_pure_card_eq4_of_seven (l:Vec2 K) (hx:D.C.x 1=0) (h3:(D.starOut l).card=3)
    (heq:D.starOut l=D.fwdZeroU) (h7:B.Bsupport.card=7):(B.BpureActive l).card=4:=by
  classical
  let G:=oldKnownSet {5,6,7,8} D.fwdZeroU
  have hcard:G.card=7:=by
    rw [show G=oldKnownSet {5,6,7,8} D.fwdZeroU from rfl,oldKnownSet,Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_image_of_injective _ Sum.inr_injective,←heq,h3]
      norm_num
    · apply Finset.disjoint_left.mpr
      intro i hi hj
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hi
      obtain ⟨q,hq,hEq⟩:=Finset.mem_image.mp hj
      contradiction
  have hsub:B.Bsupport⊆G:=B.Bstar_zero_shear_subset hx
  have he:B.Bsupport=G:=Finset.eq_of_subset_of_card_le hsub (by omega)
  have hJ:D.thirdPure l⊆G:=by
    intro i hi
    rcases i with i|i
    · have h8:i=8:=by simpa using (oldKnownSet_inl_iff _ _ _).mp hi
      exact (oldKnownSet_inl_iff _ _ _).mpr (by simp [h8])
    · exact (oldKnownSet_inr_iff _ _ _).mpr (heq ▸ (oldKnownSet_inr_iff _ _ _).mp hi)
  rw [BpureActive,he,Finset.inter_eq_right.mpr hJ,D.thirdPure_card l h3]

theorem Bstar_support_final (l:Vec2 K) (hc:l 0≠0) (hd:l 1≠0) (h3:(D.starOut l).card=3)
    (heq:D.starOut l=D.fwdZeroU) (hx:D.C.x 1=0):
    B.Bsupport.card=5∧Sum.inl (7:Fin 11)∈B.Bsupport∧Sum.inl (8:Fin 11)∉B.Bsupport∧
      Module.finrank K B.BactiveU=4∧Module.finrank K B.BactiveW=4:=by
  classical
  have hcases:=B.Bstar_support5_7 hx (heq ▸ h3)
  have h5:5≤B.Bsupport.card:=by omega
  have hu:=B.Bstar_U_rank_ge4 h5
  have hw:=B.Bstar_W_rank_ge4 h5
  have hsy:=B.Bstar_sylvester
  have hpure:=B.Bstar_U_pure_rank l hc hd h3 (by rw [heq])
  have h7:Sum.inl (7:Fin 11)∈B.Bsupport:=by
    by_contra hn
    have hp:=B.Bstar_pure_card_ge3_of_no7 l hx heq h5 hn
    by_cases h8:Sum.inl (8:Fin 11)∈B.Bsupport
    · have hG:B.Bsupport⊆oldKnownSet {5,6,8} D.fwdZeroU:=by
        intro i hi
        have hm:=B.Bstar_zero_shear_subset hx hi
        rcases i with i|i
        · apply (oldKnownSet_inl_iff _ _ _).mpr
          have hk:= (oldKnownSet_inl_iff _ _ _).mp hm
          have hn7:i≠7:=fun he=>hn (he ▸ hi)
          simp at hk ⊢
          omega
        · exact (oldKnownSet_inr_iff _ _ _).mpr ((oldKnownSet_inr_iff _ _ _).mp hm)
      have hh:=Finset.card_le_card hG
      have hcap:=oldKnownSet_card_le ({5,6,8}:Finset (Fin 11)) D.fwdZeroU
      have hc:({5,6,8}:Finset (Fin 11)).card=3:=by decide
      have h3':D.fwdZeroU.card=3:=heq ▸ h3
      omega
    · have hG:B.Bsupport⊆oldKnownSet {5,6} D.fwdZeroU:=by
        intro i hi
        have hm:=B.Bstar_zero_shear_subset hx hi
        rcases i with i|i
        · apply (oldKnownSet_inl_iff _ _ _).mpr
          have hk:=(oldKnownSet_inl_iff _ _ _).mp hm
          have hn7:i≠7:=fun he=>hn (he ▸ hi)
          have hn8:i≠8:=fun he=>h8 (he ▸ hi)
          simp at hk ⊢
          omega
        · exact (oldKnownSet_inr_iff _ _ _).mpr ((oldKnownSet_inr_iff _ _ _).mp hm)
      have hh:=Finset.card_le_card hG
      have hcap:=oldKnownSet_card_le ({5,6}:Finset (Fin 11)) D.fwdZeroU
      have hc:({5,6}:Finset (Fin 11)).card=2:=by decide
      have h3':D.fwdZeroU.card=3:=heq ▸ h3
      omega
  have h8:Sum.inl (8:Fin 11)∉B.Bsupport:=by
    intro hm
    have hW:=B.Bstar_W_two_solos_rank h7 hm
    rcases hcases with h|h
    · omega
    · have hp:=B.Bstar_pure_card_eq4_of_seven l hx h3 heq h
      omega
  have hG:B.Bsupport⊆oldKnownSet {5,6,7} D.fwdZeroU:=by
    intro i hi
    have hm:=B.Bstar_zero_shear_subset hx hi
    rcases i with i|i
    · apply (oldKnownSet_inl_iff _ _ _).mpr
      have hk:=(oldKnownSet_inl_iff _ _ _).mp hm
      have hn8:i≠8:=fun he=>h8 (he ▸ hi)
      simp at hk ⊢
      omega
    · exact (oldKnownSet_inr_iff _ _ _).mpr ((oldKnownSet_inr_iff _ _ _).mp hm)
  have hh:=Finset.card_le_card hG
  have hcap:=oldKnownSet_card_le ({5,6,7}:Finset (Fin 11)) D.fwdZeroU
  have hc':({5,6,7}:Finset (Fin 11)).card=3:=by decide
  have h3':D.fwdZeroU.card=3:=heq ▸ h3
  have hcard:B.Bsupport.card=5:=by omega
  exact ⟨hcard,h7,h8,by omega,by omega⟩

end StarBData
end ExactTriangleChart
#print axioms ExactTriangleChart.StarBData.Bstar_pure_card_ge3_of_no7
#print axioms ExactTriangleChart.StarBData.Bstar_support_final
end M3TwoTriangle
