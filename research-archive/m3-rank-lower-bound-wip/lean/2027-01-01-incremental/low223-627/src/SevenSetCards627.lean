import SevenSetDefs627
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]


namespace SevenBase627
variable {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    {E:SixData627 D} (Q:SevenBase627 E)

include Q in
theorem hOsub:D.O⊆P.I\P.Lmiss:=by
  intro i hi
  have hi5:i∈P.I5:=by rw [D.hO];exact Finset.mem_union_right _ hi
  exact Finset.mem_sdiff.mpr ⟨P.hsub_I5 hi5,fun hL=>Finset.disjoint_left.mp D.hdis hL hi⟩

theorem cut_card:Q.cut.card=2:=by
  change ((P.I\P.Lmiss)\D.O).card=2
  rw [Finset.card_sdiff_of_subset Q.hOsub,Q.M.h4,E.hO]
  simp [E.hef]

theorem solo_card:Q.solo.card=1:=by
  change (P.Lmiss\{E.l1,E.l2}).card=1
  rw [Finset.card_sdiff_of_subset (by
    intro i hi;rcases Finset.mem_insert.mp hi with rfl|hi
    · exact E.hl1
    · exact Finset.mem_singleton.mp hi ▸ E.hl2),P.hmiss3]
  simp [E.hlne]


end SevenBase627
#print axioms SevenBase627.cut_card
#print axioms SevenBase627.solo_card
end M3Low627
