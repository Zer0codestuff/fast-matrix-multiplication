import TwoTriangleSupportTransport

/-! Exact finite support sets on the raw chart's index type. The
combinatorial station memberships are computed only on Fin11 and
Fin2; every unknown index is proved outside them. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native
variable {I:Type*} [Fintype I] [DecidableEq I]

abbrev TriangleSlots := Fin 11 ⊕ Fin 10
def stationSet (g:Fin 3→Fin 11):Finset TriangleSlots:=
  Finset.univ.image (fun i=>Sum.inl (g i))

theorem stationSet_inr (g:Fin 3→Fin 11) (i:Fin 10):
    Sum.inr i∉stationSet g:=by
  simp [stationSet]

theorem A_set_labels:∀j:Fin 2,∀l:Fin 11,
    Sum.inl l∈stationSet (Aidx j)↔labAt (labelTwoTriangle l) 0=j:=by decide
theorem B_set_labels:∀j:Fin 2,∀l:Fin 11,
    Sum.inl l∈stationSet (Bidx j)↔labAt (labelTwoTriangle l) 1=j:=by decide
theorem C_set_labels:∀j:Fin 2,∀l:Fin 11,
    Sum.inl l∈stationSet (Cidx j)↔labAt (labelTwoTriangle l) 2=j:=by decide

theorem assigned_of_support_mem (F:StationFamilies I ns222) (b j:Nat)
    (hb:b<3) (hj:j<ns222.size b) (i:I) (hi:i∈F.supports b j):
    assigned ns222 (F.label i)=true:=by
  have hs:∀a<3,ns222.size a≤5:=by
    intro a ha;have hh:a=0∨a=1∨a=2:=by omega
    rcases hh with rfl|rfl|rfl <;>decide
  have he:labAt (F.label i) b=j:=(F.label_mem hs b j i hb hj).mpr hi
  have hlt:labAt (F.label i) b<ns222.size b:=he.symm ▸ hj
  have hh:has ns222 b (F.label i)=true:=decide_eq_true hlt
  have hb':b=0∨b=1∨b=2:=by omega
  rcases hb' with rfl|rfl|rfl <;>simp [assigned,hh]

namespace TwoTriangleLabeling
variable {F:StationFamilies I ns222} (L:TwoTriangleLabeling F)

theorem index_station_mem (hI:Fintype.card I=21) (b:Nat) (hb:b<3) (j:Fin 2)
    (hj:j.val<ns222.size b) (g:Fin 3→Fin 11)
    (hg:∀l:Fin 11,Sum.inl l∈stationSet g↔labAt (labelTwoTriangle l) b=j)
    (x:TriangleSlots):L.indexEquiv hI x∈F.supports b j↔x∈stationSet g:=by
  classical
  rcases x with l|k
  · rw [L.indexEquiv_known hI l,L.designated_mem l b j hb hj,hg]
  · have hnot:L.indexEquiv hI (Sum.inr k)∉F.supports b j:=by
      intro hi
      have ha:=assigned_of_support_mem F b j hb hj _ hi
      rw [L.indexEquiv_unknown hI k] at ha
      contradiction
    simp [hnot,stationSet_inr]

theorem A_index_mem (hI:Fintype.card I=21) (j:Fin 2) (x:TriangleSlots):
    L.indexEquiv hI x∈F.supports 0 j↔x∈stationSet (Aidx j):=
  L.index_station_mem hI 0 (by decide) j j.isLt _ (A_set_labels j) x
theorem B_index_mem (hI:Fintype.card I=21) (j:Fin 2) (x:TriangleSlots):
    L.indexEquiv hI x∈F.supports 1 j↔x∈stationSet (Bidx j):=
  L.index_station_mem hI 1 (by decide) j j.isLt _ (B_set_labels j) x
theorem C_index_mem (hI:Fintype.card I=21) (j:Fin 2) (x:TriangleSlots):
    L.indexEquiv hI x∈F.supports 2 j↔x∈stationSet (Cidx j):=
  L.index_station_mem hI 2 (by decide) j j.isLt _ (C_set_labels j) x

theorem stationSet_map_eq (hI:Fintype.card I=21) (G:Finset I) (H:Finset TriangleSlots)
    (hH:∀x,L.indexEquiv hI x∈G↔x∈H):
    H.map (L.indexEquiv hI).toEmbedding=G:=by
  classical
  ext i
  obtain ⟨j,rfl⟩:=(L.indexEquiv hI).surjective i
  rw [Finset.mem_map]
  constructor
  · rintro ⟨k,hk,hkj⟩
    have he:k=j:=(L.indexEquiv hI).injective hkj
    subst k;exact (hH j).mpr hk
  · intro hj;exact ⟨j,(hH j).mp hj,rfl⟩

end TwoTriangleLabeling
end M3TwoTriangle
