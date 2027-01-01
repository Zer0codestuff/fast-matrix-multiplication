import TwoTriangleBankSeven

/-! Known and residual labels are disjoint by their exact sum index.
This small independent support-set module avoids tying native
projection arguments to the uncompiled Gale group geometry. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation
open scoped BigOperators

def oldKnownSet (G:Finset (Fin 11)) (J:Finset (Fin 10)):Finset TriangleSlots:=
  G.image Sum.inl ∪ J.image Sum.inr

theorem oldKnownSet_card_le (G:Finset (Fin 11)) (J:Finset (Fin 10)):
    (oldKnownSet G J).card≤G.card+J.card:=by
  have h:=Finset.card_union_le (G.image (Sum.inl:Fin 11→TriangleSlots)) (J.image (Sum.inr:Fin 10→TriangleSlots))
  have hG:=Finset.card_image_le (s:=G) (f:=(Sum.inl:Fin 11→TriangleSlots))
  have hJ:=Finset.card_image_le (s:=J) (f:=(Sum.inr:Fin 10→TriangleSlots))
  change (oldKnownSet G J).card≤_ at h
  omega

theorem oldKnownSet_inl_iff (G:Finset (Fin 11)) (J:Finset (Fin 10)) (i:Fin 11):
    Sum.inl i∈oldKnownSet G J↔i∈G:=by simp [oldKnownSet]
theorem oldKnownSet_inr_iff (G:Finset (Fin 11)) (J:Finset (Fin 10)) (i:Fin 10):
    Sum.inr i∈oldKnownSet G J↔i∈J:=by simp [oldKnownSet]

#print axioms oldKnownSet_card_le
#print axioms oldKnownSet_inl_iff
#print axioms oldKnownSet_inr_iff
end M3TwoTriangle
