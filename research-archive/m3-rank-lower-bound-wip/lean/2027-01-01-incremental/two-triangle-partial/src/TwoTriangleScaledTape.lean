import TwoTriangleStationSets

/-! Typed assembly of the literal 11+10 normalized tape. Keep the
expensive scale/reindex definition away from the raw chart checks;
all exact equations concern the already established Scale units. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "TTape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I
local notation "STape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) TriangleSlots
namespace TriangleNormal
variable {F:StationFamilies I ns222} (N:TriangleNormal (K:=K) F) (L:TwoTriangleLabeling F)

noncomputable def slotScale (i:TriangleSlots):TermScale K:=Sum.elim (N.termScale L) (fun _=>identityScale) i
noncomputable def sU:TriangleSlots→K:=fun j=>(N.slotScale L j).u
noncomputable def sV:TriangleSlots→K:=fun j=>(N.slotScale L j).v
noncomputable def sW:TriangleSlots→K:=fun j=>(N.slotScale L j).w

theorem sU_ne (i:TriangleSlots):N.sU L i≠0:=(N.slotScale L i).uNZ
theorem sV_ne (i:TriangleSlots):N.sV L i≠0:=(N.slotScale L i).vNZ
theorem sW_ne (i:TriangleSlots):N.sW L i≠0:=(N.slotScale L i).wNZ
theorem sUnit (i:TriangleSlots):N.sU L i*N.sV L i*N.sW L i=1:=(N.slotScale L i).unit

noncomputable def scaledTape (hI21:Fintype.card I=21):STape:=
  scaleTape (N.T.reindex (L.indexEquiv hI21)) (N.sU L) (N.sV L) (N.sW L)

theorem scaledTape_exact (hI21:Fintype.card I=21):(N.scaledTape L hI21).BrentExact:=
  scaleTape_exact (N.exact.reindex (L.indexEquiv hI21)) (N.sU L) (N.sV L) (N.sW L) (N.sUnit L)

theorem scaledTape_U_known (hI21:Fintype.card I=21) (j:Fin 11) (h₀:j≠5) (h₁:j≠6):
    (N.scaledTape L hI21).U (Sum.inl j)=(N.rawChart L).U j:=by
  change (N.termScale L j).u • N.T.U (L.indexEquiv hI21 (Sum.inl j))=_
  rw [L.indexEquiv_known hI21 j]
  exact N.termScale_U L j h₀ h₁

theorem scaledTape_V_known (hI21:Fintype.card I=21) (j:Fin 11) (h₀:j≠7) (h₁:j≠8):
    (N.scaledTape L hI21).V (Sum.inl j)=(N.rawChart L).V j:=by
  change (N.termScale L j).v • N.T.V (L.indexEquiv hI21 (Sum.inl j))=_
  rw [L.indexEquiv_known hI21 j]
  exact N.termScale_V L j h₀ h₁

theorem scaledTape_W_known (hI21:Fintype.card I=21) (j:Fin 11) (h₀:j≠9) (h₁:j≠10):
    (N.scaledTape L hI21).W (Sum.inl j)=(N.rawChart L).W j:=by
  change (N.termScale L j).w • N.T.W (L.indexEquiv hI21 (Sum.inl j))=_
  rw [L.indexEquiv_known hI21 j]
  exact N.termScale_W L j h₀ h₁

end TriangleNormal
#print axioms TriangleNormal.scaledTape_exact
#print axioms TriangleNormal.scaledTape_U_known
#print axioms TriangleNormal.scaledTape_V_known
#print axioms TriangleNormal.scaledTape_W_known
end M3TwoTriangle
