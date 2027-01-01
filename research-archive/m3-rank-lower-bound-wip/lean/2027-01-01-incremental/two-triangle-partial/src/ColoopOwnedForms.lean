import ColoopOwnedSlot

/-! Opposite native four-span restrictions on the three owned
solos yield Y+c times the corresponding normalized coloop core.
All directions are those of actual native factors; the literal
normalization comes from the isolated old-station coefficient. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
namespace VColoopData
namespace BothUnitShape
variable {D:ExactTriangleChart K} {i:Fin 10} {P:D.VColoopData i} (S:P.BothUnitShape)

theorem primaryOutside_Uspan_le (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):
    labelSpan (K:=K) (D.C.extend D.R).U S.primaryOutside≤rowOnlyBank (P:=Fin 3) (K∙P.cRight)⊔K∙D.C.U 0:=by
  have he:activeSlice (D.C.extend D.R).rotate.rotate (dyad P.cLeft P.cRight)={Sum.inl 0}∪S.primaryOutside:=by
    have hh:P.B.val=dyad P.cLeft P.cRight:=P.outer
    rw [←hh];exact S.primarySupport_split hx1 hr0
  exact pure_native_four_rowspan_le D.exact.rotate.rotate P.cLeft P.cRight P.cLeft_ne P.cRight_ne
    (Sum.inl 0) S.primaryOutside S.primaryOutside_card he S.W0_not_pointbank S.U0_not_rowbank

include S in
theorem primary_U5_row_span (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):
    D.C.U5∈rowOnlyBank (P:=Fin 3) (K∙P.cRight)⊔K∙(oldMixedY:Mat3 K):=by
  have hm:((D.C.extend D.R).U (Sum.inl 5))∈labelSpan (K:=K) (D.C.extend D.R).U S.primaryOutside:=
    Submodule.subset_span ⟨⟨Sum.inl 5,by simp [primaryOutside,oldKnownSet_inl_iff]⟩,rfl⟩
  exact S.primaryOutside_Uspan_le hx1 hr0 hm

include S in
theorem primary_W10_col_span (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):
    D.C.W10∈pointBank (Q:=Fin 3) P.cLeft⊔K∙(oldMixedY:Mat3 K):=by
  have hm:((D.C.extend D.R).W (Sum.inl 10))∈labelSpan (K:=K) (D.C.extend D.R).W S.primaryOutside:=
    Submodule.subset_span ⟨⟨Sum.inl 10,by simp [primaryOutside,oldKnownSet_inl_iff]⟩,rfl⟩
  rw [←S.primaryOutside_Wspan hx1 hr0] at hm
  exact hm

namespace PrimaryTriple
variable {S} {hmax:AtomBound6 (K:=K)} (E:S.PrimaryTriple hmax)

set_option maxHeartbeats 600000 in
theorem ownedU5_form (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):
    ∃ c:K,D.C.U5=oldMixedY+c • primaryCore (D.C.x 2) (D.C.x 5) E.rho:=by
  have hrow:=S.primary_U5_row_span hx1 hr0
  have hcol:=E.second.shape.primary_W10_col_span E.second.reverseUnit E.second.firstRowUnit
  change D.C.U5∈pointBank (Q:=Fin 3) ((D.R.U i).col 2)⊔K∙(oldMixedY:Mat3 K) at hcol
  exact own_core_form D.C.U5 (D.R.U i) _ _ _ _ E.U22_ne E.coreU hcol hrow D.ownedU5_trace_one

set_option maxHeartbeats 600000 in
theorem ownedV8_form:
    ∃ c:K,D.C.V8=oldMixedY+c • primaryCore (D.C.x 4) (D.C.x 0) E.nu:=by
  have hrow:=E.second.shape.primary_U5_row_span E.second.reverseUnit E.second.firstRowUnit
  have hcol:=E.first.shape.primary_W10_col_span E.first.reverseUnit E.first.firstRowUnit
  change D.C.V8∈pointBank (Q:=Fin 3) ((D.R.V i).col 2)⊔K∙(oldMixedY:Mat3 K) at hcol
  change D.C.V8∈rowOnlyBank (P:=Fin 3) (K∙(D.R.V i).row 2)⊔K∙(oldMixedY:Mat3 K) at hrow
  exact own_core_form D.C.V8 (D.R.V i) _ _ _ _ E.V22_ne E.coreV hcol hrow (D.ownedV8_trace_one hmax)

set_option maxHeartbeats 600000 in
theorem ownedW10_form (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):
    ∃ c:K,D.C.W10=oldMixedY+c • primaryCore (D.C.x 1) (D.C.x 3) E.sigma:=by
  have hrow:=E.first.shape.primary_U5_row_span E.first.reverseUnit E.first.firstRowUnit
  have hcol:=S.primary_W10_col_span hx1 hr0
  change D.C.W10∈rowOnlyBank (P:=Fin 3) (K∙(D.R.W i).row 2)⊔K∙(oldMixedY:Mat3 K) at hrow
  exact own_core_form D.C.W10 (D.R.W i) _ _ _ _ E.W22_ne (E.coreW hx1 hr0) hcol hrow (D.ownedW10_trace_one hmax)

end PrimaryTriple
end BothUnitShape
end VColoopData
end ExactTriangleChart
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.primaryOutside_Uspan_le
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.PrimaryTriple.ownedU5_form
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.PrimaryTriple.ownedV8_form
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.PrimaryTriple.ownedW10_form
end M3TwoTriangle
