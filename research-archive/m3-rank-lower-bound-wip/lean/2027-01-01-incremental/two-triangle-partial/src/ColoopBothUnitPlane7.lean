import ColoopBothUnitShape
import PureNativeFourEq

/-! Primary both-unit inactive coloop produces a literal saturated
seven-label W plane at the old C0 row. This is the exact native
input to the old-station dual selector, independently of any
rank-three product assumptions. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
namespace VColoopData
namespace BothUnitShape
variable {D:ExactTriangleChart K} {i:Fin 10} {P:D.VColoopData i} (S:P.BothUnitShape)

def primaryOutside (_S:P.BothUnitShape):Finset TriangleSlots:=oldKnownSet {5,6,10} {i}
def primaryPlane (_S:P.BothUnitShape):Finset TriangleSlots:=oldKnownSet {0,3,5,6,8,10} {i}

theorem primaryOutside_card:S.primaryOutside.card=4:=by rw [primaryOutside,oldKnownSet_card_eq];norm_num

theorem primaryPlane_card:S.primaryPlane.card=7:=by rw [primaryPlane,oldKnownSet_card_eq];norm_num

theorem primarySupport_split (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):
    P.coloopSupport=({Sum.inl 0}:Finset TriangleSlots)∪S.primaryOutside:=by
  classical
  rw [S.primary_support hx1 hr0]
  ext j;rcases j with j|j <;>simp [primaryOutside,oldKnownSet_inl_iff,oldKnownSet_inr_iff,or_assoc]

include S in
theorem U0_literal:D.C.U 0=dyad (![1,0,0]:Vec3 K) ![1,1,0]:=rfl
include S in
theorem W0_literal:D.C.W 0=dyad (![1,0,0]:Vec3 K) ![1,1,0]:=rfl

include S in
theorem U0_ne:D.C.U 0≠0:=by
  intro he
  have hh:=congrFun (congrFun he (0:Fin 3)) (0:Fin 3)
  simpa [S.U0_literal,dyad,Matrix.vecMulVec_apply] using hh

include S in
theorem U0_not_rowbank:D.C.U 0∉rowOnlyBank (P:=Fin 3) (K∙P.cRight):=by
  intro hm
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hm 0)
  have he:=congrFun hc (2:Fin 3)
  have hc0:c=0:=(mul_eq_zero.mp (by simpa [Matrix.transpose_apply,Matrix.col,Pi.smul_apply,smul_eq_mul,S.U0_literal,dyad,Matrix.vecMulVec_apply] using he)).resolve_right S.r2
  have hh:=congrFun hc (0:Fin 3)
  simp [Matrix.transpose_apply,Matrix.col,Pi.smul_apply,smul_eq_mul,S.U0_literal,dyad,Matrix.vecMulVec_apply,hc0] at hh

include S in
theorem W0_not_pointbank:D.C.W 0∉pointBank (Q:=Fin 3) P.cLeft:=by
  intro hm
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hm 0)
  have he:=congrFun hc (2:Fin 3)
  have hc0:c=0:=(mul_eq_zero.mp (by simpa [Matrix.col,Pi.smul_apply,smul_eq_mul,S.W0_literal,dyad,Matrix.vecMulVec_apply] using he)).resolve_right S.t2
  have hh:=congrFun hc (0:Fin 3)
  simp [Matrix.col,Pi.smul_apply,smul_eq_mul,S.W0_literal,dyad,Matrix.vecMulVec_apply,hc0] at hh

theorem primaryOutside_Wspan (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):
    pointBank (Q:=Fin 3) P.cLeft⊔K∙D.C.W 0=labelSpan (K:=K) (D.C.extend D.R).W S.primaryOutside:=by
  have he:activeSlice (D.C.extend D.R).rotate.rotate (dyad P.cLeft P.cRight)={Sum.inl 0}∪S.primaryOutside:=by
    have hh:P.B.val=dyad P.cLeft P.cRight:=P.outer
    rw [←hh];exact S.primarySupport_split hx1 hr0
  exact pure_native_four_span D.exact.rotate.rotate P.cLeft P.cRight P.cLeft_ne P.cRight_ne
    (Sum.inl 0) S.primaryOutside S.primaryOutside_card he S.U0_ne (Submodule.disjoint_span_singleton_of_notMem S.U0_not_rowbank) S.W0_not_pointbank

theorem primaryOutside_Wrow1_zero (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0)
    (j:TriangleSlots) (hj:j∈S.primaryOutside):((D.C.extend D.R).W j).row 1=0:=by
  classical
  let f:Mat3 K→ₗ[K]Vec3 K:={toFun:=fun M=>M.row 1,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
  have ht1:=S.primary_t1_zero hr0
  have hle:pointBank (Q:=Fin 3) P.cLeft⊔K∙D.C.W 0≤f.ker:=by
    apply sup_le
    · intro M hM
      apply LinearMap.mem_ker.mpr
      funext q
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hM q)
      have hh:=congrFun hc (1:Fin 3)
      simpa [f,Matrix.row,Matrix.col,Pi.smul_apply,smul_eq_mul,ht1] using hh.symm
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      apply LinearMap.mem_ker.mpr
      funext q;fin_cases q <;>simp [f,Matrix.row,S.W0_literal,dyad,Matrix.vecMulVec_apply]
  rw [S.primaryOutside_Wspan hx1 hr0] at hle
  exact LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩))

theorem primaryPlane_row_zero (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0)
    (j:TriangleSlots) (hj:j∈S.primaryPlane):((D.C.extend D.R).W j).row 1=0:=by
  classical
  rcases j with j|j
  · have hk:j∈({0,3,5,6,8,10}:Finset (Fin 11)):=(oldKnownSet_inl_iff _ _ _).mp hj
    by_cases h4:j∈({5,6,10}:Finset (Fin 11))
    · exact S.primaryOutside_Wrow1_zero hx1 hr0 _ ((oldKnownSet_inl_iff _ _ _).mpr h4)
    · have hsmall:j∈({0,3,8}:Finset (Fin 11)):=
        ((by decide : ({0,3,5,6,8,10}:Finset (Fin 11)) \ {5,6,10}⊆{0,3,8}) (Finset.mem_sdiff.mpr ⟨hk,h4⟩))
      simp only [Finset.mem_insert,Finset.mem_singleton] at hsmall
      rcases hsmall with rfl|rfl|rfl
      all_goals funext q;fin_cases q <;>simp [Matrix.row,M3Foundation.TwoTriangle.Chart.extend,M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,M3Foundation.TwoTriangle.e0,
        M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.vecMulVec_apply]
  · exact S.primaryOutside_Wrow1_zero hx1 hr0 _ ((oldKnownSet_inr_iff _ _ _).mpr ((oldKnownSet_inr_iff _ _ _).mp hj))

theorem primaryPlane_wrow (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0)
    (j:TriangleSlots) (hj:j∈S.primaryPlane):wRow (D.C.extend D.R) (triRowStd 1) j=0:=by
  have he:wRow (D.C.extend D.R) (triRowStd 1) j=((D.C.extend D.R).W j).row 1:=by
    funext q;simp [wRow,Matrix.vecMul,dotProduct,Matrix.row,triRowStd,Fin.sum_univ_succ]
  rw [he];exact S.primaryPlane_row_zero hx1 hr0 j hj

theorem primaryPlane_outside_nonzero (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0)
    (j:TriangleSlots) (hj:j∉S.primaryPlane):wRow (D.C.extend D.R) (triRowStd 1) j≠0:=by
  classical
  intro hz
  let G:=insert j S.primaryPlane
  have h8:G.card=8:=by rw [show G=insert j S.primaryPlane from rfl,Finset.card_insert_of_notMem hj,S.primaryPlane_card] <;>decide
  have hG:∀k∈G,wRow (D.C.extend D.R) (triRowStd 1) k=0:=by
    intro k hk;rcases Finset.mem_insert.mp hk with rfl|hk
    · exact hz
    · exact S.primaryPlane_wrow hx1 hr0 k hk
  have hs0:(activeSlice (D.C.extend D.R) (dyad (triColStd 1) (triRowStd 1))).card=3:=by
    change (activeSlice (D.C.extend D.R) (normalC 0)).card=3
    rw [D.C_support 0];decide
  have hs1:(activeSlice (D.C.extend D.R) (dyad (triColStd 0) (triRowStd 0))).card=3:=by
    change (activeSlice (D.C.extend D.R) (normalC 1)).card=3
    rw [D.C_support 1];decide
  have hdis:Disjoint (activeSlice (D.C.extend D.R) (dyad (triColStd 1) (triRowStd 1)))
      (activeSlice (D.C.extend D.R) (dyad (triColStd 0) (triRowStd 0))):=by
    change Disjoint (activeSlice (D.C.extend D.R) (normalC 0)) (activeSlice (D.C.extend D.R) (normalC 1))
    rw [D.C_support 0,D.C_support 1];decide
  have hinc:=exact_saturated_plane8_no_cross D.exact (by decide) (triColStd 1) (triColStd 0) (triRowStd 1) (triRowStd 0)
    (triCol_ne 1) (triCol_ne 0) (triRow_ne 1) (triRow_ne 0) hs0 hs1 hdis G h8 hG
  have h4:Sum.inl (4:Fin 11)∈activeSlice (D.C.extend D.R) (normalC 1):=by rw [D.C_support 1];decide
  have hh:=congrFun (hG _ (hinc h4)) (0:Fin 3)
  simp [wRow,triRowStd,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,M3Foundation.TwoTriangle.Chart.extend,
    M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,M3Foundation.TwoTriangle.e1,dyad,Matrix.vecMulVec_apply] at hh

end BothUnitShape
end VColoopData
end ExactTriangleChart
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.primaryOutside_Wspan
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.primaryPlane_outside_nonzero
end M3TwoTriangle
