import ColoopOneZeroData
import PureNativeFourEq
import CriticalMaskSets

/-! Native dual separation on the exact support-five coloop slice.
The four outside W literals span the full native pointbank plus
old W1. This yields exactly eight literal W factors with row0 zero.
No arbitrary-plane classification is assumed in this module. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def rowPlane0:Submodule K (Vec3 K):=(dotLin (![1,0,0]:Vec3 K)).ker

theorem rowPlane0_mem (r:Vec3 K):r∈rowPlane0↔r 0=0:=by
  change dotProduct (![1,0,0]:Vec3 K) r=0↔_
  simp [dotProduct,Fin.sum_univ_succ]

theorem rowPlane0_rank:Module.finrank K (rowPlane0 (K:=K))=2:=by
  have hn:dotLin (![1,0,0]:Vec3 K)≠0:=by
    intro hz
    have he:=LinearMap.congr_fun hz (![1,0,0]:Vec3 K)
    change dotProduct (![1,0,0]:Vec3 K) ![1,0,0]=0 at he
    simp [dotProduct,Fin.sum_univ_succ] at he
  have h:=nonzeroForm_ker_finrank (dotLin (![1,0,0]:Vec3 K)) hn
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  change Module.finrank K (rowPlane0 (K:=K))+1=3 at h
  omega

namespace ExactTriangleChart
namespace VColoopData
namespace OneZeroShape
variable {D:ExactTriangleChart K} {i:Fin 10} {P:D.VColoopData i} (E:P.OneZeroShape)
def outsideFour (_E:P.OneZeroShape):Finset TriangleSlots:=oldKnownSet {6,9,10} {i}

theorem outsideFour_card:E.outsideFour.card=4:=by rw [outsideFour,oldKnownSet_card_eq];norm_num

theorem coloopSupport_split:P.coloopSupport=({Sum.inl 1}:Finset TriangleSlots)∪E.outsideFour:=by
  classical
  rw [E.support]
  ext j;rcases j with j|j <;>simp [outsideFour,oldKnownSet_inl_iff,oldKnownSet_inr_iff,or_assoc]

include E in
theorem U1_literal:D.C.U 1=dyad (![0,1,0]:Vec3 K) ![0,1,0]:=rfl

include E in
theorem W1_literal:D.C.W 1=dyad (![0,1,0]:Vec3 K) ![0,1,0]:=rfl

include E in
theorem U1_ne:D.C.U 1≠0:=by intro he;have hh:=congrFun (congrFun he (1:Fin 3)) (1:Fin 3);simpa [E.U1_literal,dyad,Matrix.vecMulVec_apply] using hh

include E in
theorem U1_rowbank_disjoint:Disjoint (rowOnlyBank (P:=Fin 3) (K∙P.cRight)) (K∙D.C.U 1):=by
  apply disjoint_iff.mpr
  apply bot_unique
  intro M hm
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm.2
  have hh:(c • D.C.U 1).row 1∈K∙P.cRight:=by rw [hc];exact hm.1 1
  obtain ⟨s,hs⟩:=Submodule.mem_span_singleton.mp hh
  have h2:=congrFun hs (2:Fin 3)
  have hs0:s=0:=(mul_eq_zero.mp (by simpa [Matrix.row,Pi.smul_apply,smul_eq_mul,Matrix.smul_apply,E.U1_literal,dyad,Matrix.vecMulVec_apply] using h2)).resolve_right E.r2
  have h1:=congrFun hs (1:Fin 3)
  have hc0:c=0:=by simpa [Matrix.row,Pi.smul_apply,smul_eq_mul,Matrix.smul_apply,E.U1_literal,dyad,Matrix.vecMulVec_apply,hs0] using h1.symm
  rw [←hc,hc0,zero_smul]
  exact Submodule.zero_mem _

include E in
theorem W1_not_pointbank:D.C.W 1∉pointBank (Q:=Fin 3) P.cLeft:=by
  intro hm
  obtain ⟨s,hs⟩:=Submodule.mem_span_singleton.mp (hm 1)
  have h2:=congrFun hs (2:Fin 3)
  have hs0:s=0:=(mul_eq_zero.mp (by simpa [Matrix.col,Pi.smul_apply,smul_eq_mul,E.W1_literal,dyad,Matrix.vecMulVec_apply] using h2)).resolve_right E.t2
  have h1:=congrFun hs (1:Fin 3)
  simp [Matrix.col,Pi.smul_apply,smul_eq_mul,E.W1_literal,dyad,Matrix.vecMulVec_apply,hs0] at h1

theorem outsideFour_span:
    pointBank (Q:=Fin 3) P.cLeft⊔K∙D.C.W 1=labelSpan (K:=K) (D.C.extend D.R).W E.outsideFour:=by
  have he:activeSlice (D.C.extend D.R).rotate.rotate (dyad P.cLeft P.cRight)={Sum.inl 1}∪E.outsideFour:=by
    have hh:P.B.val=dyad P.cLeft P.cRight:=P.outer
    rw [←hh];exact E.coloopSupport_split
  exact pure_native_four_span D.exact.rotate.rotate P.cLeft P.cRight P.cLeft_ne P.cRight_ne
    (Sum.inl 1) E.outsideFour E.outsideFour_card he E.U1_ne E.U1_rowbank_disjoint E.W1_not_pointbank

theorem outsideFour_row_zero (j:TriangleSlots) (hj:j∈E.outsideFour):((D.C.extend D.R).W j).row 0=0:=by
  classical
  let f:Mat3 K→ₗ[K]Vec3 K:={toFun:=fun M=>M.row 0,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
  have hle:pointBank (Q:=Fin 3) P.cLeft⊔K∙D.C.W 1≤f.ker:=by
    apply sup_le
    · intro M hM
      apply LinearMap.mem_ker.mpr
      funext q
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hM q)
      have he:=congrFun hc (0:Fin 3)
      simpa [f,Matrix.row,Matrix.col,Pi.smul_apply,smul_eq_mul,E.t0] using he.symm
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      apply LinearMap.mem_ker.mpr
      funext q;fin_cases q <;>simp [f,Matrix.row,E.W1_literal,dyad,Matrix.vecMulVec_apply]
  rw [E.outsideFour_span] at hle
  exact LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩))

end OneZeroShape
end VColoopData
end ExactTriangleChart
#print axioms rowPlane0_rank
#print axioms ExactTriangleChart.VColoopData.OneZeroShape.outsideFour_span
#print axioms ExactTriangleChart.VColoopData.OneZeroShape.outsideFour_row_zero
end M3TwoTriangle
