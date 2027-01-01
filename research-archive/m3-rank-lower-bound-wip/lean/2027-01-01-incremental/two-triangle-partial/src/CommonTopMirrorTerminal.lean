import TriangleSupportSets
import CommonTopMirrorSupport

/-! Final mirror proof of the ten-label common-top branch. Its
literal native support has size at least eight: when x0=0 the
thin capacity saturates exactly thirteen; otherwise old W0,W5
supply two independent quotient directions. Exact 8/9 surplus
then forces six first pointbank labels, contradiction. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def mirrorRows:Mat3 K→ₗ[K](Fin 6→K) where
  toFun M:=![M 0 0,M 0 1,M 0 2,M 2 0,M 2 1,M 2 2]
  map_add' A B:=by funext j;fin_cases j <;>rfl
  map_smul' c A:=by funext j;fin_cases j <;>rfl

theorem mirrorRows_ker:(mirrorRows (K:=K)).ker=pointBank (Q:=Fin 3) (![0,1,0]:Vec3 K):=by
  classical
  apply le_antisymm
  · intro M hm q
    have hz:=LinearMap.mem_ker.mp hm
    refine Submodule.mem_span_singleton.mpr ⟨M 1 q,?_⟩
    funext p
    fin_cases p
    · fin_cases q <;> first | simpa [mirrorRows,Matrix.col,Pi.smul_apply] using (congrFun hz (0:Fin 6)).symm | simpa [mirrorRows,Matrix.col,Pi.smul_apply] using (congrFun hz (1:Fin 6)).symm | simpa [mirrorRows,Matrix.col,Pi.smul_apply] using (congrFun hz (2:Fin 6)).symm
    · simp [Matrix.col,Pi.smul_apply]
    · fin_cases q <;> first | simpa [mirrorRows,Matrix.col,Pi.smul_apply] using (congrFun hz (3:Fin 6)).symm | simpa [mirrorRows,Matrix.col,Pi.smul_apply] using (congrFun hz (4:Fin 6)).symm | simpa [mirrorRows,Matrix.col,Pi.smul_apply] using (congrFun hz (5:Fin 6)).symm
  · intro M hm
    apply LinearMap.mem_ker.mpr
    have hrow (q:Fin 3):M 0 q=0∧M 2 q=0:=by
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hm q)
      exact ⟨by simpa [Matrix.col,Pi.smul_apply] using (congrFun hc (0:Fin 3)).symm,
        by simpa [Matrix.col,Pi.smul_apply] using (congrFun hc (2:Fin 3)).symm⟩
    funext i;fin_cases i
    · exact (hrow 0).1
    · exact (hrow 1).1
    · exact (hrow 2).1
    · exact (hrow 0).2
    · exact (hrow 1).2
    · exact (hrow 2).2

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

noncomputable def mirrorUquot:Submodule K (Fin 6→K):=
  labelSpan (K:=K) (fun i=>mirrorRows ((D.C.extend D.R).W i)) D.mirrorSupport

theorem mirror_old0_mem:Sum.inl (0:Fin 11)∈D.mirrorSupport:=by
  classical
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro hi
  have he: (D.C.V 0).col 1∈K∙(![0,0,1]:Vec3 K):=(Finset.mem_filter.mp hi).2
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp he
  have hh:=congrFun hc (0:Fin 3)
  have hn:(0:K)=1:=by simpa [Matrix.col,Pi.smul_apply,M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.hh] using hh
  exact zero_ne_one hn

theorem mirror_old5_mem (hx:D.C.x 0≠0):Sum.inl (5:Fin 11)∈D.mirrorSupport:=by
  classical
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro hi
  have he: (D.C.V 5).col 1∈K∙(![0,0,1]:Vec3 K):=(Finset.mem_filter.mp hi).2
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp he
  have hh:=congrFun hc (0:Fin 3)
  have hn:D.C.x 0=0:=by simpa [Matrix.col,Pi.smul_apply,M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0] using hh.symm
  exact hx hn

theorem mirror_old_quot_indep:LinearIndependent K
    (![mirrorRows (D.C.W 0),mirrorRows (D.C.W 5)]:Fin 2→Fin 6→K):=by
  classical
  apply linearIndependent_fin2.mpr
  refine ⟨?_,?_⟩
  · intro hn
    have he:=congrFun hn (3:Fin 6)
    simpa [mirrorRows,M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.vecMulVec_apply] using he
  · intro c hc
    have he:=congrFun hc (0:Fin 6)
    simpa [mirrorRows,Pi.smul_apply,M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,Matrix.vecMulVec_apply] using he

theorem mirror_quot_rank_ge_two (hx:D.C.x 0≠0):2≤Module.finrank K D.mirrorUquot:=by
  classical
  have hle:Submodule.span K (Set.range (![mirrorRows (D.C.W 0),mirrorRows (D.C.W 5)]:Fin 2→Fin 6→K))≤D.mirrorUquot:=by
    apply Submodule.span_le.mpr
    rintro z ⟨i,rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨⟨Sum.inl 0,D.mirror_old0_mem⟩,rfl⟩
    · exact Submodule.subset_span ⟨⟨Sum.inl 5,D.mirror_old5_mem hx⟩,rfl⟩
  have hr:=Submodule.finrank_mono hle
  rw [finrank_span_eq_card D.mirror_old_quot_indep,Fintype.card_fin] at hr
  exact hr

theorem mirror_card_ge_eight (hc:D.commonTopSupport.card=10) (hr:Module.finrank K D.UquotSpan=3):8≤D.mirrorSupport.card:=by
  classical
  by_cases hx:D.C.x 0=0
  · rw [D.mirror_card_eq_eight hc hr hx]
  · have hq:=D.mirror_quot_rank_ge_two hx
    have hmin:=general_commonCol_min D.exact.rotate.rotate D.mirrorSupport (![0,1,0]:Vec3 K) e1_ne_vec rowPlane2 rowPlane2_rank
      D.mirror_native_supported mirrorRows mirrorRows_ker
    change Module.finrank K D.mirrorUquot+6≤D.mirrorSupport.card at hmin
    omega

def mirrorOldPair:Finset TriangleSlots:={Sum.inl 3,Sum.inl 8}

theorem mirrorOldPair_disjoint (hc:D.commonTopSupport.card=10) (hr:Module.finrank K D.UquotSpan=3):
    Disjoint D.mirrorSupport mirrorOldPair:=by
  classical
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have hnot:i∉D.thinVSet:=(Finset.mem_sdiff.mp hi).2
  have he:i=Sum.inl 3∨i=Sum.inl 8:=by simpa [mirrorOldPair] using hj
  rcases he with rfl|rfl
  · exact hnot D.thinVSet_old3
  · exact hnot (D.thinVSet_contains_commonTop hc hr ((oldKnownSet_inl_iff _ _ _).mpr (by decide)))

theorem mirrorOldPair_mem (i:TriangleSlots) (hi:i∈mirrorOldPair):
    (D.C.extend D.R).rotate.rotate.V i∈rowOnlyBank (P:=Fin 3) rowPlane2:=by
  classical
  have he:i=Sum.inl 3∨i=Sum.inl 8:=by simpa [mirrorOldPair] using hi
  rcases he with rfl|rfl
  · intro j;apply (rowPlane2_mem _).mpr
    change D.C.U 3 j 2=0
    fin_cases j <;>simp [M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.hh]
  · intro j;apply (rowPlane2_mem _).mpr
    change D.C.U 8 j 2=0
    fin_cases j <;>simp [M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh]

theorem commonTop_ten_impossible (hc:D.commonTopSupport.card=10) (hr:Module.finrank K D.UquotSpan=3):False:=by
  classical
  have h8:=D.mirror_card_ge_eight hc hr
  have h9:=D.mirror_card_le hc hr
  have he:=general_commonCol_exact_rank D.exact.rotate.rotate (by decide) D.mirrorSupport h8 h9 (![0,1,0]:Vec3 K) e1_ne_vec rowPlane2 rowPlane2_rank
    D.mirror_native_supported mirrorRows mirrorRows_ker
  exact zero_surplus_common_column_general D.exact.rotate.rotate (by decide) D.mirrorSupport mirrorOldPair (by decide)
    (D.mirrorOldPair_disjoint hc hr) (![0,1,0]:Vec3 K) e1_ne_vec mirrorRows mirrorRows_ker rowPlane2 rowPlane2_rank D.mirrorOldPair_mem D.mirror_native_supported he

theorem common_top_product_impossible (p:Fin 2→K) (h:∀i∈D.plusActiveW,maskEval (M3Foundation.TwoTriangle.forward (D.C.x 5)) (D.R.U i)∈K∙p)
    (hn:∃i∈D.plusActiveW,maskEval (M3Foundation.TwoTriangle.forward (D.C.x 5)) (D.R.U i)≠0):False:=by
  classical
  rcases D.commonTop_ratio_size p h hn with h9|h10
  · exact D.common_top_nine_impossible p h hn h9
  · exact D.commonTop_ten_impossible h10 (D.commonTop_ratio_rank p h hn)

end ExactTriangleChart
#print axioms ExactTriangleChart.commonTop_ten_impossible
#print axioms ExactTriangleChart.common_top_product_impossible
end M3TwoTriangle
