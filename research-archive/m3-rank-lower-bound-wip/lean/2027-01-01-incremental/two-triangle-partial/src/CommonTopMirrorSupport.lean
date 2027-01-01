import TriangleSupportSets
import GeneralPointProjectionExact
import CriticalMaskSets

/-! Exact thin-seven support and complementary native B family in
the common-top ten-label case. All labels with V-col1 in the e2
line are annihilated by B=e1⊗(ann e2). Thus the mirror support is
the literal complement, with size 8 or 9. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

noncomputable def thinVSet:Finset TriangleSlots:=by
  classical
  exact Finset.univ.filter fun i=>((D.C.extend D.R).V i).col 1∈K∙(![0,0,1]:Vec3 K)
noncomputable def mirrorSupport:Finset TriangleSlots:=Finset.univ\D.thinVSet

theorem thinVSet_cap:D.thinVSet.card≤13:=by
  classical
  apply exact_thin_row_capacity D.exact.reverse.rotate.rotate (by decide) (![0,1,0]:Vec3 K) (![0,0,1]:Vec3 K) e1_ne_vec e2_ne_vec
  intro i hi
  have he: wRow (D.C.extend D.R).reverse.rotate.rotate (![0,1,0]:Vec3 K) i=((D.C.extend D.R).V i).col 1:=by
    funext j;simp [wRow,Matrix.vecMul,Matrix.transpose_apply,Matrix.col,dotProduct,Fin.sum_univ_succ,MatrixTape.reverse,MatrixTape.rotate]
  rw [he]
  exact (Finset.mem_filter.mp hi).2

theorem thinVSet_contains_commonTop (hc:D.commonTopSupport.card=10) (hr:Module.finrank K D.UquotSpan=3):
    D.commonTopSupport⊆D.thinVSet:=by
  classical
  intro i hi;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.commonTop_ten_col_line hc hr i hi⟩

theorem thinVSet_old3:Sum.inl (3:Fin 11)∈D.thinVSet:=by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  change (D.C.V 3).col 1∈_
  have he:(D.C.V 3).col 1=0:=by funext j;fin_cases j <;>simp [Matrix.col,M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e1]
  rw [he];exact Submodule.zero_mem _

theorem thinVSet_old6:Sum.inl (6:Fin 11)∈D.thinVSet:=by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  change (D.C.V 6).col 1∈_
  have he:(D.C.V 6).col 1=0:=by funext j;fin_cases j <;>simp [Matrix.col,M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2]
  rw [he];exact Submodule.zero_mem _

theorem thinVSet_old5 (hx:D.C.x 0=0):Sum.inl (5:Fin 11)∈D.thinVSet:=by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  change (D.C.V 5).col 1∈_
  have he:(D.C.V 5).col 1=0:=by funext j;fin_cases j <;>simp [Matrix.col,M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,hx]
  rw [he];exact Submodule.zero_mem _

theorem thinVSet_mass (hc:D.commonTopSupport.card=10) (hr:Module.finrank K D.UquotSpan=3):
    12≤D.thinVSet.card:=by
  classical
  let L:Finset TriangleSlots:={Sum.inl 3,Sum.inl 6}
  have hL:L⊆D.thinVSet:=by
    intro i hi;have he:i=Sum.inl 3∨i=Sum.inl 6:=by simpa [L] using hi
    rcases he with rfl|rfl
    · exact D.thinVSet_old3
    · exact D.thinVSet_old6
  have hd:Disjoint D.commonTopSupport L:=D.oldVPlanePair_disjoint
  have hsub:D.commonTopSupport∪L⊆D.thinVSet:=Finset.union_subset (D.thinVSet_contains_commonTop hc hr) hL
  have hmass:=Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd,hc] at hmass
  have h2:L.card=2:=by decide
  omega

theorem thinVSet_mass_strong (hc:D.commonTopSupport.card=10) (hr:Module.finrank K D.UquotSpan=3) (hx:D.C.x 0=0):
    13≤D.thinVSet.card:=by
  classical
  let L:Finset TriangleSlots:={Sum.inl 3,Sum.inl 5,Sum.inl 6}
  have hL:L⊆D.thinVSet:=by
    intro i hi;have he:i=Sum.inl 3∨i=Sum.inl 5∨i=Sum.inl 6:=by simpa [L] using hi
    rcases he with rfl|rfl|rfl
    · exact D.thinVSet_old3
    · exact D.thinVSet_old5 hx
    · exact D.thinVSet_old6
  have hd:Disjoint D.commonTopSupport L:=by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have he:i=Sum.inl 3∨i=Sum.inl 5∨i=Sum.inl 6:=by simpa [L] using hj
    rcases he with rfl|rfl|rfl
    · exact (by decide : (3:Fin 11)∉({8,9,10}:Finset (Fin 11))) ((oldKnownSet_inl_iff _ _ _).mp hi)
    · exact (by decide : (5:Fin 11)∉({8,9,10}:Finset (Fin 11))) ((oldKnownSet_inl_iff _ _ _).mp hi)
    · exact (by decide : (6:Fin 11)∉({8,9,10}:Finset (Fin 11))) ((oldKnownSet_inl_iff _ _ _).mp hi)
  have hsub:D.commonTopSupport∪L⊆D.thinVSet:=Finset.union_subset (D.thinVSet_contains_commonTop hc hr) hL
  have hmass:=Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd,hc] at hmass
  have h2:L.card=3:=by decide
  omega

theorem mirror_card_le (hc:D.commonTopSupport.card=10) (hr:Module.finrank K D.UquotSpan=3):D.mirrorSupport.card≤9:=by
  classical
  have h:=D.thinVSet_mass hc hr
  rw [mirrorSupport,Finset.card_sdiff,Finset.inter_univ,Finset.card_univ]
  norm_num [TriangleSlots]
  omega

theorem mirror_card_eq_eight (hc:D.commonTopSupport.card=10) (hr:Module.finrank K D.UquotSpan=3) (hx:D.C.x 0=0):D.mirrorSupport.card=8:=by
  classical
  have h:=D.thinVSet_mass_strong hc hr hx
  have hcap:=D.thinVSet_cap
  have he:D.thinVSet.card=13:=by omega
  rw [mirrorSupport,Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,he]
  decide

theorem mirror_native_supported:
    supported (D.C.extend D.R).rotate.rotate D.mirrorSupport (commonColSlice (![0,1,0]:Vec3 K) rowPlane2):=by
  classical
  intro B hB i hi
  obtain ⟨r,hr,rfl⟩:=hB
  have hz:((D.C.extend D.R).V i).col 1∈K∙(![0,0,1]:Vec3 K):=(Finset.mem_filter.mp (by simpa [mirrorSupport] using hi : i∈D.thinVSet)).2
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hz
  have hb:(D.C.extend D.R).beta (dyad (![0,1,0]:Vec3 K) r) i=dotProduct r (((D.C.extend D.R).V i).col 1):=by
    simp [dyad,MatrixTape.beta,MatrixTape.gamma,MatrixTape.rotate,Matrix.vecMulVec_apply,dotProduct,Matrix.col,Fin.sum_univ_succ]
  change (D.C.extend D.R).beta (dyad (![0,1,0]:Vec3 K) r) i=0
  rw [hb,←hc,dotProduct_smul,dotProduct_comm r (![0,0,1]:Vec3 K),e2_dot,(rowPlane2_mem r).mp hr,smul_zero]

end ExactTriangleChart
#print axioms ExactTriangleChart.thinVSet_cap
#print axioms ExactTriangleChart.mirror_card_eq_eight
#print axioms ExactTriangleChart.mirror_native_supported
end M3TwoTriangle
