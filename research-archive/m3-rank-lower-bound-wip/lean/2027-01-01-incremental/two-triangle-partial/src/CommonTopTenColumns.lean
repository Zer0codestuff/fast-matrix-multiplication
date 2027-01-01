import TriangleSupportSets
import CommonTopTenMatroid

/-! The exact four-exterior argument makes all surviving V-col1
vectors proportional to the known label10 vector e2. Label9 fixes
the corresponding shear x4 to zero. This supplies the physical
thin-seven support used by the final mirror contraction. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

theorem commonTop_ten_no_exterior_pair (hc:D.commonTopSupport.card=10) (hr:Module.finrank K D.UquotSpan=3)
    (a b:D.TopSupportType) (ha:a∈D.nonzeroExterior) (hb:b∈D.nonzeroExterior):D.VcolOnSupport a∈K∙D.VcolOnSupport b:=by
  classical
  by_contra hn
  obtain ⟨h6,hzero⟩:=dual_class_six_zero D.UquotOnSupport D.VcolOnSupport D.nonzeroExterior
    (D.commonTop_card_type hc) (D.UquotOnSupport_rank hr) (D.nonzeroExterior_card_ge_four hc)
    (fun i hi=>(Finset.mem_filter.mp hi).2) (fun i _=>D.UquotOnSupport_no_coloop hr hc i)
    (fun i hi j hj=>D.Uquot_pair_nonprop_drop hc hr i j hi hj) a b ha hb hn
  let Z:=((Finset.univ:Finset D.TopSupportType)\D.nonzeroExterior).map (slotEmbedding D.commonTopSupport)
  have hZ:Z.card=6:=by simpa [Z] using h6
  have hU:∀i∈Z,(D.C.extend D.R).U i∈pointBank (Q:=Fin 3) (![0,0,1]:Vec3 K):=by
    intro i hi
    obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hi
    rw [←topTwoRows_ker]
    exact LinearMap.mem_ker.mpr (hzero j ((Finset.mem_sdiff.mp hj).2))
  have hcap:=exact_point_capacity3 D.exact (by decide) (![0,0,1]:Vec3 K) e2_ne_vec Z hU
  omega

theorem Vcol10_eq:(D.C.V 10).col 1=(![0,0,1]:Vec3 K):=by
  classical
  funext j;fin_cases j <;>simp [Matrix.col,M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh]
theorem Vcol9_eq:(D.C.V 9).col 1=(![-D.C.x 4,0,1]:Vec3 K):=by
  classical
  funext j;fin_cases j <;>simp [Matrix.col,M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e1]

theorem commonTop_ten_col_line (hc:D.commonTopSupport.card=10) (hr:Module.finrank K D.UquotSpan=3):
    ∀i∈D.commonTopSupport,((D.C.extend D.R).V i).col 1∈K∙(![0,0,1]:Vec3 K):=by
  classical
  let b:D.TopSupportType:=⟨Sum.inl 10,(oldKnownSet_inl_iff _ _ _).mpr (by decide)⟩
  have hbc:D.VcolOnSupport b=(![0,0,1]:Vec3 K):=D.Vcol10_eq
  have hb:b∈D.nonzeroExterior:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hbc];exact e2_ne_vec⟩
  intro i hi
  let a:D.TopSupportType:=⟨i,hi⟩
  by_cases ha:a∈D.nonzeroExterior
  · have hh:=D.commonTop_ten_no_exterior_pair hc hr a b ha hb
    rw [hbc] at hh
    exact hh
  · have he:D.VcolOnSupport a=0:=by simpa [nonzeroExterior] using ha
    change D.VcolOnSupport a∈K∙(![0,0,1]:Vec3 K)
    rw [he];exact Submodule.zero_mem _

theorem commonTop_ten_shear_x4_zero (hc:D.commonTopSupport.card=10) (hr:Module.finrank K D.UquotSpan=3):D.C.x 4=0:=by
  classical
  have hm:((D.C.extend D.R).V (Sum.inl 9)).col 1∈K∙(![0,0,1]:Vec3 K):=
    D.commonTop_ten_col_line hc hr _ ((oldKnownSet_inl_iff _ _ _).mpr (by decide))
  change (D.C.V 9).col 1∈K∙(![0,0,1]:Vec3 K) at hm
  rw [D.Vcol9_eq] at hm
  obtain ⟨c,hc'⟩:=Submodule.mem_span_singleton.mp hm
  have he:=congrFun hc' (0:Fin 3)
  simpa [Pi.smul_apply] using he.symm

end ExactTriangleChart
#print axioms ExactTriangleChart.commonTop_ten_no_exterior_pair
#print axioms ExactTriangleChart.commonTop_ten_col_line
#print axioms ExactTriangleChart.commonTop_ten_shear_x4_zero
end M3TwoTriangle
