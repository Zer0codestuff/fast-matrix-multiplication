import CommonStarFivePlane
import CommonTopMaskCaps
import CommonStarZ4ZeroTerminal

/-! Native A-family rank4 requires at least twelve labels after
irrelevant W projection deletion (or no eleven original V-plane
labels). Five zero-forward masks leave only twelve or thirteen
labels; the physically independent W projections give respectively
one or two deletions. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

def fiveZeroProjection (i:TriangleSlots):Vec3 K:=
  leftApply (![0,0,1]:Vec3 K) ((D.C.extend D.R).W i).transpose

noncomputable def fiveZeroProjectionSpan:Submodule K (Vec3 K):=labelSpan (K:=K) D.fiveZeroProjection D.fiveZeroSupport

theorem fiveZeroProjection_col (i:TriangleSlots):D.fiveZeroProjection i=((D.C.extend D.R).W i).col 2:=by
  classical
  funext j
  simp [fiveZeroProjection,leftApply_eq_vecMul,Matrix.vecMul,Matrix.transpose_apply,Matrix.col,dotProduct,Fin.sum_univ_succ]

theorem active_product_witness (h2:Module.finrank K D.codeVf=2):
    ∃i∈D.fwdActiveU, maskEval M3Foundation.TwoTriangle.plusStar (D.R.W i)≠0:=by
  classical
  by_contra hn
  push_neg at hn
  have hb:D.codeVf≤⊥:=by
    apply Submodule.span_le.mpr
    rintro w ⟨pq,rfl⟩
    change productWord (wordsOf (M3Foundation.TwoTriangle.forward (D.C.x 5)) D.R.U) (wordsOf M3Foundation.TwoTriangle.plusStar D.R.W) pq=0
    funext i
    by_cases hi:i∈D.fwdActiveU
    · have h0:=congrFun (hn i hi) pq.2
      change M3Foundation.TwoTriangle.ev (M3Foundation.TwoTriangle.plusStar pq.2) (D.R.W i)=0 at h0
      simp [productWord,wordsOf,h0]
    · have hz:i∈D.fwdZeroU:=by simpa [fwdActiveU] using hi
      have h0:=congrFun ((Finset.mem_filter.mp hz).2) pq.1
      change M3Foundation.TwoTriangle.ev (M3Foundation.TwoTriangle.forward (D.C.x 5) pq.1) (D.R.U i)=0 at h0
      simp [productWord,wordsOf,h0]
  have hr:=Submodule.finrank_mono hb
  rw [h2,finrank_bot] at hr
  omega

theorem fiveZeroProjection_outside_line (i:Fin 10)
    (hi:maskEval M3Foundation.TwoTriangle.plusStar (D.R.W i)≠0):
    D.fiveZeroProjection (Sum.inr i)∉K∙(![0,1,0]:Vec3 K):=by
  classical
  intro hm
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
  rw [D.fiveZeroProjection_col] at hc
  change c • (![0,1,0]:Vec3 K)=(D.R.W i).col 2 at hc
  have h0:D.R.W i 0 2=0:=by
    have hh:=congrFun hc (0:Fin 3)
    simpa [Matrix.col,Pi.smul_apply,smul_eq_mul] using hh.symm
  have h1:D.R.W i 2 2=0:=by
    have hh:=congrFun hc (2:Fin 3)
    simpa [Matrix.col,Pi.smul_apply,smul_eq_mul] using hh.symm
  apply hi
  funext j;fin_cases j <;>simp [maskEval,M3Foundation.TwoTriangle.plusStar,M3Foundation.TwoTriangle.ev_coord,h0,h1]

theorem fiveZeroProjection_old4:
    D.fiveZeroProjection (Sum.inl 4)=D.C.x 2 • (![0,1,0]:Vec3 K):=by
  classical
  rw [D.fiveZeroProjection_col]
  change (D.C.W 4).col 2=_
  funext j;fin_cases j <;>simp [Matrix.col,M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,
    M3Foundation.TwoTriangle.e1,dyad,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul]

theorem fiveZeroProjection_rank_budget (h2:Module.finrank K D.codeVf=2):
    1≤Module.finrank K D.fiveZeroProjectionSpan∧(D.C.x 2≠0→2≤Module.finrank K D.fiveZeroProjectionSpan):=by
  classical
  obtain ⟨i,hi,hstar⟩:=D.active_product_witness h2
  let v:=D.fiveZeroProjection (Sum.inr i)
  have hv:v∈D.fiveZeroProjectionSpan:=
    Submodule.subset_span ⟨⟨Sum.inr i,(oldKnownSet_inr_iff _ _ _).mpr hi⟩,rfl⟩
  have hn:v∉K∙(![0,1,0]:Vec3 K):=D.fiveZeroProjection_outside_line i hstar
  refine ⟨?_,?_⟩
  · have hv0:v≠0:=fun hv0=>hn (hv0.symm ▸ Submodule.zero_mem _)
    have hr:=Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem v _).mpr hv)
    rwa [finrank_span_singleton hv0] at hr
  · intro hx
    have h4:Sum.inl (4:Fin 11)∈D.fiveZeroSupport:=(oldKnownSet_inl_iff _ _ _).mpr (by simp [fiveZeroKnown,hx])
    have hm:D.fiveZeroProjection (Sum.inl 4)∈D.fiveZeroProjectionSpan:=Submodule.subset_span ⟨⟨_,h4⟩,rfl⟩
    rw [D.fiveZeroProjection_old4] at hm
    have he:(![0,1,0]:Vec3 K)∈D.fiveZeroProjectionSpan:=by
      have hh:=Submodule.smul_mem D.fiveZeroProjectionSpan (D.C.x 2)⁻¹ hm
      rwa [smul_smul,inv_mul_cancel₀ hx,one_smul] at hh
    have hli:LinearIndependent K (![v,![0,1,0]]:Fin 2→Vec3 K):=by
      apply linearIndependent_fin2.mpr
      refine ⟨e1_ne_vec,?_⟩
      intro c hc
      exact hn (Submodule.mem_span_singleton.mpr ⟨c,hc⟩)
    have hs:Submodule.span K (Set.range (![v,![0,1,0]]:Fin 2→Vec3 K))≤D.fiveZeroProjectionSpan:=by
      apply Submodule.span_le.mpr
      rintro x ⟨j,rfl⟩
      fin_cases j
      · exact hv
      · exact he
    have hd:=Submodule.finrank_mono hs
    rwa [finrank_span_eq_card hli,Fintype.card_fin] at hd

theorem commonStar_z5_impossible (h2:Module.finrank K D.codeVf=2) (hz:D.fwdZeroU.card=5):False:=by
  classical
  have ha:=D.fwdActive_card
  have hr:=D.fiveZeroProjection_rank_budget h2
  have hbound:D.fiveZeroSupport.card≤11+Module.finrank K D.fiveZeroProjectionSpan:=by
    have he:=oldKnownSet_card_le D.fiveZeroKnown D.fwdActiveU
    change D.fiveZeroSupport.card≤_ at he
    by_cases hx:D.C.x 2=0
    · have hrank:=hr.1
      have hk:D.fiveZeroKnown.card=7:=by simp [fiveZeroKnown,hx]
      omega
    · have hrank:=hr.2 hx
      have hk:D.fiveZeroKnown.card=8:=by simp [fiveZeroKnown,hx]
      omega
  apply plane_four_after_deletion_impossible D.exact.rotate (by decide)
    D.fiveZeroSupport (fiveZeroPlane (D.C.x 5)) D.fiveZeroPlane_supported (fiveZeroPlane_rank _) (fiveZeroPlane_row _)
  · by_cases hx:D.C.x 5=0
    · right;rw [hx];exact fiveZeroPlane_col_zero
    · left;exact fiveZeroPlane_col_full _ hx
  · exact hbound

theorem commonStar_zero_count_le_three (h2:Module.finrank K D.codeVf=2):D.fwdZeroU.card≤3:=by
  classical
  have h5:=D.U_zero_count
  by_contra hn
  by_cases h4:D.fwdZeroU.card=4
  · exact D.commonStar_z4_impossible h2 h4
  · exact D.commonStar_z5_impossible h2 (by omega)

end ExactTriangleChart
#print axioms ExactTriangleChart.fiveZeroProjection_rank_budget
#print axioms ExactTriangleChart.commonStar_z5_impossible
#print axioms ExactTriangleChart.commonStar_zero_count_le_three
end M3TwoTriangle
