import CommonStarOverlapTen

/-! The mixed third C slice has the unique old overlap 9.
The four pure U factors form an actual independent basis of
the full e2 pointbank plus e1⊗e2*. This is the exact geometry
consumed by the next native B-slice sandwich argument. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def M9:Mat3 K:=dyad (![0,1,0]:Vec3 K) (![0,0,1]:Vec3 K)

def pureNineSpace:Submodule K (Mat3 K):=pointBank (Q:=Fin 3) (![0,0,1]:Vec3 K)⊔K∙(M9:Mat3 K)

theorem pureNine_form (M:Mat3 K) (hM:M∈pureNineSpace):
    ∃r:Vec3 K,∃c:K,M=dyad (![0,0,1]:Vec3 K) r+c • (M9:Mat3 K):=by
  classical
  obtain ⟨A,hA,B,hB,hAB⟩:=Submodule.mem_sup.mp hM
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hB
  have he:A=dyad (![0,0,1]:Vec3 K) (A.row 2):=by
    ext i j
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp (hA j)
    have ht2:t=A 2 j:=by
      have hh:=congrFun ht (2:Fin 3)
      simpa [Matrix.col,Pi.smul_apply,smul_eq_mul] using hh
    rw [ht2] at ht
    have hh:=congrFun ht i
    simpa [Matrix.col,Matrix.row,Pi.smul_apply,smul_eq_mul,dyad,Matrix.vecMulVec_apply,mul_comm] using hh.symm
  refine ⟨A.row 2,c,?_⟩
  exact hAB.symm.trans (congrArg₂ (·+·) he hc.symm)

theorem pureNineSpace_dim:Module.finrank K (pureNineSpace (K:=K))=4:=by
  have hn:(M9:Mat3 K)∉pointBank (Q:=Fin 3) (![0,0,1]:Vec3 K):=by
    intro hm
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hm 2)
    have he:=congrFun hc (1:Fin 3)
    simp [M9,Matrix.col,Pi.smul_apply,smul_eq_mul,dyad,Matrix.vecMulVec_apply] at he
  have hM:(M9:Mat3 K)≠0:=fun he=>hn (he.symm ▸ Submodule.zero_mem _)
  have hd:=Submodule.disjoint_span_singleton_of_notMem hn
  have h:=Submodule.finrank_sup_add_finrank_inf_eq (pointBank (Q:=Fin 3) (![0,0,1]:Vec3 K)) (K∙(M9:Mat3 K))
  rw [disjoint_iff.mp hd,finrank_bot,add_zero,pointBank_finrank _ e2_ne_vec,Fintype.card_fin,finrank_span_singleton hM] at h
  exact h

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

theorem U9_M9:D.C.U 9=(M9:Mat3 K):=by
  classical
  ext i j;fin_cases i <;>fin_cases j <;>simp [M9,M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,
    M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,dyad,Matrix.vecMulVec_apply]

theorem thirdMixed_is_nine (l:Vec2 K) (hc:l 0≠0) (hd:l 1≠0) (h3:(D.starOut l).card=3)
    (hsub:D.starOut l⊆D.fwdZeroU):
    D.thirdMixed l={Sum.inl (9:Fin 11)}:=by
  classical
  rcases D.thirdMixed_slot l hc hd h3 hsub with h|h
  · exact h
  · exact False.elim (D.overlapTen_impossible l hc hd h3 h)

theorem pureNine_span (l:Vec2 K) (hc:l 0≠0) (hd:l 1≠0) (h3:(D.starOut l).card=3)
    (hsub:D.starOut l⊆D.fwdZeroU):
    labelSpan (K:=K) (D.C.extend D.R).U (D.thirdPure l)=pureNineSpace:=by
  classical
  obtain ⟨_,he⟩:=D.thirdOverlap_one l hc hd h3
  rw [D.thirdMixed_is_nine l hc hd h3 hsub] at he
  have hsingle:labelSpan (K:=K) (D.C.extend D.R).U {Sum.inl (9:Fin 11)}=K∙(M9:Mat3 K):=by
    unfold labelSpan
    congr 1
    ext M
    constructor
    · rintro ⟨i,rfl⟩
      have hi:i.val=Sum.inl (9:Fin 11):=Finset.mem_singleton.mp i.property
      change ((D.C.extend D.R).U i.val)∈({(M9:Mat3 K)}:Set _)
      rw [hi]
      change D.C.U 9∈({(M9:Mat3 K)}:Set _)
      rw [D.U9_M9];simp
    · intro hm
      have hM:M=(M9:Mat3 K):=by simpa using hm
      refine ⟨⟨Sum.inl (9:Fin 11),by simp⟩,?_⟩
      change D.C.U 9=M
      rw [D.U9_M9,hM]
  rw [hsingle] at he
  exact he.symm

theorem pureNine_independent (l:Vec2 K) (hc:l 0≠0) (hd:l 1≠0) (h3:(D.starOut l).card=3)
    (hsub:D.starOut l⊆D.fwdZeroU):
    LinearIndependent K (fun i:{i//i∈D.thirdPure l}=>((D.C.extend D.R).U i.val)):=by
  classical
  apply span_basis_from_card
  rw [D.pureNine_span l hc hd h3 hsub,D.thirdPure_card l h3,pureNineSpace_dim]
  
theorem pureNine_residual_form (l:Vec2 K) (hc:l 0≠0) (hd:l 1≠0) (h3:(D.starOut l).card=3)
    (hsub:D.starOut l⊆D.fwdZeroU) (i:Fin 10) (hi:i∈D.starOut l):
    ∃r:Vec3 K,∃c:K,D.R.U i=dyad (![0,0,1]:Vec3 K) r+c • (M9:Mat3 K):=by
  classical
  apply pureNine_form
  rw [←D.pureNine_span l hc hd h3 hsub]
  exact Submodule.subset_span ⟨⟨Sum.inr i,(oldKnownSet_inr_iff _ _ _).mpr hi⟩,rfl⟩

end ExactTriangleChart
#print axioms pureNine_form
#print axioms ExactTriangleChart.pureNine_span
#print axioms pureNineSpace_dim
#print axioms ExactTriangleChart.pureNine_independent
#print axioms ExactTriangleChart.pureNine_residual_form
end M3TwoTriangle
