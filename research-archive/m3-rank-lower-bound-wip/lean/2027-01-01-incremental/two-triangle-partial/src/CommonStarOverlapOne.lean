import CommonStarOldSix

/-! Every exterior residual and known W8 label is active in the
mixed third C slice. Its old C overlap can have at most one label:
pure4 native pointbank plus independent old U directions is at
least 3+k dimensions. The universal no-support4 forces k=1. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def rowTwo : Mat3 K→ₗ[K]Vec3 K where
  toFun M:=M.row 2
  map_add' A B:=rfl
  map_smul' c A:=rfl

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

noncomputable def thirdMixed (l:Vec2 K):Finset TriangleSlots:=
  activeSlice (D.C.extend D.R) (thirdStation (thirdRow l))∩oldCset

noncomputable def thirdPure (l:Vec2 K):Finset TriangleSlots:=
  oldKnownSet {8} (D.starOut l)

theorem thirdPure_card (l:Vec2 K) (h3:(D.starOut l).card=3):(D.thirdPure l).card=4:=by
  classical
  rw [thirdPure,oldKnownSet,Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_image_of_injective _ Sum.inr_injective,
      Finset.card_singleton,h3]
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hi
    obtain ⟨q,hq,hEq⟩:=Finset.mem_image.mp hj
    contradiction

theorem thirdMixed_subset_old (l:Vec2 K):D.thirdMixed l⊆oldCset:=Finset.inter_subset_right
theorem thirdMixed_subset_active (l:Vec2 K):D.thirdMixed l⊆activeSlice (D.C.extend D.R) (thirdStation (thirdRow l)):=Finset.inter_subset_left

theorem thirdMixedPure_disjoint (l:Vec2 K):Disjoint (D.thirdMixed l) (D.thirdPure l):=by
  classical
  apply Finset.disjoint_left.mpr
  intro i hi hp
  have hm:=D.thirdMixed_subset_old l hi
  rw [oldCset_eq] at hm
  rcases i with i|i
  · have h8:i=8:=by simpa using (oldKnownSet_inl_iff _ _ _).mp hp
    subst i
    exact (by decide : (8:Fin 11)∉({0,1,2,4,9,10}:Finset (Fin 11))) ((oldKnownSet_inl_iff _ _ _).mp hm)
  · exact Finset.notMem_empty i ((oldKnownSet_inr_iff _ _ _).mp hm)

theorem thirdActive_eq_mixed_pure (l:Vec2 K) (hl:l≠0) (hd:l 1≠0):
    activeSlice (D.C.extend D.R) (thirdStation (thirdRow l))=D.thirdMixed l∪D.thirdPure l:=by
  classical
  ext i
  constructor
  · intro hi
    by_cases hold:i∈oldCset
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hi,hold⟩))
    · have hSupp:i∈D.thirdSupport l:=by
        by_contra hn
        exact (Finset.mem_filter.mp hi).2 (D.third_supported l hl i hn)
      apply Finset.mem_union.mpr
      right
      rcases i with i|i
      · have hk:i∈D.thirdKnown l:=(oldKnownSet_inl_iff _ _ _).mp hSupp
        rw [oldCset_eq] at hold
        have hn:i∉({0,1,2,4,9,10}:Finset (Fin 11)):=fun hm=>hold ((oldKnownSet_inl_iff _ _ _).mpr hm)
        have h8:i=8:=by fin_cases i <;>simp [thirdKnown,hd] at hk hn ⊢
        exact (oldKnownSet_inl_iff _ _ _).mpr (by simp [h8])
      · exact (oldKnownSet_inr_iff _ _ _).mpr ((oldKnownSet_inr_iff _ _ _).mp hSupp)
  · intro hi
    rcases Finset.mem_union.mp hi with hm|hp
    · exact D.thirdMixed_subset_active l hm
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rcases i with i|i
      · have h8:i=8:=by simpa using (oldKnownSet_inl_iff _ _ _).mp hp
        subst i
        rw [D.third_gamma]
        change l 1*D.C.W 8 0 2-l 0*D.C.W 8 2 2≠0
        simpa [M3Foundation.TwoTriangle.Chart.W,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
          dyad,Matrix.vecMulVec_apply] using hd
      · exact (D.third_gamma_residual_iff i l hl).mpr ((oldKnownSet_inr_iff _ _ _).mp hp)

theorem oldC_U_span_row2_zero (O:Finset TriangleSlots) (hO:O⊆oldCset):
    labelSpan (K:=K) (D.C.extend D.R).U O≤(rowTwo (K:=K)).ker:=by
  classical
  apply Submodule.span_le.mpr
  rintro M ⟨i,rfl⟩
  apply LinearMap.mem_ker.mpr
  exact D.oldC_U_row2_zero i.val (hO i.property)

theorem oldC_V_span_col2_zero (O:Finset TriangleSlots) (hO:O⊆oldCset):
    labelSpan (K:=K) (D.C.extend D.R).V O≤(colTwo (K:=K)).ker:=by
  classical
  apply Submodule.span_le.mpr
  rintro M ⟨i,rfl⟩
  apply LinearMap.mem_ker.mpr
  exact D.oldC_V_col2_zero i.val (hO i.property)

theorem oldC_U_disjoint_native (O:Finset TriangleSlots) (hO:O⊆oldCset):
    Disjoint (pointBank (Q:=Fin 3) (![0,0,1]:Vec3 K)) (labelSpan (K:=K) (D.C.extend D.R).U O):=by
  classical
  apply disjoint_iff.mpr
  apply bot_unique
  intro M hM
  change M=0
  have hz:=LinearMap.mem_ker.mp (D.oldC_U_span_row2_zero O hO hM.2)
  ext i j
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hM.1 j)
  have hc0:c=0:=by
    have hh:=congrFun hc (2:Fin 3)
    have hzero:=congrFun hz j
    change M 2 j=0 at hzero
    simpa [Matrix.col,Pi.smul_apply,smul_eq_mul,hzero] using hh
  have h:=congrFun hc i
  simpa [Matrix.col,Pi.smul_apply,smul_eq_mul,hc0] using h.symm

theorem oldC_V_disjoint_native (O:Finset TriangleSlots) (hO:O⊆oldCset) (r:Vec3 K) (hr:r 2≠0):
    Disjoint (rowOnlyBank (P:=Fin 3) (K∙r)) (labelSpan (K:=K) (D.C.extend D.R).V O):=by
  classical
  apply disjoint_iff.mpr
  apply bot_unique
  intro M hM
  change M=0
  have hz:=LinearMap.mem_ker.mp (D.oldC_V_span_col2_zero O hO hM.2)
  ext i j
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hM.1 i)
  have hc0:c=0:=by
    have hh:=congrFun hc (2:Fin 3)
    have hzero:=congrFun hz i
    change M i 2=0 at hzero
    change c*r 2=M i 2 at hh
    exact (mul_eq_zero.mp (hh.trans hzero)).resolve_right hr
  have h:=congrFun hc j
  change c*r j=M i j at h
  simpa [hc0] using h.symm

theorem thirdOverlap_one (l:Vec2 K) (hc:l 0≠0) (hd:l 1≠0) (h3:(D.starOut l).card=3):
    (D.thirdMixed l).card=1∧
    pointBank (Q:=Fin 3) (![0,0,1]:Vec3 K)⊔labelSpan (K:=K) (D.C.extend D.R).U (D.thirdMixed l)=
      labelSpan (K:=K) (D.C.extend D.R).U (D.thirdPure l):=by
  classical
  have hl:l≠0:=fun he=>hc (congrFun he _)
  let a:Vec3 K:=![0,0,1]
  let r:=thirdRow l
  let O:=D.thirdMixed l
  let P:=D.thirdPure l
  let S:=labelSpan (K:=K) (D.C.extend D.R).U P
  let A:=pointBank (Q:=Fin 3) a
  let U:=labelSpan (K:=K) (D.C.extend D.R).U O
  have hr:r 2≠0:=neg_ne_zero.mpr hc
  have hr0:r≠0:=fun he=>hr (congrFun he _)
  have hs:activeSlice (D.C.extend D.R) (dyad a r)=O∪P:=D.thirdActive_eq_mixed_pure l hl hd
  have hO:O⊆oldCset:=D.thirdMixed_subset_old l
  have hov:O⊆activeSlice (D.C.extend D.R) (dyad a r):=D.thirdMixed_subset_active l
  have hliV:=D.oldC_V_subset_independent O hO
  have hdisV:=D.oldC_V_disjoint_native O hO r hr
  have hle:A⊔U≤S:=pure_native_contains_both D.exact a r hr0 O P (fun i hi=>hs ▸ hi) hov hliV hdisV
  have hliU:=D.oldC_U_subset_independent O hO
  have hU:Module.finrank K U=O.card:=by
    have h:=finrank_span_eq_card hliU
    change Module.finrank K U=Fintype.card {i // i∈O} at h
    rwa [Fintype.card_coe] at h
  have hA:Module.finrank K A=3:=by rw [pointBank_finrank a e2_ne_vec,Fintype.card_fin]
  have hdisU:Disjoint A U:=D.oldC_U_disjoint_native O hO
  have hmass:=Submodule.finrank_sup_add_finrank_inf_eq A U
  rw [disjoint_iff.mp hdisU,finrank_bot,add_zero,hA,hU] at hmass
  have hS:Module.finrank K S≤P.card:=by
    have hh:=LinearMap.finrank_range_le (restrictedBankMap (K:=K) (D.C.extend D.R).U P)
    have he:(restrictedBankMap (K:=K) (D.C.extend D.R).U P).range=S:=by
      unfold restrictedBankMap S labelSpan
      rw [bankMap_range]
    rwa [he,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hh
  have hp4:P.card=4:=D.thirdPure_card l h3
  have hdim:=Submodule.finrank_mono hle
  have hone:O.card≤1:=by omega
  have hne:O.card≠0:=by
    intro hzero
    have hn:(activeSlice (D.C.extend D.R) (dyad a r)).card=4:=by
      rw [hs,Finset.card_union_of_disjoint (D.thirdMixedPure_disjoint l),hzero,hp4,zero_add]
    exact exact_noSupportFour D.exact (by decide) a r e2_ne_vec hr0 hn
  have ho1:O.card=1:=by omega
  refine ⟨ho1,?_⟩
  change A⊔U=S
  exact Submodule.eq_of_le_of_finrank_le hle (by change Module.finrank K S≤Module.finrank K ↥(A⊔U);omega)

end ExactTriangleChart
#print axioms ExactTriangleChart.thirdActive_eq_mixed_pure
#print axioms ExactTriangleChart.oldC_U_disjoint_native
#print axioms ExactTriangleChart.oldC_V_disjoint_native
#print axioms ExactTriangleChart.thirdOverlap_one
end M3TwoTriangle
