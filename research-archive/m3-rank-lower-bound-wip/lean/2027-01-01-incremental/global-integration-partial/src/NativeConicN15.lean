import NativeConicScalarRelease
import FixedConicRowMatching
import RestrictedSplitLow
import NativeRowCaps

/-! Native fixed-conic equality n=15. This is the actual local
branch interface; all row capacities and normal-response hypotheses
are explicit so no downstream step can assume the global theorem. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {n:Nat}

theorem matched_conic_n15_impossible
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hm:T.IsMinimal)
    (hpoint:PointCapacity T) (hRowPoint:NativeRowCap T 1 3) (hRowPlane:NativeRowCap T 2 8)
    (hnone:∀ G:Finset I,¬ CAtom T G)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (b c:I→Fin 3→K)
    (A B:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hU:∀ i,w i≠0→T.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) (b i))
    (hV:∀ i,w i≠0→T.V i=Matrix.vecMulVec (c i) (B (affineQuad (t (g i)))))
    (C:Fin 5→MatThree K) (hC:∀ k,T.gamma (C k)=conicWord g w t k)
    (ht:Function.Injective t) (hn:1≤n) (hact:∀ j:Fin n,∃ i:I,g i=j ∧ w i≠0)
    (hs:(activeConicSupport w).card=15) : False := by
  by_cases hn9:n≤9
  · obtain ⟨G,hG⟩:=nine_or_fewer_matching_groups_atom T hm hpoint g w t b c A B hU hV C hC ht hn hn9 hact
    exact hnone G hG
  · obtain ⟨ell,hell⟩:=native_nine_scalar_moments T hm.1 g w t b c A B hU hV C hC
    obtain ⟨L,hL⟩:=native_conic_moment_gauge_invertible T hm.1 g w t b c ht (by omega) hact A B hU hV C hC ell hell
    let M:=groupInnerMatrix g w b c
    let m:=fun j=>(activeConicGroup g w j).card
    have hId:=conic_moments_block_identity t M ell hell L hL
    have hm':∀ j,0<m j ∧ (M j).rank≤m j := by
      intro j
      obtain ⟨i,hi,hw⟩:=hact j
      exact ⟨Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hw⟩⟩,groupInnerMatrix_rank_le_card g w b c j⟩
    have hSum:∑ j,m j=15 := by rw [activeConicGroups_card_sum,hs]
    have hc(i:I)(hi:w i≠0):c i≠0 := by
      intro h
      apply hm.no_zero_product i
      intro p q q' s s' p'
      rw [hV i hi,h,Matrix.zero_vecMulVec]
      simp
    exact conic_group_rank_saturation_impossible t ht (by omega) L.symm M m hm' hSum hId
      (fun H hH=>(conic_singleton_image_capacity T g w t b c A hact hU hc H 3 (hRowPoint H hH)).trans (by decide))
      (fun H hH=>(conic_singleton_image_capacity T g w t b c A hact hU hc H 8 (hRowPlane H hH)).trans (by decide))

theorem fixed_allLow_conic_n15_impossible
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hm:T.IsMinimal)
    (hpoint:PointCapacity T) (hRowPoint:NativeRowCap T 1 3) (hRowPlane:NativeRowCap T 2 8)
    (hnone:∀ G:Finset I,¬ CAtom T G)
    (E:Submodule K (MatThree K)) (he:Module.finrank K E=5)
    (F:MatThree K→ₗ[K] Matrix (Fin 2) (Fin 2) K) (hF:normalDetGuard (frobNormalBank E) F)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (b:I→Fin 3→K) (A:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hU:∀ i,w i≠0→T.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) (b i))
    (C:Fin 5→MatThree K) (hC:∀ k,T.gamma (C k)=conicWord g w t k)
    (ht:Function.Injective t) (hn:7≤n) (hact:∀ j:Fin n,∃ i:I,g i=j ∧ w i≠0)
    (hs:(activeConicSupport w).card=15) (hE:supported T (activeConicSupport w) E) : False := by
  let G:=activeConicSupport w
  let a:I→Fin 3→K:=fun i=>A (affineQuad (t (g i)))
  have hU':∀ i∈G,T.U i=Matrix.vecMulVec (a i) (b i):=fun i hi=>hU i (Finset.mem_filter.mp hi).2
  have hFibre:=restricted_split_low_exact_fibres T hm.1 E G hE a b hU'
    (by change (activeConicSupport w).card=Fintype.card (Fin 3)*Module.finrank K E
        rw [hs,he,Fintype.card_fin])
  let S:=Finset.univ.image t
  have hS:7≤S.card := by rw [Finset.card_image_of_injective _ ht,Finset.card_univ,Fintype.card_fin];exact hn
  have hFib(u:K)(hu:u∈S):∃ r:Fin 3→K,r≠0 ∧ Matrix.vecMulVec (A (affineQuad u)) r∈E := by
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨i,hi,hw⟩:=hact j
    have hv:T.V i≠0 := by
      intro hz
      exact hm.no_zero_product i (by intro p q q' s s' p';rw [hz];simp)
    have hrow:∃ q:Fin 3,(fun s=>T.V i q s)≠0 := by
      by_contra! h
      apply hv
      ext q s
      exact congrFun (h q) s
    obtain ⟨q,hq⟩:=hrow
    refine ⟨fun s=>T.V i q s,hq,?_⟩
    have h:=hFibre i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩) q
    simpa [a,hi] using h
  obtain ⟨B,hB⟩:=fixed_conic_row_matching E he F hF A S hS hFib
  have hex(i:I)(hi:w i≠0):∃ c:Fin 3→K,T.V i=Matrix.vecMulVec c (B (affineQuad (t (g i)))) := by
    have hh(q:Fin 3):(fun s=>T.V i q s)∈K∙B (affineQuad (t (g i))) :=
      hB _ _ (hFibre i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩) q)
    have ex(q:Fin 3):∃ c:K,c • B (affineQuad (t (g i)))=fun s=>T.V i q s:=Submodule.mem_span_singleton.mp (hh q)
    choose c hc using ex
    exact ⟨c,by ext q s;simpa [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul] using (congrFun (hc q) s).symm⟩
  let c:I→Fin 3→K:=fun i=>if hi:w i≠0 then Classical.choose (hex i hi) else 0
  have hV(i:I)(hi:w i≠0):T.V i=Matrix.vecMulVec (c i) (B (affineQuad (t (g i)))) := by
    change T.V i=Matrix.vecMulVec (if hi':w i≠0 then Classical.choose (hex i hi') else 0) _
    rw [dif_pos hi]
    exact Classical.choose_spec (hex i hi)
  exact matched_conic_n15_impossible T hm hpoint hRowPoint hRowPlane hnone g w t b c A B hU hV C hC ht (by omega) hact hs

theorem fixed_allLow_conic_n15_length21
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact) (hi:Fintype.card I≤21)
    (hnone:∀ G:Finset I,¬ CAtom T G)
    (E:Submodule K (MatThree K)) (he:Module.finrank K E=5)
    (F:MatThree K→ₗ[K] Matrix (Fin 2) (Fin 2) K) (hF:normalDetGuard (frobNormalBank E) F)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (b:I→Fin 3→K) (A:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hU:∀ i,w i≠0→T.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) (b i))
    (C:Fin 5→MatThree K) (hC:∀ k,T.gamma (C k)=conicWord g w t k)
    (ht:Function.Injective t) (hn:7≤n) (hact:∀ j:Fin n,∃ i:I,g i=j ∧ w i≠0)
    (hs:(activeConicSupport w).card=15) (hE:supported T (activeConicSupport w) E) : False :=
  fixed_allLow_conic_n15_impossible T
    (exact_length21_minimal hT (by decide) (by decide) (by decide) hi)
    (strong_pointCapacity hT (by decide) (by decide) (by decide) hi)
    (exact_native_row_point T hT hi) (exact_native_row_plane T hT hi)
    hnone E he F hF g w t b A hU C hC ht hn hact hs hE

set_option pp.fullNames true
#print axioms matched_conic_n15_impossible
#print axioms fixed_allLow_conic_n15_impossible
#print axioms fixed_allLow_conic_n15_length21
end M3Integration
