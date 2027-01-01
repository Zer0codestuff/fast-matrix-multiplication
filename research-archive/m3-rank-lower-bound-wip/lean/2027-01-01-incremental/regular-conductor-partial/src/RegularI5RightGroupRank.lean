import RegularI5GroupLift
import RegularI5NormalPlaneDefs
/-! Exact restriction of the literal responder rank to a label group.
Adding inactive labels leaves the rank unchanged. In a single right
direction the excess over the physical H rank is bounded by the
cross-k fibre, not by an unrestricted projected native lower. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem literal_group_map_range
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G J:Finset I) (hJG:J⊆G)
    (axes:Fin 2→Fin 3) (k:Fin 3→K):
    ((literalDMap T G axes k).comp (extendJToG (K:=K) G J)).range=
      dyadTwoBank (fun i:J=>dropResponseRows axes (T.W i.val)) (fun i:J=>(T.V i.val).mulVec k):=by
  classical
  let D:=literalDMap T G axes k
  let F:=D.comp (extendJToG (K:=K) G J)
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    change (∑ i:G,(extendJToG G J x i)•Matrix.vecMulVec (dropResponseRows axes (T.W i.val)) ((T.V i.val).mulVec k))∈_
    apply Submodule.sum_mem
    intro i hi
    by_cases hj:i.val∈J
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.val,hj⟩,rfl⟩)
    · rw [show extendJToG G J x i=0 by simp [extendJToG,hj],zero_smul]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨Pi.single i (1:K),?_⟩
    have hh:extendJToG G J (Pi.single i (1:K))=Pi.single (⟨i.val,hJG i.property⟩:G) 1:=by
      funext j
      by_cases hj:j.val∈J
      · simp [extendJToG,hj,Pi.single_apply,Subtype.ext_iff]
      · have he:j≠⟨i.val,hJG i.property⟩:=fun h=>hj (congrArg Subtype.val h ▸ i.property)
        simp [extendJToG,hj,Pi.single_apply,he]
    change D (extendJToG G J (Pi.single i (1:K)))=_
    rw [hh]
    simp [D,literalDMap,bankMap,Pi.single_apply,ite_smul]

theorem literal_group_rank_add_inactive
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G J Z:Finset I) (hJG:J⊆G) (hZG:Z⊆G)
    (axes:Fin 2→Fin 3) (k:Fin 3→K) (hZ:∀ i∈Z,(T.V i).mulVec k=0):
    ((literalDMap T G axes k).comp (extendJToG (K:=K) G (J∪Z))).range=
      ((literalDMap T G axes k).comp (extendJToG (K:=K) G J)).range:=by
  classical
  rw [literal_group_map_range T G (J∪Z) (Finset.union_subset hJG hZG),literal_group_map_range T G J hJG]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases Finset.mem_union.mp i.property with hi|hi
    · exact Submodule.subset_span ⟨⟨i.val,hi⟩,rfl⟩
    · change Matrix.vecMulVec (dropResponseRows axes (T.W i.val)) ((T.V i.val).mulVec k)∈_
      rw [hZ i.val hi,Matrix.vecMulVec_zero]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨⟨i.val,Finset.mem_union_left _ i.property⟩,rfl⟩

def semiCrossPart : Matrix (Fin 2×Fin 3) (Fin 3) K→ₗ[K]Matrix (Fin 2) (Fin 3) K where
  toFun M:=fun p q=>M (p,2) q
  map_add' X Y:=rfl
  map_smul' t X:=rfl

theorem semiCrossPart_kernel_injective
    (D:Submodule K (Matrix (Fin 2×Fin 3) (Fin 3) K))
    (hD:D≤(semiHalfProject (K:=K) (R:=Fin 3)).ker):
    Function.Injective (semiCrossPart.domRestrict D):=by
  intro X Y he
  apply Subtype.ext
  ext p q
  rcases p with ⟨u,v⟩
  have hx:=LinearMap.mem_ker.mp (hD X.property)
  have hy:=LinearMap.mem_ker.mp (hD Y.property)
  fin_cases v
  · have hh:=congrFun (congrFun hx (u,0)) q
    have hh':=congrFun (congrFun hy (u,0)) q
    exact hh.trans hh'.symm
  · have hh:=congrFun (congrFun hx (u,1)) q
    have hh':=congrFun (congrFun hy (u,1)) q
    exact hh.trans hh'.symm
  · exact congrFun (congrFun he u) q

theorem literal_group_rank_le_half_plus_fibre
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G J:Finset I) (hJG:J⊆G)
    (v:Fin 3→K) (hv:v≠0)
    (hDir:∀ i∈J,(T.V i).mulVec (unitVec 2)∈K∙v)
    (d:ℕ) (hHalf:Module.finrank K ((labelSpan (K:=K) T.W J).map semiBinaryCut)≤d)
    (hFib:let D:=(literalDMap T G semiAxes (unitVec 2)).range
      let D0:=D⊓(semiHalfProject (K:=K) (R:=Fin 3)).ker
      Module.finrank K ((D0.map semiCrossPart).comap (outerRightLin v))≤1):
    Module.finrank K ((literalDMap T G semiAxes (unitVec 2)).comp (extendJToG (K:=K) G J)).range≤d+1:=by
  classical
  let D:=(literalDMap T G semiAxes (unitVec 2)).range
  let F:=((literalDMap T G semiAxes (unitVec 2)).comp (extendJToG (K:=K) G J)).range
  let H:=semiHalfProject (K:=K) (R:=Fin 3)
  let L:=outerRightLin (P:=Fin 2×Fin 3) v
  let E:=F.comap L
  have hFG:F≤D:=by rintro _ ⟨x,rfl⟩;exact ⟨_,rfl⟩
  have hFL:F≤L.range:=by
    change ((literalDMap T G semiAxes (unitVec 2)).comp (extendJToG _ _)).range≤_
    rw [literal_group_map_range T G J hJG]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨s,hs⟩:=Submodule.mem_span_singleton.mp (hDir i.val i.property)
    refine ⟨s•dropResponseRows semiAxes (T.W i.val),?_⟩
    change Matrix.vecMulVec (s•dropResponseRows semiAxes (T.W i.val)) v=Matrix.vecMulVec (dropResponseRows semiAxes (T.W i.val)) ((T.V i.val).mulVec (unitVec 2))
    rw [←hs,Matrix.smul_vecMulVec,Matrix.vecMulVec_smul]
  have hEL:E.map L=F:=by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩;exact hx
    · intro M hM
      obtain ⟨w,hw⟩:=hFL hM
      refine ⟨w,?_,hw⟩
      change L w∈F
      rwa [hw]
  have hHalfR:Module.finrank K (F.map H)≤d:=by
    let B:=((labelSpan (K:=K) T.W J).map semiBinaryCut).map semiHalfFunction
    have hB:Module.finrank K B≤d:=(Submodule.finrank_map_le _ _).trans hHalf
    have hle:F.map H≤B.map (outerRightLin (P:=Fin 2×Fin 2) v):=by
      rintro _ ⟨M,hM,rfl⟩
      change M∈((literalDMap T G semiAxes (unitVec 2)).comp (extendJToG _ _)).range at hM
      rw [literal_group_map_range T G J hJG] at hM
      have hAll:dyadTwoBank (fun i:J=>dropResponseRows semiAxes (T.W i.val)) (fun i:J=>(T.V i.val).mulVec (unitVec 2))≤(B.map (outerRightLin (P:=Fin 2×Fin 2) v)).comap H:=by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        obtain ⟨s,hs⟩:=Submodule.mem_span_singleton.mp (hDir i.val i.property)
        refine ⟨s•semiHalfLeft (T.W i.val),?_,?_⟩
        · apply Submodule.smul_mem
          exact ⟨semiBinaryCut (T.W i.val),⟨T.W i.val,Submodule.subset_span ⟨i,rfl⟩,rfl⟩,rfl⟩
        · change Matrix.vecMulVec (s•semiHalfLeft (T.W i.val)) v=H (Matrix.vecMulVec (dropResponseRows semiAxes (T.W i.val)) ((T.V i.val).mulVec (unitVec 2)))
          rw [semiHalfProject_dyad,←hs,Matrix.smul_vecMulVec,Matrix.vecMulVec_smul]
          rfl
      exact hAll hM
    exact (Submodule.finrank_mono hle).trans ((Submodule.finrank_map_le _ _).trans hB)
  let F0:=F⊓H.ker
  let D0:=D⊓H.ker
  have hF0:F0≤D0:=inf_le_inf hFG le_rfl
  have hFibre:F0.map semiCrossPart≤((D0.map semiCrossPart).comap (outerRightLin v)).map (outerRightLin v):=by
    rintro _ ⟨M,hM,rfl⟩
    obtain ⟨w,hw⟩:=hFL hM.1
    let x:Fin 2→K:=fun p=>w (p,2)
    have he:Matrix.vecMulVec x v=semiCrossPart M:=by rw [←hw];rfl
    refine ⟨x,?_,he⟩
    change Matrix.vecMulVec x v∈D0.map semiCrossPart
    rw [he]
    exact ⟨M,hF0 hM,rfl⟩
  have hF0i:Function.Injective (semiCrossPart.domRestrict F0):=semiCrossPart_kernel_injective F0 inf_le_right
  have hF0d:Module.finrank K F0≤1:=by
    have hDim:=LinearMap.finrank_range_of_inj hF0i
    rw [LinearMap.range_domRestrict] at hDim
    rw [←hDim]
    exact (Submodule.finrank_mono hFibre).trans ((Submodule.finrank_map_le _ _).trans hFib)
  have hh:=finrank_map_inf_ker F H
  change Module.finrank K (F.map H)+Module.finrank K F0=Module.finrank K F at hh
  change Module.finrank K F≤d+1
  omega

#print axioms literal_group_map_range
#print axioms literal_group_rank_add_inactive
#print axioms semiCrossPart_kernel_injective
#print axioms literal_group_rank_le_half_plus_fibre
end M3Atoms
