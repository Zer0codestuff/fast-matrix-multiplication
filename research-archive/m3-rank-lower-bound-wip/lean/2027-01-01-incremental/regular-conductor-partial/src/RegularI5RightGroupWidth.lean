import RegularI5RightGroupRank
/-! Width-sensitive version of the checked same-right group rank bound.
The projected half-bank and the literal zero-half same-v fibre are
counted separately, with no restriction of the latter to one. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]
theorem literal_group_rank_le_half_plus_width
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G J:Finset I) (hJG:J⊆G)
    (v:Fin 3→K) (hv:v≠0)
    (hDir:∀ i∈J,(T.V i).mulVec (unitVec 2)∈K∙v)
    (d w:ℕ) (hHalf:Module.finrank K ((labelSpan (K:=K) T.W J).map semiBinaryCut)≤d)
    (hFib:let D:=(literalDMap T G semiAxes (unitVec 2)).range
      let D0:=D⊓(semiHalfProject (K:=K) (R:=Fin 3)).ker
      Module.finrank K ((D0.map semiCrossPart).comap (outerRightLin v))≤w):
    Module.finrank K ((literalDMap T G semiAxes (unitVec 2)).comp (extendJToG (K:=K) G J)).range≤d+w:=by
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
  have hF0d:Module.finrank K F0≤w:=by
    have hDim:=LinearMap.finrank_range_of_inj hF0i
    rw [LinearMap.range_domRestrict] at hDim
    rw [←hDim]
    exact (Submodule.finrank_mono hFibre).trans ((Submodule.finrank_map_le _ _).trans hFib)
  have hh:=finrank_map_inf_ker F H
  change Module.finrank K (F.map H)+Module.finrank K F0=Module.finrank K F at hh
  change Module.finrank K F≤d+w
  omega


#print axioms literal_group_rank_le_half_plus_width
end M3Atoms
