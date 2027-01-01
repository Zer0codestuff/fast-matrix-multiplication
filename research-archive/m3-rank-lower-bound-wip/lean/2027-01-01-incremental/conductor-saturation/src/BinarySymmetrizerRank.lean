import ConciseCubicBlock
import BinaryCommutingTranspose
import Mathlib.LinearAlgebra.Matrix.ToLin
/-! An active binary cubic block of rank at least three has an
invertible symmetrizer. Normalize through it; its commuting binary
blocks admit a common symmetric form and block transpose preserves
rank in every characteristic. -/
open scoped Matrix
namespace M3Foundation
open Module
variable {K V S:Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S]

def binSumPairEquiv : ((Fin 2⊕Fin 2)→K)≃ₗ[K]((Fin 2→K)×(Fin 2→K)) where
  toFun x:=(x ∘ Sum.inl,x ∘ Sum.inr)
  invFun x:=Sum.elim x.1 x.2
  left_inv x:=by funext i;cases i <;> rfl
  right_inv x:=rfl
  map_add' x y:=rfl
  map_smul' a x:=rfl

theorem binMatrixBlock_rank (A B C D:BinMat K):
    (Matrix.fromBlocks A B C D).rank=
      Module.finrank K (pairBlock A.mulVecLin B.mulVecLin C.mulVecLin D.mulVecLin).range:=by
  let F:=(Matrix.fromBlocks A B C D).mulVecLin
  let G:=pairBlock A.mulVecLin B.mulVecLin C.mulVecLin D.mulVecLin
  have he:F.range.map binSumPairEquiv.toLinearMap=G.range:=by
    apply le_antisymm
    · rintro w ⟨y,⟨x,rfl⟩,rfl⟩
      refine ⟨binSumPairEquiv x,?_⟩
      apply Prod.ext
      · change A.mulVec (x ∘ Sum.inl)+B.mulVec (x ∘ Sum.inr)=((Matrix.fromBlocks A B C D).mulVec x) ∘ Sum.inl
        rw [Matrix.fromBlocks_mulVec] <;> rfl
      · change C.mulVec (x ∘ Sum.inl)+D.mulVec (x ∘ Sum.inr)=((Matrix.fromBlocks A B C D).mulVec x) ∘ Sum.inr
        rw [Matrix.fromBlocks_mulVec] <;> rfl
    · rintro w ⟨⟨u,v⟩,rfl⟩
      refine ⟨F (Sum.elim u v),⟨_,rfl⟩,?_⟩
      apply Prod.ext
      · change ((Matrix.fromBlocks A B C D).mulVec (Sum.elim u v)) ∘ Sum.inl=A.mulVec u+B.mulVec v
        rw [Matrix.fromBlocks_mulVec] <;> rfl
      · change ((Matrix.fromBlocks A B C D).mulVec (Sum.elim u v)) ∘ Sum.inr=C.mulVec u+D.mulVec v
        rw [Matrix.fromBlocks_mulVec] <;> rfl
  rw [←Matrix.finrank_range_mulVecLin]
  change Module.finrank K F.range=Module.finrank K G.range
  rw [←he]
  exact (Submodule.equivMapOfInjective _ binSumPairEquiv.injective _).finrank_eq

noncomputable def binChart (e:(Fin 2→K)≃ₗ[K]V) (T:Module.End K V):BinMat K :=
  LinearMap.toMatrix' (e.symm.toLinearMap.comp (T.comp e.toLinearMap))

theorem binChart_mulVec (e:(Fin 2→K)≃ₗ[K]V) (T:Module.End K V) (x:Fin 2→K):
    (binChart e T).mulVec x=e.symm (T (e x)):=by
  unfold binChart
  rw [LinearMap.toMatrix'_mulVec] <;> rfl

theorem binChart_commute (e:(Fin 2→K)≃ₗ[K]V) (A B:Module.End K V) (h:Commute A B):
    binChart e A*binChart e B=binChart e B*binChart e A:=by
  apply Matrix.mulVecLin_injective
  apply LinearMap.ext
  intro x
  change (binChart e A*binChart e B).mulVec x=(binChart e B*binChart e A).mulVec x
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,binChart_mulVec,binChart_mulVec,
    binChart_mulVec,binChart_mulVec,e.apply_symm_apply,e.apply_symm_apply]
  exact congrArg e.symm (LinearMap.congr_fun h.eq (e x))

theorem binChart_pair_rank (e:(Fin 2→K)≃ₗ[K]V) (A B C D:Module.End K V):
    Module.finrank K (pairBlock (binChart e A).mulVecLin (binChart e B).mulVecLin
      (binChart e C).mulVecLin (binChart e D).mulVecLin).range=
    Module.finrank K (pairBlock A B C D).range:=by
  let H:=pairBlock A B C D
  let e2:=e.prodCongr e
  have he:pairBlock (binChart e A).mulVecLin (binChart e B).mulVecLin
      (binChart e C).mulVecLin (binChart e D).mulVecLin=
      e2.symm.toLinearMap.comp (H.comp e2.toLinearMap):=by
    apply LinearMap.ext
    rintro ⟨u,v⟩
    apply Prod.ext
    · change (binChart e A).mulVec u+(binChart e B).mulVec v=e.symm (A (e u)+B (e v))
      rw [binChart_mulVec,binChart_mulVec,map_add]
    · change (binChart e C).mulVec u+(binChart e D).mulVec v=e.symm (C (e u)+D (e v))
      rw [binChart_mulVec,binChart_mulVec,map_add]
  rw [he,LinearMap.range_comp,LinearMap.range_comp,LinearEquiv.range,Submodule.map_top]
  exact (Submodule.equivMapOfInjective _ e2.symm.injective _).finrank_eq.symm

theorem binCommuting_pair_rank (hV:Module.finrank K V=2) (A B C D:Module.End K V)
    (hcomm:∀ X∈({A,B,C,D}:Set (Module.End K V)),∀ Y∈({A,B,C,D}:Set (Module.End K V)),Commute X Y):
    Module.finrank K (pairBlock A B C D).range=Module.finrank K (pairBlock A C B D).range:=by
  let e: (Fin 2→K)≃ₗ[K]V:=(Module.finBasisOfFinrankEq K V hV).equivFun.symm
  have he:∀ X∈({binChart e A,binChart e B,binChart e C,binChart e D}:Set (BinMat K)),
       ∀ Y∈({binChart e A,binChart e B,binChart e C,binChart e D}:Set (BinMat K)),X*Y=Y*X:=by
    intro X hX Y hY
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hX hY
    rcases hX with rfl|rfl|rfl|rfl <;> rcases hY with rfl|rfl|rfl|rfl <;>
      exact binChart_commute e _ _ (hcomm _ (by simp) _ (by simp))
  have hr:=commuting_binary_block_transpose_rank _ _ _ _ he
  rw [binMatrixBlock_rank,binMatrixBlock_rank,binChart_pair_rank,binChart_pair_rank] at hr
  exact hr

theorem binary_symmetrizer_has_unit (F:CubicNet K V S) (hV:Module.finrank K V=2)
    (hS:Module.finrank K S=2) (A B C D:V→ₗ[K]S)
    (hA:A∈cubicSymmetrizerSpace F) (hB:B∈cubicSymmetrizerSpace F)
    (hC:C∈cubicSymmetrizerSpace F) (hD:D∈cubicSymmetrizerSpace F)
    (hr:3≤Module.finrank K (mixedPairBlock A B C D).range):
    ∃ T∈cubicSymmetrizerSpace F,Function.Bijective T:=by
  classical
  by_contra! hbad
  let N:=cubicSymmetrizerSpace F
  have hsmall (T:V→ₗ[K]S) (hT:T∈N):Module.finrank K T.range≤1:=by
    have hh:=LinearMap.finrank_range_add_finrank_ker T
    rw [hV] at hh
    by_contra! h2
    have hk:T.ker=⊥:=Submodule.finrank_eq_zero.mp (by omega)
    have hi:=LinearMap.ker_eq_bot.mp hk
    exact hbad T hT ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=T) (hV.trans hS.symm)).mp hi⟩
  let F0:=mixedPairBlock A B C D
  by_cases hk:∀ u:V,u≠0→∃ T∈N,T u≠0
  · obtain ⟨L,hL,himg⟩:=rankOne_net_common_image N (le_of_eq hV.symm) hsmall hk
    have he:F0.range≤L.prod L:=by
      rintro x ⟨⟨u,v⟩,rfl⟩
      exact ⟨L.add_mem (himg A hA ⟨_,rfl⟩) (himg B hB ⟨_,rfl⟩),
        L.add_mem (himg C hC ⟨_,rfl⟩) (himg D hD ⟨_,rfl⟩)⟩
    have hh:=Submodule.finrank_mono he
    rw [(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod,hL] at hh
    change 3≤Module.finrank K F0.range at hr
    omega
  · push_neg at hk
    obtain ⟨u,hu,hall⟩:=hk
    let L:Submodule K V:=K∙u
    have hL:Module.finrank K L=1:=finrank_span_singleton hu
    have hzero (T:V→ₗ[K]S) (hT:T∈N) (x:V) (hx:x∈L):T x=0:=by
      obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hx
      rw [map_smul,hall T hT,smul_zero]
    have hle:L.prod L≤F0.ker:=by
      intro x hx
      apply LinearMap.mem_ker.mpr
      change (A x.1+B x.2,C x.1+D x.2)=(0,0)
      rw [hzero A hA _ hx.1,hzero B hB _ hx.2,hzero C hC _ hx.1,hzero D hD _ hx.2] <;> simp
    have hh:=Submodule.finrank_mono hle
    rw [(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod,hL] at hh
    have hd:=LinearMap.finrank_range_add_finrank_ker F0
    rw [Module.finrank_prod,hV] at hd
    change 3≤Module.finrank K F0.range at hr
    omega

theorem binary_symmetrizer_rank_eq (F:CubicNet K V S) (hV:Module.finrank K V=2)
    (hS:Module.finrank K S=2) (hsym:∀ u v s,F u v s=F v u s)
    (hQ:∀ u v,(∀ x y,F u x y=F v x y)→u=v)
    (A B C D:V→ₗ[K]S)
    (hA:A∈cubicSymmetrizerSpace F) (hB:B∈cubicSymmetrizerSpace F)
    (hC:C∈cubicSymmetrizerSpace F) (hD:D∈cubicSymmetrizerSpace F)
    (hr:3≤Module.finrank K (mixedPairBlock A B C D).range):
    Module.finrank K (mixedPairBlock A B C D).range=
      Module.finrank K (mixedPairBlock A C B D).range:=by
  obtain ⟨T,hT,hTbij⟩:=binary_symmetrizer_has_unit F hV hS A B C D hA hB hC hD hr
  let e:=LinearEquiv.ofBijective T hTbij
  let n:=normalizeSymmetrizer e
  have hmem (X:Module.End K V) (hX:X∈({n A,n B,n C,n D}:Set (Module.End K V))):
      InCentroid (normalizeCubic (fun u v s=>F u v s) e) X:=by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hX
    rcases hX with rfl|rfl|rfl|rfl
    · exact normalizedSymmetrizer_centroid _ e hsym hT A hA
    · exact normalizedSymmetrizer_centroid _ e hsym hT B hB
    · exact normalizedSymmetrizer_centroid _ e hsym hT C hC
    · exact normalizedSymmetrizer_centroid _ e hsym hT D hD
  have hcomm (X:Module.End K V) (hX:X∈({n A,n B,n C,n D}:Set (Module.End K V)))
      (Y:Module.End K V) (hY:Y∈({n A,n B,n C,n D}:Set (Module.End K V))):Commute X Y:=
    centroid_commute _ (normalizeCubic_concise _ e hQ) X Y (hmem X hX) (hmem Y hY)
  have he:=binCommuting_pair_rank hV (n A) (n B) (n C) (n D) hcomm
  rw [normalized_block_rank,normalized_block_rank] at he
  exact he

#print axioms binMatrixBlock_rank
#print axioms binCommuting_pair_rank
#print axioms binary_symmetrizer_rank_eq
end M3Foundation
