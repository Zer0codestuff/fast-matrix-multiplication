import RankTwoChart
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
/-! Matrix charts for an actual linear map space, and invariance of the
2×2 block rank under simultaneous physical input/output charts. -/
namespace M3Foundation
variable {K V S : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup S] [Module K S] [FiniteDimensional K V] [FiniteDimensional K S]

def chartOperator (eV : (Fin 3→K)≃ₗ[K] V) (eS : (Fin 3→K)≃ₗ[K] S) :
    (V→ₗ[K] S)→ₗ[K] ((Fin 3→K)→ₗ[K] (Fin 3→K)) where
  toFun T := eS.symm.toLinearMap.comp (T.comp eV.toLinearMap)
  map_add' T U := by apply LinearMap.ext; intro x; simp
  map_smul' a T := by apply LinearMap.ext; intro x; simp

noncomputable def chartMatrix (eV : (Fin 3→K)≃ₗ[K] V) (eS : (Fin 3→K)≃ₗ[K] S) :
    (V→ₗ[K] S)→ₗ[K] Mat3 K :=
  LinearMap.toMatrix'.toLinearMap.comp (chartOperator eV eS)

theorem chartMatrix_mulVec (eV : (Fin 3→K)≃ₗ[K] V) (eS : (Fin 3→K)≃ₗ[K] S)
    (T : V→ₗ[K] S) (x : Fin 3→K) :
    (chartMatrix eV eS T).mulVec x=eS.symm (T (eV x)) := by
  change (LinearMap.toMatrix' (chartOperator eV eS T)).mulVec x=_
  rw [LinearMap.toMatrix'_mulVec]
  rfl

theorem chartMatrix_apply_ref (eV : (Fin 3→K)≃ₗ[K] V) (eS : (Fin 3→K)≃ₗ[K] S)
    (T : V→ₗ[K] S) (h : ∀ x,T (eV x)=eS (rankTwoRef.mulVec x)) :
    chartMatrix eV eS T=rankTwoRef := by
  apply Matrix.mulVecLin_injective
  apply LinearMap.ext
  intro x
  change (chartMatrix eV eS T).mulVec x=rankTwoRef.mulVec x
  rw [chartMatrix_mulVec,h,eS.symm_apply_apply]

theorem chartMatrix_det_zero_of_not_bijective (eV : (Fin 3→K)≃ₗ[K] V)
    (eS : (Fin 3→K)≃ₗ[K] S) (T : V→ₗ[K] S) (hT : ¬Function.Bijective T) :
    (chartMatrix eV eS T).det=0 := by
  by_contra hdet
  have hi : Function.Injective (chartMatrix eV eS T).mulVecLin :=
    Matrix.mulVec_injective_of_det_ne_zero hdet
  have hj : Function.Surjective (chartMatrix eV eS T).mulVecLin :=
    (LinearMap.injective_iff_surjective (f:= (chartMatrix eV eS T).mulVecLin)).mp hi
  apply hT
  constructor
  · intro x y he
    apply eV.symm.injective
    apply hi
    change (chartMatrix eV eS T).mulVec (eV.symm x)=(chartMatrix eV eS T).mulVec (eV.symm y)
    rw [chartMatrix_mulVec,chartMatrix_mulVec,eV.apply_symm_apply,eV.apply_symm_apply,he]
  · intro y
    obtain ⟨x,hx⟩ := hj (eS.symm y)
    refine ⟨eV x,?_⟩
    apply eS.symm.injective
    change (chartMatrix eV eS T).mulVec x = _ at hx
    rw [chartMatrix_mulVec] at hx
    exact hx

theorem chartMixedPairBlock_rank (eV : (Fin 3→K)≃ₗ[K] V) (eS : (Fin 3→K)≃ₗ[K] S)
    (A B C D : V→ₗ[K] S) :
    Module.finrank K (mixedPairBlock (chartMatrix eV eS A).mulVecLin
      (chartMatrix eV eS B).mulVecLin (chartMatrix eV eS C).mulVecLin
      (chartMatrix eV eS D).mulVecLin).range = Module.finrank K (mixedPairBlock A B C D).range := by
  let H := mixedPairBlock A B C D
  let e1 := eV.prodCongr eV
  let e2 := eS.prodCongr eS
  have he : mixedPairBlock (chartMatrix eV eS A).mulVecLin
      (chartMatrix eV eS B).mulVecLin (chartMatrix eV eS C).mulVecLin
      (chartMatrix eV eS D).mulVecLin=e2.symm.toLinearMap.comp (H.comp e1.toLinearMap) := by
    apply LinearMap.ext
    rintro ⟨u,v⟩
    apply Prod.ext
    · change (chartMatrix eV eS A).mulVec u+(chartMatrix eV eS B).mulVec v =
        eS.symm (A (eV u)+B (eV v))
      rw [chartMatrix_mulVec,chartMatrix_mulVec,map_add]
    · change (chartMatrix eV eS C).mulVec u+(chartMatrix eV eS D).mulVec v =
        eS.symm (C (eV u)+D (eV v))
      rw [chartMatrix_mulVec,chartMatrix_mulVec,map_add]
  rw [he,LinearMap.range_comp,LinearMap.range_comp,LinearEquiv.range,Submodule.map_top]
  exact (Submodule.equivMapOfInjective _ e2.symm.injective _).finrank_eq.symm

#print axioms chartMatrix_det_zero_of_not_bijective
#print axioms chartMixedPairBlock_rank
end M3Foundation
