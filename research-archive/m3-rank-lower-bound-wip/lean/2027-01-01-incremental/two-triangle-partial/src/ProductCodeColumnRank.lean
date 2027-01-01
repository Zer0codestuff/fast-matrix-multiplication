import TwoTriangleProductCodes

/-! The row-word rank of a critical product code is exactly the
literal column span of its 2×2 rank-one product matrices. This is
ordinary matrix rank transpose invariance, not a reconstruction
assumption about projective directions. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

def pairFlatten:(Matrix (Fin 2) (Fin 2) K)≃ₗ[K]((Fin 2×Fin 2)→K) where
  toFun M i:=M i.1 i.2
  invFun v i j:=v (i,j)
  left_inv M:=rfl
  right_inv v:=by funext p;rcases p with ⟨i,j⟩;rfl
  map_add' x y:=rfl
  map_smul' c x:=rfl

def productDyad (u v:Fin 2→Fin 10→K) (i:Fin 10):Matrix (Fin 2) (Fin 2) K:=
  Matrix.vecMulVec (fun p=>u p i) (fun q=>v q i)

def productDyadSpan (u v:Fin 2→Fin 10→K):Submodule K (Matrix (Fin 2) (Fin 2) K):=
  Submodule.span K (Set.range (productDyad u v))

def productArray (u v:Fin 2→Fin 10→K):Matrix (Fin 2×Fin 2) (Fin 10) K:=
  fun p i=>u p.1 i*v p.2 i

theorem productArray_transpose_bank (u v:Fin 2→Fin 10→K):
    (productArray u v).transpose.mulVecLin=bankMap (K:=K) (productWord u v):=by
  apply LinearMap.ext
  intro x
  funext i
  simp [Matrix.mulVecLin_apply,Matrix.mulVec,Matrix.vecMul,dotProduct,bankMap,Matrix.transpose_apply,productArray,productWord,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

@[simp] theorem pairFlatten_apply (M:Matrix (Fin 2) (Fin 2) K) (i:Fin 2×Fin 2):pairFlatten M i=M i.1 i.2:=rfl

theorem productArray_bank (u v:Fin 2→Fin 10→K):
    (productArray u v).mulVecLin=bankMap (K:=K) (fun i=>pairFlatten (productDyad u v i)):=by
  apply LinearMap.ext
  intro x
  funext i
  simp [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,bankMap,pairFlatten_apply,productArray,productDyad,Matrix.vecMulVec_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem productDyadSpan_map_flatten (u v:Fin 2→Fin 10→K):
    (productDyadSpan u v).map pairFlatten.toLinearMap=Submodule.span K (Set.range (fun i=>pairFlatten (productDyad u v i))):=by
  rw [productDyadSpan,Submodule.map_span]
  congr 1
  ext x;constructor
  · rintro ⟨M,⟨j,rfl⟩,rfl⟩;exact ⟨j,rfl⟩
  · rintro ⟨j,rfl⟩;exact ⟨productDyad u v j,⟨j,rfl⟩,rfl⟩

theorem productCode_rank_eq_dyad (u v:Fin 2→Fin 10→K):
    Module.finrank K (productCode u v)=Module.finrank K (productDyadSpan u v):=by
  have hrow:Module.finrank K (productCode u v)=(productArray u v).rank:=by
    rw [←Matrix.rank_transpose,←Matrix.finrank_range_mulVecLin,productArray_transpose_bank,bankMap_range]
    rfl
  have hcol:Module.finrank K (productDyadSpan u v)=(productArray u v).rank:=by
    rw [←Matrix.finrank_range_mulVecLin,productArray_bank,bankMap_range,←productDyadSpan_map_flatten]
    exact (Submodule.equivMapOfInjective _ pairFlatten.injective _).finrank_eq
  rw [hrow,hcol]

#print axioms productArray_transpose_bank
#print axioms productArray_bank
#print axioms productCode_rank_eq_dyad
end M3TwoTriangle
