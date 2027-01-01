import GaleXDimension

/-! The four homogeneous plane coordinates are genuinely independent.
Projection to the three physical corner coordinates loses at most
one dimension, namely pure Z. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Native M3Conductor
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

def cornerCoord (ell q:Vec3 K):Mat3 K→ₗ[K](Fin 3→K) where
  toFun B:=![B 1 0,dotProduct ell (B.col 0),dotProduct (B.row 1) q]
  map_add' B C:=by
    funext j;fin_cases j <;>simp [Matrix.add_apply,Matrix.col,Matrix.row,Pi.add_apply,
      dotProduct,Finset.sum_add_distrib,mul_add,add_mul]
  map_smul' t B:=by
    funext j;fin_cases j <;>simp [Matrix.smul_apply,Matrix.col,Matrix.row,Pi.smul_apply,
      smul_eq_mul,dotProduct,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]

def fourthCoord (ell q:Vec3 K):Mat3 K→ₗ[K]K where
  toFun B:=dotProduct ell (B.mulVec q)
  map_add' B C:=by
    simp [Matrix.add_mulVec,dotProduct_add]
  map_smul' t B:=by
    simp [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]

def allPlaneCoord (ell q:Vec3 K):Mat3 K→ₗ[K](Fin 4→K) where
  toFun B:=![cornerCoord ell q B 0,cornerCoord ell q B 1,cornerCoord ell q B 2,fourthCoord ell q B]
  map_add' B C:=by funext j;fin_cases j <;>simp [map_add,Pi.add_apply]
  map_smul' t B:=by funext j;fin_cases j <;>simp [map_smul,Pi.smul_apply]

theorem fourth_plane_probe (θ η:Fin 2→K) (z:Fin 4→K) (ell q:Vec3 K)
    (hℓ₀:ell 1=0) (hℓ₁:dotProduct ell ![θ 0,0,θ 1]=1)
    (hq₀:q 0+q 1=0) (hq₁:dotProduct (![0,-η 0,η 1]:Vec3 K) q=1):
    fourthCoord ell q (planeMatrix θ η z)=z 3:=by
  have he:fourthCoord ell q (planeMatrix θ η z)=
    ell 1*(z 0*(q 0+q 1)+z 2*dotProduct (![0,-η 0,η 1]:Vec3 K) q)+
      dotProduct ell ![θ 0,0,θ 1]*(z 1*(q 0+q 1)+z 3*dotProduct (![0,-η 0,η 1]:Vec3 K) q):=by
    simp [fourthCoord,planeMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;>ring
  rw [he,hℓ₀,hℓ₁,hq₀,hq₁]
  ring

theorem allPlaneCoord_inverse (θ η:Fin 2→K) (z:Fin 4→K) (ell q:Vec3 K)
    (hℓ₀:ell 1=0) (hℓ₁:dotProduct ell ![θ 0,0,θ 1]=1)
    (hq₀:q 0+q 1=0) (hq₁:dotProduct (![0,-η 0,η 1]:Vec3 K) q=1):
    allPlaneCoord ell q (planeMatrix θ η z)=z:=by
  funext j
  fin_cases j
  · rfl
  · exact plane_col_probe θ η z ell hℓ₀ hℓ₁
  · exact plane_row_probe θ η z q hq₀ hq₁
  · exact fourth_plane_probe θ η z ell q hℓ₀ hℓ₁ hq₀ hq₁

theorem allPlaneCoord_injOn (θ η:Fin 2→K) (hθ:θ≠0) (ell q:Vec3 K)
    (hℓ₀:ell 1=0) (hℓ₁:dotProduct ell ![θ 0,0,θ 1]=1)
    (hq₀:q 0+q 1=0) (hq₁:dotProduct (![0,-η 0,η 1]:Vec3 K) q=1):
    Set.InjOn (allPlaneCoord ell q) (groupDoublePlane θ η) :=by
  intro B hB C hC he
  rw [groupDoublePlane_eq_image θ η hθ] at hB hC
  obtain ⟨z,rfl⟩:=hB
  obtain ⟨w,rfl⟩:=hC
  change allPlaneCoord ell q (planeMatrix θ η z)=allPlaneCoord ell q (planeMatrix θ η w) at he
  rw [allPlaneCoord_inverse θ η z ell q hℓ₀ hℓ₁ hq₀ hq₁,
    allPlaneCoord_inverse θ η w ell q hℓ₀ hℓ₁ hq₀ hq₁] at he
  rw [he]

def cornerProjection:(Fin 4→K)→ₗ[K](Fin 3→K) where
  toFun z:=![z 0,z 1,z 2]
  map_add' x y:=by funext j;fin_cases j <;>rfl
  map_smul' t x:=by funext j;fin_cases j <;>rfl

theorem cornerProjection_surjective:Function.Surjective (cornerProjection (K:=K)):=by
  intro y
  refine ⟨![y 0,y 1,y 2,0],?_⟩
  funext j;fin_cases j <;>rfl

theorem cornerProjection_ker_one:Module.finrank K (cornerProjection (K:=K)).ker=1:=by
  have h:=LinearMap.finrank_range_add_finrank_ker (cornerProjection (K:=K))
  rw [LinearMap.range_eq_top.mpr cornerProjection_surjective,finrank_top,
    Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin,Fintype.card_fin] at h
  omega

variable {X:Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]

theorem cornerProjection_rank_lower (L:X→ₗ[K](Fin 4→K)) (hL:Function.Injective L):
    Module.finrank K X≤Module.finrank K (cornerProjection.comp L).range+1:=by
  let F:=cornerProjection.comp L
  have hle:F.ker.map L≤cornerProjection.ker:=by
    rintro z ⟨x,hx,rfl⟩
    exact hx
  have he:=(Submodule.equivMapOfInjective L hL F.ker).finrank_eq
  have hk:=Submodule.finrank_mono hle
  rw [←he,cornerProjection_ker_one] at hk
  have hr:=LinearMap.finrank_range_add_finrank_ker F
  exact hr.symm.le.trans (Nat.add_le_add_left hk _)

theorem physical_corner_rank_lower (L:X→ₗ[K]Mat3 K) (hL:Function.Injective L)
    (θ η:Fin 2→K) (hθ:θ≠0) (himg:∀x,L x∈groupDoublePlane θ η)
    (ell q:Vec3 K) (hℓ₀:ell 1=0) (hℓ₁:dotProduct ell ![θ 0,0,θ 1]=1)
    (hq₀:q 0+q 1=0) (hq₁:dotProduct (![0,-η 0,η 1]:Vec3 K) q=1):
    Module.finrank K X≤Module.finrank K ((cornerCoord ell q).comp L).range+1:=by
  have hi:Function.Injective ((allPlaneCoord ell q).comp L):=by
    intro x y he
    apply hL
    exact allPlaneCoord_injOn θ η hθ ell q hℓ₀ hℓ₁ hq₀ hq₁ (himg x) (himg y) he
  have he:cornerProjection.comp ((allPlaneCoord ell q).comp L)=(cornerCoord ell q).comp L:=by
    ext x j;fin_cases j <;>rfl
  have hh:Module.finrank K X≤Module.finrank K (cornerProjection.comp ((allPlaneCoord ell q).comp L)).range+1:=
    cornerProjection_rank_lower ((allPlaneCoord ell q).comp L) hi
  rw [he] at hh
  exact hh

#print axioms allPlaneCoord_inverse
#print axioms allPlaneCoord_injOn
#print axioms physical_corner_rank_lower
end M3TwoTriangle
