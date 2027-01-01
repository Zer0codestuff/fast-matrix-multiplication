import TwoTriangleGroupPlanes

/-! Exact four-coordinate linear chart of the homogeneous group
double plane. X,Y,K,Z are independent even at pure first/second
directions. The corrected double-top map ignores Y and K and retains
the mixed shear in its bottom-right entry. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K]

def planeMatrix (θ η:Fin 2→K) (z:Fin 4→K):Mat3 K:=
  !![θ 0*z 1,θ 0*(z 1-η 0*z 3),θ 0*η 1*z 3;
     z 0,z 0-η 0*z 2,η 1*z 2;
     θ 1*z 1,θ 1*(z 1-η 0*z 3),θ 1*η 1*z 3]

def planeMatrixLin (θ η:Fin 2→K):(Fin 4→K)→ₗ[K]Mat3 K where
  toFun:=planeMatrix θ η
  map_add' x y:=by ext i j;fin_cases i <;>fin_cases j <;>simp [planeMatrix,Matrix.add_apply,Pi.add_apply] <;>ring
  map_smul' c x:=by ext i j;fin_cases i <;>fin_cases j <;>
    simp [planeMatrix,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul] <;>ring

theorem planeMatrix_expansion (θ η:Fin 2→K) (z:Fin 4→K):
    planeMatrix θ η z=
      dyad ![0,1,0] (z 0 • (![1,1,0]:Vec3 K)+z 2 • (![0,-η 0,η 1]:Vec3 K))+
      dyad ![θ 0,0,θ 1] (z 1 • (![1,1,0]:Vec3 K)+z 3 • (![0,-η 0,η 1]:Vec3 K)):=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [planeMatrix,dyad,Matrix.vecMulVec_apply,Matrix.add_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>ring <;>simp

theorem planeMatrix_image_mem (θ η:Fin 2→K) (z:Fin 4→K):
    planeMatrix θ η z∈groupDoublePlane θ η:=by
  rw [planeMatrix_expansion]
  apply Submodule.add_mem
  · apply dyad_group_plane
    · exact Submodule.subset_span (by simp)
    · apply Submodule.add_mem <;>exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · apply dyad_group_plane
    · exact Submodule.subset_span (by simp)
    · apply Submodule.add_mem <;>exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

theorem groupDoublePlane_le_image (θ η:Fin 2→K) (hθ:θ≠0):
    groupDoublePlane θ η≤(planeMatrixLin θ η).range:=by
  classical
  intro B hB
  let t:Vec3 K:=![θ 0,0,θ 1]
  have ht:t≠0:=by
    intro hz;apply hθ;funext i;fin_cases i
    · simpa [t] using congrFun hz (0:Fin 3)
    · simpa [t] using congrFun hz (2:Fin 3)
  obtain ⟨p,hp⟩:=Function.ne_iff.mp ht
  change t p≠0 at hp
  have hp1:p≠1:=by intro he;subst p;exact hp rfl
  have hunit:(![0,1,0]:Vec3 K) p=0:=by fin_cases p <;>simp_all
  let a:=B.row 1
  let b:Vec3 K:=(t p)⁻¹ • B.row p
  have ha:a∈groupRowPlane η:=hB.2 1
  have hb:b∈groupRowPlane η:=Submodule.smul_mem _ _ (hB.2 p)
  have he:∀j:Fin 3,B.col j=a j • (![0,1,0]:Vec3 K)+b j • t:=by
    intro j
    obtain ⟨c,d,hcd⟩:=Submodule.mem_span_pair.mp (hB.1 j)
    have hc:c=a j:=by
      have hh:=congrFun hcd (1:Fin 3)
      simpa [a,t,Matrix.col,Matrix.row,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using hh
    have hd:d=b j:=by
      have hh:=congrFun hcd p
      change c*(![0,1,0]:Vec3 K) p+d*t p=B p j at hh
      rw [hunit,mul_zero,zero_add] at hh
      change d=(t p)⁻¹*B p j
      apply mul_right_cancel₀ hp
      rw [hh];field_simp [hp]
    rw [←hc,←hd]
    exact hcd.symm
  obtain ⟨X,V,hX⟩:=Submodule.mem_span_pair.mp ha
  obtain ⟨Y,Z,hY⟩:=Submodule.mem_span_pair.mp hb
  refine ⟨![X,Y,V,Z],?_⟩
  change planeMatrix θ η ![X,Y,V,Z]=B
  rw [planeMatrix_expansion]
  change dyad ![0,1,0] (X • (![1,1,0]:Vec3 K)+V • (![0,-η 0,η 1]:Vec3 K))+
    dyad t (Y • (![1,1,0]:Vec3 K)+Z • (![0,-η 0,η 1]:Vec3 K))=B
  rw [hX,hY]
  ext i j
  have hh:=congrFun (he j) i
  simp only [dyad,Matrix.vecMulVec_apply,Matrix.col,Matrix.transpose_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.add_apply] at hh ⊢
  linear_combination -hh

theorem groupDoublePlane_eq_image (θ η:Fin 2→K) (hθ:θ≠0):
    groupDoublePlane θ η=(planeMatrixLin θ η).range:=by
  apply le_antisymm (groupDoublePlane_le_image θ η hθ)
  rintro B ⟨z,rfl⟩
  exact planeMatrix_image_mem θ η z

theorem groupDoublePlane_dim_le (θ η:Fin 2→K) (hθ:θ≠0):
    Module.finrank K (groupDoublePlane θ η)≤4:=by
  rw [groupDoublePlane_eq_image θ η hθ]
  have h:=LinearMap.finrank_range_le (planeMatrixLin θ η)
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using h

theorem planeMatrixLin_injective (θ η:Fin 2→K) (hθ:θ≠0) (hη:η≠0):
    Function.Injective (planeMatrixLin θ η):=by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  change planeMatrix θ η z=0 at hz
  have hX:z 0=0:=by simpa [planeMatrix] using congrFun (congrFun hz (1:Fin 3)) (0:Fin 3)
  have hK0:η 0*z 2=0:=by
    have he:=congrFun (congrFun hz (1:Fin 3)) (1:Fin 3)
    simpa [planeMatrix,hX] using he
  have hK1:η 1*z 2=0:=by simpa [planeMatrix] using congrFun (congrFun hz (1:Fin 3)) (2:Fin 3)
  have hK:z 2=0:=by
    by_contra hn
    apply hη
    funext j
    fin_cases j
    · exact (mul_eq_zero.mp hK0).resolve_right hn
    · exact (mul_eq_zero.mp hK1).resolve_right hn
  have hY0:θ 0*z 1=0:=by simpa [planeMatrix] using congrFun (congrFun hz (0:Fin 3)) (0:Fin 3)
  have hY1:θ 1*z 1=0:=by simpa [planeMatrix] using congrFun (congrFun hz (2:Fin 3)) (0:Fin 3)
  have hY:z 1=0:=by
    by_contra hn
    apply hθ;funext j;fin_cases j
    · exact (mul_eq_zero.mp hY0).resolve_right hn
    · exact (mul_eq_zero.mp hY1).resolve_right hn
  obtain ⟨i,hi⟩:=Function.ne_iff.mp hθ
  obtain ⟨j,hj⟩:=Function.ne_iff.mp hη
  have hZ:z 3=0:=by
    by_contra hn
    fin_cases i <;>fin_cases j
    · have he:=congrFun (congrFun hz (0:Fin 3)) (1:Fin 3)
      exact mul_ne_zero hi (neg_ne_zero.mpr (mul_ne_zero hj hn)) (by simpa [planeMatrix,hY] using he)
    · have he:=congrFun (congrFun hz (0:Fin 3)) (2:Fin 3)
      exact mul_ne_zero (mul_ne_zero hi hj) hn (by simpa [planeMatrix] using he)
    · have he:=congrFun (congrFun hz (2:Fin 3)) (1:Fin 3)
      exact mul_ne_zero hi (neg_ne_zero.mpr (mul_ne_zero hj hn)) (by simpa [planeMatrix,hY] using he)
    · have he:=congrFun (congrFun hz (2:Fin 3)) (2:Fin 3)
      exact mul_ne_zero (mul_ne_zero hi hj) hn (by simpa [planeMatrix] using he)
  funext j;fin_cases j <;>assumption

theorem groupDoublePlane_dim (θ η:Fin 2→K) (hθ:θ≠0) (hη:η≠0):
    Module.finrank K (groupDoublePlane θ η)=4:=by
  rw [groupDoublePlane_eq_image θ η hθ,LinearMap.finrank_range_of_inj (planeMatrixLin_injective θ η hθ hη),
    Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

theorem doubleTop_planeMatrix (s t:K) (θ η:Fin 2→K) (z:Fin 4→K):
    M3Foundation.TwoTriangle.doubleTop s t (planeMatrix θ η z)=
      !![-z 0,z 0+η 0*(θ 0+s*θ 1)*z 3;
         z 0+θ 0*(η 0-t*η 1)*z 3,
         -z 0-(θ 0*η 0+s*t*θ 1*η 1)*z 3]:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [M3Foundation.TwoTriangle.doubleTop,planeMatrix] <;>ring

#print axioms groupDoublePlane_eq_image
#print axioms planeMatrixLin_injective
#print axioms groupDoublePlane_dim
#print axioms doubleTop_planeMatrix
end M3TwoTriangle
