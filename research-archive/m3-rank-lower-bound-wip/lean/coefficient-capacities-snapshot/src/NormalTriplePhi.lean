import NormalTriplePhysical
/-! Exact two-output projected response map of the original
codimension-three normal proof; its kernel controls saturation. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native M3Pointcap
variable {K J : Type*} [Field K] [Fintype J] [DecidableEq J]

def normalPhiX
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=J) N)
    (theta:Fin 2→Fin 3→K) (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) :
    (E×E)→ₗ[K](J→Fin 3→K) where
  toFun x j:=(dotProduct (D.s j) (theta 0) • x.1.val+
    dotProduct (D.s j) (theta 1) • x.2.val).mulVec (D.a j)
  map_add' x y:=by
    funext j
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,smul_add,Matrix.add_mulVec,Pi.add_apply]
    abel
  map_smul' c x:=by
    funext j
    change (dotProduct (D.s j) (theta 0) • c • x.1.val+dotProduct (D.s j) (theta 1) • c • x.2.val).mulVec (D.a j)=
      c • (dotProduct (D.s j) (theta 0) • x.1.val+dotProduct (D.s j) (theta 1) • x.2.val).mulVec (D.a j)
    rw [smul_comm (dotProduct (D.s j) (theta 0)) c,smul_comm (dotProduct (D.s j) (theta 1)) c,← smul_add,Matrix.smul_mulVec]

noncomputable def normalPhi
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=J) N)
    (theta r:Fin 2→Fin 3→K) (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) :
    (E×E)→ₗ[K](Fin 2→Matrix (Fin 3) (Fin 3) K) where
  toFun x k:=(if k=0 then x.1.val else x.2.val)-
    ∑ j,Matrix.vecMulVec (normalPhiX D theta E x j) (Matrix.vecMul (r k) (D.basis j).val)
  map_add' x y:=by
    funext k
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,Pi.add_apply,Matrix.add_vecMulVec,Finset.sum_add_distrib]
    by_cases h:k=0 <;> simp only [h,if_true,if_false] <;> abel
  map_smul' c x:=by
    funext k
    change (if k=0 then c • x.1.val else c • x.2.val)-
      (∑ j,Matrix.vecMulVec (normalPhiX D theta E (c • x) j) (Matrix.vecMul (r k) (D.basis j).val))=
      c • ((if k=0 then x.1.val else x.2.val)-∑ j,Matrix.vecMulVec (normalPhiX D theta E x j) (Matrix.vecMul (r k) (D.basis j).val))
    simp only [map_smul,Pi.smul_apply,← Matrix.smul_vecMulVec,← Finset.smul_sum,smul_sub]
    by_cases h:k=0 <;> simp [h, Finset.smul_sum]

theorem normalPhiX_ker_injective
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=J) N)
    (theta r:Fin 2→Fin 3→K) (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) :
    Function.Injective ((normalPhiX D theta E).domRestrict (normalPhi D theta r E).ker) := by
  intro x y he
  have hh(j:J):normalPhiX D theta E x.val j=normalPhiX D theta E y.val j:=congrFun he j
  have hx:=LinearMap.mem_ker.mp x.property
  have hy:=LinearMap.mem_ker.mp y.property
  have hx0:=congrFun hx 0
  have hx1:=congrFun hx 1
  have hy0:=congrFun hy 0
  have hy1:=congrFun hy 1
  change x.val.1.val-∑ j,Matrix.vecMulVec (normalPhiX D theta E x.val j) (Matrix.vecMul (r 0) (D.basis j).val)=0 at hx0
  change x.val.2.val-∑ j,Matrix.vecMulVec (normalPhiX D theta E x.val j) (Matrix.vecMul (r 1) (D.basis j).val)=0 at hx1
  change y.val.1.val-∑ j,Matrix.vecMulVec (normalPhiX D theta E y.val j) (Matrix.vecMul (r 0) (D.basis j).val)=0 at hy0
  change y.val.2.val-∑ j,Matrix.vecMulVec (normalPhiX D theta E y.val j) (Matrix.vecMul (r 1) (D.basis j).val)=0 at hy1
  simp_rw [hh] at hx0 hx1
  apply Subtype.ext
  exact Prod.ext (Subtype.ext ((sub_eq_zero.mp hx0).trans (sub_eq_zero.mp hy0).symm))
    (Subtype.ext ((sub_eq_zero.mp hx1).trans (sub_eq_zero.mp hy1).symm))

def tracePairVector : (Fin 2→Matrix (Fin 3) (Fin 3) K)→ₗ[K]
    Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 2→K) where
  toFun f:=LinearMap.pi (fun k=>tracePairLin (f k))
  map_add' f g:=by
    apply LinearMap.ext
    intro X
    funext k
    change tracePairMap (f k+g k) X=tracePairMap (f k) X+tracePairMap (g k) X
    rw [map_add,LinearMap.add_apply]
  map_smul' a f:=by
    apply LinearMap.ext
    intro X
    funext k
    change tracePairMap (a • f k) X=a • tracePairMap (f k) X
    rw [map_smul,LinearMap.smul_apply]

theorem tracePairVector_injective : Function.Injective (tracePairVector (K:=K)) := by
  intro f g he
  funext k
  apply tracePairLin_injective
  apply LinearMap.ext
  intro X
  exact congrFun (LinearMap.congr_fun he X) k

def responseProject (r:Fin 2→Fin 3→K) :
    (Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 3→K))→ₗ[K]
    Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 2→K) where
  toFun F:=(LinearMap.pi (fun k=>dotLin (r k))).comp F
  map_add' F G:=LinearMap.comp_add _ _ _
  map_smul' a F:=LinearMap.comp_smul _ _ _

theorem normalPhi_projected
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=J) N)
    (theta r:Fin 2→Fin 3→K)
    (hdual:∀ j k,dotProduct (r j) (theta k)=if j=k then 1 else 0)
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) (x:E×E) :
    responseProject r (D.adjustedTwo (theta 0) x.1.val+D.adjustedTwo (theta 1) x.2.val)=
      tracePairVector (normalPhi D theta r E x) := by
  apply LinearMap.ext
  intro X
  funext k
  change ((dotLin (r k)).comp (D.adjustedTwo (theta 0) x.1.val+D.adjustedTwo (theta 1) x.2.val)) X=
    tracePairMap ((normalPhi D theta r E x) k) X
  rw [LinearMap.comp_add,D.projectedAny,D.projectedAny,← map_add,hdual,hdual]
  congr 1
  have heq : (∑ j,Matrix.vecMulVec (normalPhiX D theta E x j) (Matrix.vecMul (r k) (D.basis j).val)) =
    (∑ j,dotProduct (D.s j) (theta 0) • Matrix.vecMulVec (x.1.val.mulVec (D.a j)) (Matrix.vecMul (r k) (D.basis j).val))+
    (∑ j,dotProduct (D.s j) (theta 1) • Matrix.vecMulVec (x.2.val.mulVec (D.a j)) (Matrix.vecMul (r k) (D.basis j).val)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ext p q
    change (((dotProduct (D.s j) (theta 0) • x.1.val +
      dotProduct (D.s j) (theta 1) • x.2.val).mulVec (D.a j)) p)*_ = _
    simp [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_apply,Matrix.smul_apply,Matrix.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  congr 1
  change _=(if k=0 then x.1.val else x.2.val)-_
  rw [heq]
  by_cases hk:k=0
  · subst k; simp; abel
  · have hk1:k=1:=by omega
    subst k; simp; abel

theorem responseProject_baseline_budget
    (eta:Fin 3→K) (heta:eta≠0) (r:Fin 2→Fin 3→K)
    (hη:∀ j,dotProduct (r j) eta=0)
    (L:Submodule K (Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 3→K)))
    (hEta:∀ C,physicalRankMap C eta∈L) :
    9+Module.finrank K (L.map (responseProject r))≤Module.finrank K L := by
  let F:Matrix (Fin 3) (Fin 3) K→ₗ[K]L:=(physicalRankMapLin eta).codRestrict L hEta
  have hF:Function.Injective F:=by
    intro C B he
    have hh:physicalRankMap C eta=physicalRankMap B eta:=congrArg Subtype.val he
    have hz:physicalRankMap (C-B) eta=0:=by
      change physicalRankMapLin eta (C-B)=0
      rw [map_sub]
      exact sub_eq_zero.mpr hh
    exact sub_eq_zero.mp (physicalRankMap_zero_of_nonzero_eta eta heta _ hz)
  let G: L→ₗ[K] _ := (responseProject r).comp L.subtype
  have hle:F.range≤G.ker:=by
    rintro _ ⟨C,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro X
    funext k
    change dotProduct (r k) (tracePairLin C X • eta)=0
    rw [dotProduct_smul,hη,smul_zero]
  have hk:=Submodule.finrank_mono hle
  have hdim:Module.finrank K F.range=9:=by
    rw [← (LinearEquiv.ofInjective F hF).finrank_eq]
    simp [Module.finrank_matrix]
  rw [hdim] at hk
  have he: G.range=L.map (responseProject r):=LinearMap.range_domRestrict _ _
  have hd:=LinearMap.finrank_range_add_finrank_ker (V:=↥L) (V₂:=Matrix (Fin 3) (Fin 3) K→ₗ[K] (Fin 2→K)) G
  rw [he] at hd
  omega

theorem normalPhi_projected_budget
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=J) N)
    (theta r:Fin 2→Fin 3→K)
    (hdual:∀ j k,dotProduct (r j) (theta k)=if j=k then 1 else 0)
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (L:Submodule K (Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 3→K)))
    (hE:∀ C∈E,∀ ξ,D.adjustedTwo ξ C∈L) :
    ((normalPhi D theta r E).range).map tracePairVector≤L.map (responseProject r) := by
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  refine ⟨D.adjustedTwo (theta 0) x.1.val+D.adjustedTwo (theta 1) x.2.val,?_,?_⟩
  · exact L.add_mem (hE _ x.1.property _) (hE _ x.2.property _)
  · exact normalPhi_projected D theta r hdual E x

#print axioms normalPhiX_ker_injective
#print axioms responseProject_baseline_budget
#print axioms normalPhi_projected_budget
end M3Foundation
