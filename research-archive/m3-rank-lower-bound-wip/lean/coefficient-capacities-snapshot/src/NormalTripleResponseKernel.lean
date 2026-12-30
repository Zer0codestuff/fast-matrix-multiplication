import NormalDoubleResponseBound
import NormalTripleReciprocity
/-! General adapted two projected response directions with an arbitrary
finite family of rank-one dual normal complements. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native M3Pointcap
variable {K J:Type*} [Field K] [Fintype J] [DecidableEq J]

theorem NormalComplement.projectedAny
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=J) N)
    (theta r:Fin 3→K) (C:Matrix (Fin 3) (Fin 3) K) :
    (dotLin r).comp (D.adjustedTwo theta C)=
      tracePairMap (dotProduct r theta • C-
        ∑ j,dotProduct (D.s j) theta •
          Matrix.vecMulVec (C.mulVec (D.a j)) (Matrix.vecMul r (D.basis j).val)) := by
  rw [D.adjustedTwo_apply,LinearMap.comp_sub,map_sub,map_sum,map_smul]
  have he:(dotLin r).comp (∑ j,D.correction C theta j)=∑ j,(dotLin r).comp (D.correction C theta j):=by
    apply LinearMap.ext; intro X
    simp [LinearMap.comp_apply,LinearMap.sum_apply,map_sum]
  rw [he]
  congr 1
  · apply LinearMap.ext
    intro X
    change dotProduct r (tracePairLin C X • theta)=dotProduct r theta*tracePairLin C X
    rw [dotProduct_smul,smul_eq_mul,mul_comm]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [D.correctionTwo_rowproj,map_smul]
    rfl

def normalPairKernelCoordinates
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=J) N)
    (eta:Fin 3→K) (theta:Fin 2→Fin 3→K)
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) :
    (normalPairCombined D eta theta E).ker→ₗ[K](J→Fin 3→K) where
  toFun x j:=(dotProduct (D.s j) (theta 0) • x.val.2.1.val+
    dotProduct (D.s j) (theta 1) • x.val.2.2.val).mulVec (D.a j)
  map_add' x y:=by
    funext j
    simp only [Submodule.coe_add,Prod.snd_add,Prod.fst_add,smul_add,Matrix.add_mulVec,Pi.add_apply]
    abel
  map_smul' c x:=by
    funext j
    change (dotProduct (D.s j) (theta 0) • c • x.val.2.1.val+dotProduct (D.s j) (theta 1) • c • x.val.2.2.val).mulVec (D.a j)=
      c • (dotProduct (D.s j) (theta 0) • x.val.2.1.val+dotProduct (D.s j) (theta 1) • x.val.2.2.val).mulVec (D.a j)
    rw [smul_comm (dotProduct (D.s j) (theta 0)) c,smul_comm (dotProduct (D.s j) (theta 1)) c,← smul_add,Matrix.smul_mulVec]

theorem normal_pair_kernel_equations_any
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=J) N)
    (eta:Fin 3→K) (theta r:Fin 2→Fin 3→K)
    (hη:∀ j,dotProduct (r j) eta=0)
    (hdual:∀ j k,dotProduct (r j) (theta k)=if j=k then 1 else 0)
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (x:(normalPairCombined D eta theta E).ker) :
    ∀ k:Fin 2, (if k=0 then x.val.2.1.val else x.val.2.2.val)=
      ∑ j,Matrix.vecMulVec (normalPairKernelCoordinates D eta theta E x j) (Matrix.vecMul (r k) (D.basis j).val) := by
  intro k
  let C1:=x.val.2.1.val
  let C2:=x.val.2.2.val
  let Z1:=∑ j,dotProduct (D.s j) (theta 0) • Matrix.vecMulVec (C1.mulVec (D.a j)) (Matrix.vecMul (r k) (D.basis j).val)
  let Z2:=∑ j,dotProduct (D.s j) (theta 1) • Matrix.vecMulVec (C2.mulVec (D.a j)) (Matrix.vecMul (r k) (D.basis j).val)
  have he:=congrArg (fun f:Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 3→K)=>(dotLin (r k)).comp f)
    (LinearMap.mem_ker.mp x.property)
  change (dotLin (r k)).comp
      (physicalRankMap x.val.1 eta+D.adjustedTwo (theta 0) C1+D.adjustedTwo (theta 1) C2)=_ at he
  have hz : (dotLin (r k)).comp (physicalRankMap x.val.1 eta)=0:=by
    apply LinearMap.ext
    intro X
    change dotProduct (r k) (tracePairLin x.val.1 X • eta)=0
    rw [dotProduct_smul,hη,smul_zero]
  simp only [LinearMap.comp_add,hz,zero_add,LinearMap.comp_zero,D.projectedAny,← map_add,hdual] at he
  have hzero:=tracePairMap_injective (he.trans (map_zero (tracePairMap (K:=K))).symm)
  change ((if k=0 then 1 else 0) • C1-Z1)+((if k=1 then 1 else 0) • C2-Z2)=0 at hzero
  have heq : (∑ j,Matrix.vecMulVec (normalPairKernelCoordinates D eta theta E x j) (Matrix.vecMul (r k) (D.basis j).val))=Z1+Z2:=by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ext p q
    change (((dotProduct (D.s j) (theta 0) • C1+
      dotProduct (D.s j) (theta 1) • C2).mulVec (D.a j)) p)*_ = _
    simp [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_apply,Matrix.smul_apply,Matrix.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [heq]
  by_cases hk:k=0
  · subst k
    rw [if_pos rfl,if_neg (by decide : (0:Fin 2)≠1),one_smul,zero_smul] at hzero
    rw [if_pos rfl]
    apply sub_eq_zero.mp
    change C1-(Z1+Z2)=0
    convert hzero using 1 <;> abel
  · have hk1:k=1:=by omega
    subst k
    rw [if_neg (by decide : (1:Fin 2)≠0),if_pos rfl,zero_smul,one_smul] at hzero
    rw [if_neg (by decide : (1:Fin 2)≠0)]
    apply sub_eq_zero.mp
    change C2-(Z1+Z2)=0
    convert hzero using 1 <;> abel

theorem normal_pair_kernel_coordinates_injective
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=J) N)
    (eta:Fin 3→K) (theta r:Fin 2→Fin 3→K) (heta:eta≠0)
    (hη:∀ j,dotProduct (r j) eta=0)
    (hdual:∀ j k,dotProduct (r j) (theta k)=if j=k then 1 else 0)
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) :
    Function.Injective (normalPairKernelCoordinates D eta theta E) := by
  intro x y he
  have hxy(j:J):normalPairKernelCoordinates D eta theta E x j=normalPairKernelCoordinates D eta theta E y j:=congrFun he j
  have hx:=normal_pair_kernel_equations_any D eta theta r hη hdual E x
  have hy:=normal_pair_kernel_equations_any D eta theta r hη hdual E y
  have hC0:x.val.2.1.val=y.val.2.1.val:=by
    have hl:=hx 0
    have hr:=hy 0
    rw [if_pos rfl] at hl hr
    simp_rw [hxy] at hl
    exact hl.trans hr.symm
  have hC1:x.val.2.2.val=y.val.2.2.val:=by
    have hl:=hx 1
    have hr:=hy 1
    rw [if_neg (by decide : (1:Fin 2)≠0)] at hl hr
    simp_rw [hxy] at hl
    exact hl.trans hr.symm
  have hx0:=LinearMap.mem_ker.mp x.property
  have hy0:=LinearMap.mem_ker.mp y.property
  change physicalRankMap x.val.1 eta+D.adjustedTwo (theta 0) x.val.2.1.val+
    D.adjustedTwo (theta 1) x.val.2.2.val=0 at hx0
  change physicalRankMap y.val.1 eta+D.adjustedTwo (theta 0) y.val.2.1.val+
    D.adjustedTwo (theta 1) y.val.2.2.val=0 at hy0
  rw [hC0,hC1] at hx0
  have hf:physicalRankMap x.val.1 eta=physicalRankMap y.val.1 eta:=
    add_right_cancel (add_right_cancel (hx0.trans hy0.symm))
  have hz:physicalRankMap (x.val.1-y.val.1) eta=0:=by
    change physicalRankMapLin eta (x.val.1-y.val.1)=0
    rw [map_sub]
    exact sub_eq_zero.mpr hf
  have hC2:=sub_eq_zero.mp (physicalRankMap_zero_of_nonzero_eta eta heta _ hz)
  apply Subtype.ext
  exact Prod.ext hC2 (Prod.ext (Subtype.ext hC0) (Subtype.ext hC1))

theorem normal_pair_response_dimension_any
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)} (D:NormalComplement (J:=J) N)
    (eta:Fin 3→K) (theta r:Fin 2→Fin 3→K) (heta:eta≠0)
    (hη:∀ j,dotProduct (r j) eta=0)
    (hdual:∀ j k,dotProduct (r j) (theta k)=if j=k then 1 else 0)
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (L:Submodule K (Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 3→K)))
    (hEta:∀ C,physicalRankMap C eta∈L)
    (hE:∀ C∈E,∀ ξ,D.adjustedTwo ξ C∈L) :
    9+2*Module.finrank K E≤Module.finrank K L+Fintype.card J*3 := by
  let F:=normalPairCombined D eta theta E
  have hF:F.range≤L:=by
    rintro y ⟨x,rfl⟩
    exact L.add_mem (L.add_mem (hEta x.1) (hE x.2.1.val x.2.1.property (theta 0)))
      (hE x.2.2.val x.2.2.property (theta 1))
  have hk:=LinearMap.finrank_le_finrank_of_injective (normal_pair_kernel_coordinates_injective D eta theta r heta hη hdual E)
  change Module.finrank K F.ker≤_ at hk
  rw [Module.finrank_pi_fintype,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hk
  simp [Finset.sum_const] at hk
  have hr:=Submodule.finrank_mono hF
  have hd:=LinearMap.finrank_range_add_finrank_ker F
  simp only [Module.finrank_prod,Module.finrank_matrix,Module.finrank_self,mul_one,Fintype.card_fin] at hd
  omega

#print axioms normal_pair_kernel_equations_any
#print axioms normal_pair_response_dimension_any
end M3Foundation
