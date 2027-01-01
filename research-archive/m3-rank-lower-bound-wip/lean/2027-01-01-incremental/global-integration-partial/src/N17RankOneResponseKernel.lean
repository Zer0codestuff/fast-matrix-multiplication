import N17UniqueNormal
set_option maxHeartbeats 600000

/-! Small independent response identities for the rank-one-factor
exclusion. The physical response is used only in the final determinant
step, avoiding elaboration of a large dependent local context. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K J:Type*} [Field K] [IsAlgClosed K] [Fintype J] [DecidableEq J]

theorem n17_always_rankOne_product
    (L:Submodule K (MatThree K))
    (P:L→ₗ[K] Matrix (Fin 3) (Fin 2) K) (coord:L≃ₗ[K](J→K))
    (ell:J→Matrix (Fin 2) (Fin 3) K) (j:J)
    (hLow:∀ X:L,(coord X j • (1:MatThree K)-P X*ell j).rank≤1) :
    (ell j).rank=2 ∧ ∀ X:L,ell j*P X=coord X j • (1:Matrix (Fin 2) (Fin 2) K) := by
  classical
  let X0:=coord.symm (Pi.single j 1)
  have h0:coord X0 j=1 := by simp [X0]
  have h01:coord X0 j≠0:=by rw [h0];exact one_ne_zero
  have hEq(X:L)(hX:coord X j≠0):ell j*P X=coord X j • (1:Matrix (Fin 2) (Fin 2) K) := by
    have hr:(coord X j • (1:MatThree K)-P X*ell j).rank≤1:=hLow X
    exact (shift_rank_one_response_product (P X) (ell j) (coord X j) hX hr).2.2
  have he2:(ell j).rank=2 := by
    have hr:(coord X0 j • (1:MatThree K)-P X0*ell j).rank≤1:=hLow X0
    exact (shift_rank_one_response_product (P X0) (ell j) (coord X0 j) h01 hr).2.1
  have hAll(X:L):ell j*P X=coord X j • (1:Matrix (Fin 2) (Fin 2) K) := by
    by_cases h:coord X j=0
    · have hAdd:coord (X+X0) j≠0 := by simp [h,h0]
      have hh:=hEq (X+X0) hAdd
      rw [map_add,Matrix.mul_add,map_add,Pi.add_apply,h,zero_add,hEq X0 h01] at hh
      rw [h,zero_smul]
      exact add_eq_right.mp hh
    · exact hEq X h
  exact ⟨he2,hAll⟩

theorem n17_rankOne_response_has_kernel
    (L:Submodule K (MatThree K)) (hL:Module.finrank K L=4)
    (P:L→ₗ[K] Matrix (Fin 3) (Fin 2) K) (coord:L≃ₗ[K](J→K))
    (ell:J→Matrix (Fin 2) (Fin 3) K) (j:J) (he2:(ell j).rank=2)
    (hAll:∀ X:L,ell j*P X=coord X j • (1:Matrix (Fin 2) (Fin 2) K)) :
    ∃ X:L,X≠0 ∧ P X=0 := by
  classical
  let tau:Module.Dual K L:=(LinearMap.proj j).comp coord.toLinearMap
  let H:=tau.ker
  let R:Submodule K (Fin 3→K):=(ell j).mulVecLin.ker
  have hR:Module.finrank K R=1 := by
    have h:=(ell j).mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin,he2,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
    change 2+Module.finrank K R=3 at h
    omega
  let f:H→ₗ[K]Matrix (Fin 3) (Fin 2) K:=P.domRestrict H
  have hRange:f.range≤columnBank R := by
    rintro _ ⟨X,rfl⟩ q
    have hzero:coord X.val j=0:=X.property
    have hh:=hAll X.val
    rw [hzero,zero_smul] at hh
    change (fun p=>P X.val p q)∈(ell j).mulVecLin.ker
    apply LinearMap.mem_ker.mpr
    change (ell j).mulVec (fun p=>P X.val p q)=0
    funext p
    have h:=congrFun (congrFun hh p) q
    simpa [Matrix.mul_apply,Matrix.mulVec,dotProduct] using h
  have hRangeDim:=Submodule.finrank_mono hRange
  rw [columnBank_finrank,hR,Fintype.card_fin] at hRangeDim
  have hH:3≤Module.finrank K H := by
    have h:=tau.finrank_range_add_finrank_ker
    have hm:=Submodule.finrank_le tau.range
    rw [Module.finrank_self] at hm
    change Module.finrank K tau.range+Module.finrank K H=Module.finrank K L at h
    rw [hL] at h
    omega
  have hker:f.ker≠⊥ := by
    intro h
    have hinj:Function.Injective f := by
      intro x y he
      have hsub:f (x-y)=0:=(f.map_sub x y).trans (sub_eq_zero.mpr he)
      have hh:x-y∈f.ker:=hsub
      rw [h,Submodule.mem_bot] at hh
      exact sub_eq_zero.mp hh
    have hdim:Module.finrank K f.range=Module.finrank K H:=LinearMap.finrank_range_of_inj hinj
    change Module.finrank K f.range≤1*2 at hRangeDim
    omega
  obtain ⟨X,hXker,hX0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨X.val,fun he=>hX0 (Subtype.ext he),hXker⟩

set_option pp.fullNames true
#print axioms n17_always_rankOne_product
#print axioms n17_rankOne_response_has_kernel
end M3Integration
