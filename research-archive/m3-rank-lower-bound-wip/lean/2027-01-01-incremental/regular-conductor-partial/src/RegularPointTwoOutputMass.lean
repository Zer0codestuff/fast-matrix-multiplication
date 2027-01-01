import RegularI5GroupLift
import DoublePlaneGlobal
/-! Native two-output mass for a fixed-column tester bank. Multiplying
by either of two independent output columns with the same nonzero
row evaluation gives two disjoint copies of the tester bank. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K:Type*} [Field K] [IsAlgClosed K] [Infinite K]

theorem pointBank_rowProbe_injective (E:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (v f:Fin 3→K) (hv:v≠0) (hf:dotProduct f v≠0) (hE:E≤pointBank v):
    Function.Injective ((rowApply f).domRestrict E):=by
  intro A B he
  apply Subtype.ext
  have hA:=hE A.property
  have hB:=hE B.property
  obtain ⟨r,hr⟩:=pointBank_outer_exists v A.val hA
  obtain ⟨s,hs⟩:=pointBank_outer_exists v B.val hB
  change Matrix.vecMul f A.val=Matrix.vecMul f B.val at he
  rw [hr,hs,Matrix.vecMul_vecMulVec,Matrix.vecMul_vecMulVec] at he
  have hrs:r=s:=by
    apply sub_eq_zero.mp
    have hh:dotProduct f v•(r-s)=0:=by rw [smul_sub,he,sub_self]
    exact (smul_eq_zero.mp hh).resolve_left hf
  rw [hr,hs,hrs]

theorem native_point_bank_two_output_mass
    (E L:Submodule K (Matrix (Fin 3) (Fin 3) K)) (v f u w:Fin 3→K)
    (hv:v≠0) (hf:dotProduct f v≠0) (hu:u≠0) (hw:w∉K∙u)
    (hE:E≤pointBank v)
    (hU:∀ A∈E,Matrix.vecMulVec u f*A∈L)
    (hW:∀ A∈E,Matrix.vecMulVec w f*A∈L):
    2*Module.finrank K E≤Module.finrank K L:=by
  let R:=E.map (rowApply f)
  have hR:Module.finrank K R=Module.finrank K E:=by
    have hh:=LinearMap.finrank_range_of_inj (pointBank_rowProbe_injective E v f hv hf hE)
    rwa [LinearMap.range_domRestrict] at hh
  let U:=R.map (outerLeftLin u)
  let W:=R.map (outerLeftLin w)
  have hw0:w≠0:=fun he=>hw (he.symm ▸ Submodule.zero_mem _)
  have hUi:Function.Injective (outerLeftLin (P:=Fin 3) u):=outer_left_injective u hu
  have hWi:Function.Injective (outerLeftLin (P:=Fin 3) w):=outer_left_injective w hw0
  have huDim:Module.finrank K U=Module.finrank K R:=(Submodule.equivMapOfInjective _ hUi R).finrank_eq.symm
  have hwDim:Module.finrank K W=Module.finrank K R:=(Submodule.equivMapOfInjective _ hWi R).finrank_eq.symm
  have hUL:U≤L:=by
    rintro _ ⟨r,⟨A,hA,rfl⟩,rfl⟩
    rw [show outerLeftLin u (rowApply f A)=Matrix.vecMulVec u f*A by
      change Matrix.vecMulVec u (Matrix.vecMul f A)=Matrix.vecMulVec u f*A
      exact (Matrix.vecMulVec_mul _ _ _).symm]
    exact hU A hA
  have hWL:W≤L:=by
    rintro _ ⟨r,⟨A,hA,rfl⟩,rfl⟩
    rw [show outerLeftLin w (rowApply f A)=Matrix.vecMulVec w f*A by
      change Matrix.vecMulVec w (Matrix.vecMul f A)=Matrix.vecMulVec w f*A
      exact (Matrix.vecMulVec_mul _ _ _).symm]
    exact hW A hA
  have hUP:U≤pointBank u:=by
    rintro _ ⟨r,hr,rfl⟩ j
    exact Submodule.mem_span_singleton.mpr ⟨r j,by funext p;simp [outerLeftLin,Matrix.vecMulVec_apply,mul_comm]⟩
  have hWP:W≤pointBank w:=by
    rintro _ ⟨r,hr,rfl⟩ j
    exact Submodule.mem_span_singleton.mpr ⟨r j,by funext p;simp [outerLeftLin,Matrix.vecMulVec_apply,mul_comm]⟩
  have hne:K∙u≠K∙w:=fun he=>hw (he.symm ▸ Submodule.mem_span_singleton_self w)
  have hd:Disjoint U W:=(pointBank_disjoint_of_distinct (Q:=Fin 3) u w hu hw0 hne).mono hUP hWP
  have hdim:=Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [hd.eq_bot,finrank_bot,add_zero,huDim,hwDim,hR] at hdim
  have hle:=Submodule.finrank_mono (sup_le hUL hWL)
  omega

#print axioms pointBank_rowProbe_injective
#print axioms native_point_bank_two_output_mass
end M3Atoms
