import FrobNormalDual
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Complementary dimension of the native Frobenius normal bank. -/
open scoped Matrix BigOperators
namespace M3Integration
open Module
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem frobNormalBank_finrank_add (E:Submodule K (MatThree K)) :
    Module.finrank K (frobNormalBank E)+Module.finrank K E=9 := by
  let f:MatThree K→ₗ[K]Module.Dual K E:=E.subtype.dualMap.comp frobToDual
  have hf:Function.Surjective f :=
    (LinearMap.dualMap_surjective_of_injective E.subtype_injective).comp frobToDual_surjective
  have hker:f.ker=frobNormalBank E := by
    ext X
    rw [LinearMap.mem_ker,mem_frobNormalBank_iff]
    constructor
    · intro h C hC
      exact LinearMap.congr_fun h ⟨C,hC⟩
    · intro h
      ext C
      exact h C.val C.property
  have h:=f.finrank_range_add_finrank_ker
  rw [hker,LinearMap.range_eq_top.mpr hf,finrank_top,Subspace.dual_finrank_eq,Module.finrank_matrix,Fintype.card_fin,Module.finrank_self] at h
  omega

theorem physicalNormalBank_finrank (E:Submodule K (MatThree K)) :
    Module.finrank K (transposeE (frobNormalBank E))+Module.finrank K E=9 := by
  rw [transposeE,LinearEquiv.finrank_map_eq]
  exact frobNormalBank_finrank_add E

set_option pp.fullNames true
#print axioms frobNormalBank_finrank_add
#print axioms physicalNormalBank_finrank
end M3Integration
