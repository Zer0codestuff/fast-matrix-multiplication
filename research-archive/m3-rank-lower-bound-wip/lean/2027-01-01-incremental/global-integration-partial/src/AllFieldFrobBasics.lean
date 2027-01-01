import FrobNormalDimension

/-! The Frobenius linear-algebra part over an arbitrary field.
These reprove the instances-independent statements needed in
the rational tangent source (which is not algebraically closed). -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Native M3Foundation Module
variable {K:Type*} [Field K]

theorem frobToDual_apply_all (T C:MatThree K) :
    frobToDual T C=∑ i:Fin 3,∑ j:Fin 3,T i j*C i j := by
  change (∑ i:Fin 3,∑ j:Fin 3,T j i*C j i)=_
  rw [Finset.sum_comm]

theorem frobToDual_surjective_all : Function.Surjective (frobToDual (K:=K)) :=
  traceLinearMap_surjective.comp (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).surjective

theorem mem_frobNormalBank_all (E:Submodule K (MatThree K)) (X:MatThree K) :
    X∈frobNormalBank E↔∀ C∈E,frobToDual X C=0 := by
  change (∀ C∈E,∑ i:Fin 3,∑ j:Fin 3,X i j*C i j=0)↔_
  simp only [frobToDual_apply_all]

theorem frobNormalBank_dimension_all (E:Submodule K (MatThree K)) :
    Module.finrank K (frobNormalBank E)+Module.finrank K E=9 := by
  let f:MatThree K→ₗ[K]Module.Dual K E:=E.subtype.dualMap.comp frobToDual
  have hf:Function.Surjective f :=
    (LinearMap.dualMap_surjective_of_injective E.subtype_injective).comp frobToDual_surjective_all
  have hker:f.ker=frobNormalBank E := by
    ext X
    rw [LinearMap.mem_ker,mem_frobNormalBank_all]
    constructor
    · intro h C hC
      exact LinearMap.congr_fun h ⟨C,hC⟩
    · intro h
      ext C
      exact h C.val C.property
  have h:=f.finrank_range_add_finrank_ker
  rw [hker,LinearMap.range_eq_top.mpr hf,finrank_top,Subspace.dual_finrank_eq,Module.finrank_matrix,Fintype.card_fin,Module.finrank_self] at h
  omega

set_option pp.fullNames true
#print axioms frobToDual_apply_all
#print axioms frobToDual_surjective_all
#print axioms mem_frobNormalBank_all
#print axioms frobNormalBank_dimension_all
end M3Integration
