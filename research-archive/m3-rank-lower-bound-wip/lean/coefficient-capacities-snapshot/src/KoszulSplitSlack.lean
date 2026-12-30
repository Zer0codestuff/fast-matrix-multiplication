import NativeKoszul
import Mathlib.LinearAlgebra.Dual.Lemmas
/-! Split rank budget for an exact factorization. The two defects are the
images of the primal and dual kernels in the middle space. -/
namespace M3Native
variable {K X Y Z : Type*} [Field K]
  [AddCommGroup X] [Module K X] [Module.Finite K X]
  [AddCommGroup Y] [Module K Y] [Module.Finite K Y]
  [AddCommGroup Z] [Module K Z] [Module.Finite K Z]

theorem kernel_image_rank_add (f : X→ₗ[K]Y) (g : Y→ₗ[K]Z) :
    Module.finrank K ((g.comp f).ker.map f) +
      Module.finrank K (g.comp f).range = Module.finrank K f.range := by
  let h:=g.domRestrict f.range
  have he : ((g.comp f).ker.map f)=h.ker.map f.range.subtype := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨f x,⟨x,rfl⟩⟩,hx,rfl⟩
    · rintro ⟨⟨y,x,rfl⟩,hx,rfl⟩
      exact ⟨x,hx,rfl⟩
  rw [he,← (Submodule.equivMapOfInjective _ Subtype.val_injective h.ker).finrank_eq]
  have hr : h.range=(g.comp f).range := by
    ext z
    constructor
    · rintro ⟨⟨y,x,rfl⟩,rfl⟩; exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩; exact ⟨⟨f x,⟨x,rfl⟩⟩,rfl⟩
  rw [← hr,add_comm]
  exact h.finrank_range_add_finrank_ker

theorem split_kernel_rank_budget (f : X→ₗ[K]Y) (g : Y→ₗ[K]Z) :
    Module.finrank K ((g.comp f).ker.map f)+
    Module.finrank K ((f.dualMap.comp g.dualMap).ker.map g.dualMap)+
    Module.finrank K (g.comp f).range≤Module.finrank K Y := by
  have hp := kernel_image_rank_add f g
  have hd := kernel_image_rank_add g.dualMap f.dualMap
  have he : f.dualMap.comp g.dualMap=(g.comp f).dualMap := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rfl
  rw [he,LinearMap.finrank_range_dualMap_eq_finrank_range,
    LinearMap.finrank_range_dualMap_eq_finrank_range] at hd
  have hs := sylvester_dim f g
  rw [he]

  omega

#print axioms kernel_image_rank_add
#print axioms split_kernel_rank_budget
end M3Native
