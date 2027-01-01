import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Exact generic rank-nullity for projecting the span of a finite
family, factored out to avoid expensive elaboration at concrete
nested matrix/linear-map types. -/
noncomputable section
open Classical
namespace M3Integration
variable {K V Y I:Type*} [Field K] [Fintype I]
variable [AddCommGroup V] [Module K V] [Module.Finite K V]
variable [AddCommGroup Y] [Module K Y] [Module.Finite K Y]

theorem projected_span_budget
    (a:I→V) (f:V→ₗ[K]Y) :
    Module.finrank K (Submodule.span K (Set.range (f∘a)))+
      Module.finrank K (↥(Submodule.span K (Set.range a)⊓f.ker))≤Fintype.card I := by
  let L:=Submodule.span K (Set.range a)
  let F:=f.domRestrict L
  let J:=L⊓f.ker
  let e:F.ker≃ₗ[K]J :=
    { toFun := fun X=>⟨X.val.val,⟨X.val.property,X.property⟩⟩
      invFun := fun X=>⟨⟨X.val,X.property.1⟩,X.property.2⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl
      map_add' := fun _ _=>rfl
      map_smul' := fun _ _=>rfl }
  have hR:F.range=L.map f:=by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.val,y.property,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
  change F.range=(Submodule.span K (Set.range a)).map f at hR
  rw [Submodule.map_span,←Set.range_comp] at hR
  change Module.finrank K (Submodule.span K (Set.range (f∘a)))+Module.finrank K J≤_
  rw [←hR,←e.finrank_eq,F.finrank_range_add_finrank_ker]
  simpa [L,Set.finrank] using (finrank_range_le_card (R:=K) a)

set_option pp.fullNames true
#print axioms projected_span_budget
end M3Integration
