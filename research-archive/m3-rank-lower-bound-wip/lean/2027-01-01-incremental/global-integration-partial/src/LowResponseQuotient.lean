import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A rank-one line in a response bank of dimension at most two
leaves a quotient of dimension at most one. A three-dimensional
normal test space consequently has a two-dimensional kernel modulo
that line. -/
noncomputable section
open Classical
namespace M3Integration
variable {K Y X Z:Type*} [Field K]
variable [AddCommGroup Y] [Module K Y] [Module.Finite K Y]
variable [AddCommGroup X] [Module K X] [Module.Finite K X]
variable [AddCommGroup Z] [Module K Z] [Module.Finite K Z]

theorem low_response_quotient_kernel
    (F:X→ₗ[K]Y) (G:Z→ₗ[K]Y) (R:Submodule K Y)
    (hF:F.range≤R) (hG:G.range≤R)
    (hFr:Module.finrank K F.range=1) (hR:Module.finrank K R≤2)
    (hZ:Module.finrank K Z=3) :
    ∃ L:Submodule K Z,2≤Module.finrank K L∧∀ z∈L,G z∈F.range := by
  let q:=F.range.mkQ.domRestrict R
  let e:F.range→ₗ[K]q.ker:={
    toFun:=fun x=>⟨⟨x.val,hF x.property⟩,(Submodule.Quotient.mk_eq_zero F.range).mpr x.property⟩
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl }
  have hei:Function.Injective e:=fun x y h=>Subtype.ext (congrArg (fun z:q.ker=>z.val.val) h)
  have hedim:=LinearMap.finrank_le_finrank_of_injective hei
  have hqd:=q.finrank_range_add_finrank_ker
  have hqr:Module.finrank K q.range≤1:=by omega
  let G':Z→ₗ[K]R:=G.codRestrict R (fun z=>hG ⟨z,rfl⟩)
  let A:=q.comp G'
  have har:Module.finrank K A.range≤1:=
    (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans hqr
  have had:=A.finrank_range_add_finrank_ker
  refine ⟨A.ker,by omega,?_⟩
  intro z hz
  have hh:=LinearMap.mem_ker.mp hz
  change F.range.mkQ (G z)=0 at hh
  exact (Submodule.Quotient.mk_eq_zero F.range).mp hh

set_option pp.fullNames true
#print axioms low_response_quotient_kernel
end M3Integration
