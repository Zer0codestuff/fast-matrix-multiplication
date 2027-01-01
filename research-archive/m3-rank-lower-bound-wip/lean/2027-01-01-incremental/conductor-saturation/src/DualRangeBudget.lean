import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
/-! Coefficient evaluations of dual tests annihilating a fixed subspace
B of a physical range can spend only its remaining quotient dimension.
Completely generic finite linear algebra. -/
namespace M3Foundation
open Module
variable {K I V Y:Type*} [Field K] [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y] [Module.Finite K Y]

noncomputable def coefficientPull (F:(I→K)→ₗ[K]Y) (G:V→ₗ[K]Module.Dual K Y) :
    V→ₗ[K](I→K) where
  toFun x i:=G x (F (Pi.single i (1:K)))
  map_add' x y:=by funext i;simp
  map_smul' c x:=by funext i;simp

theorem coefficientPull_range_budget
    (F:(I→K)→ₗ[K]Y) (B:Submodule K Y) (hB:B≤F.range)
    (G:V→ₗ[K]Module.Dual K Y) (hG:∀ x b,b∈B→G x b=0) :
    Module.finrank K (coefficientPull F G).range+Module.finrank K B≤Module.finrank K F.range := by
  let R:=F.range
  let L:=B.comap R.subtype
  have hL:L.map R.subtype=B:=by apply Submodule.map_comap_eq_self;rwa [Submodule.range_subtype]
  have hdimL:Module.finrank K L=Module.finrank K B:=by
    rw [←hL]
    exact (Submodule.equivMapOfInjective R.subtype Subtype.val_injective L).finrank_eq
  let g:V→ₗ[K] L.dualAnnihilator:={
    toFun x:=⟨(G x).comp R.subtype,(Submodule.mem_dualAnnihilator _).mpr (fun b hb=>hG x b.val hb)⟩
    map_add' x y:=by apply Subtype.ext;ext b;simp
    map_smul' c x:=by apply Subtype.ext;ext b;simp }
  let f:L.dualAnnihilator→ₗ[K](I→K):={
    toFun x i:=x.val ⟨F (Pi.single i (1:K)),⟨_,rfl⟩⟩
    map_add' x y:=by funext i;rfl
    map_smul' c x:=by funext i;rfl }
  have hle:(coefficientPull F G).range≤f.range:=by
    rintro w ⟨x,rfl⟩
    exact ⟨g x,rfl⟩
  have hbound:Module.finrank K (coefficientPull F G).range≤Module.finrank K L.dualAnnihilator:=
    (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le f)
  have he:=Subspace.finrank_add_finrank_dualAnnihilator_eq L
  rw [hdimL] at he
  change Module.finrank K B+Module.finrank K L.dualAnnihilator=Module.finrank K R at he
  change Module.finrank K (coefficientPull F G).range+Module.finrank K B≤Module.finrank K R
  omega

#print axioms coefficientPull_range_budget
end M3Foundation
