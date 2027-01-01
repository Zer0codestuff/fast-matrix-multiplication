import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-! Full-slot response maps that annihilate all inactive-only words
have a sharper active-slot budget: range rank plus the active
restriction of any known kernel code is at most the active count. -/
namespace M3Foundation
open Module
variable {K I Y:Type*} [Field K] [Fintype I] [DecidableEq I]
  [AddCommGroup Y] [Module K Y] [Module.Finite K Y]

def supportRestrict (G:Finset I) : (I→K)→ₗ[K]({i//i∈G}→K) where
  toFun x i:=x i.val
  map_add' x y:=rfl
  map_smul' c x:=rfl

theorem supportRestrict_surjective (G:Finset I) : Function.Surjective (supportRestrict (K:=K) G) := by
  intro x
  refine ⟨fun i=>if hi:i∈G then x ⟨i,hi⟩ else 0,?_⟩
  funext i
  simp [supportRestrict,i.property]

theorem support_rank_budget
    (F:(I→K)→ₗ[K]Y) (G:Finset I) (A:Submodule K (I→K))
    (hA:A≤F.ker) (hG:(supportRestrict (K:=K) G).ker≤F.ker) :
    Module.finrank K F.range+Module.finrank K (A.map (supportRestrict (K:=K) G))≤G.card := by
  let f:=supportRestrict (K:=K) G
  let C:=A⊔f.ker
  have hC:C≤F.ker:=sup_le hA hG
  let g:=f.comp A.subtype
  have hg:g.range=A.map f:=by rw [LinearMap.range_comp,Submodule.range_subtype]
  have hk:g.ker.map A.subtype=A⊓f.ker:=by
    apply le_antisymm
    · rintro x ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · intro x hx
      exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩
  have hdg:=LinearMap.finrank_range_add_finrank_ker g
  have hdk:Module.finrank K g.ker=Module.finrank K (A⊓f.ker:Submodule K (I→K)):=by
    rw [←hk];exact (Submodule.equivMapOfInjective A.subtype Subtype.val_injective g.ker).finrank_eq
  rw [hg,hdk] at hdg
  have hdf:=LinearMap.finrank_range_add_finrank_ker f
  have hfr:f.range=⊤:=LinearMap.range_eq_top.mpr (supportRestrict_surjective G)
  rw [hfr,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_coe,Module.finrank_fintype_fun_eq_card] at hdf
  have hdim:=Submodule.finrank_sup_add_finrank_inf_eq A f.ker
  have hcap:=Submodule.finrank_mono hC
  have hdF:=LinearMap.finrank_range_add_finrank_ker F
  rw [Module.finrank_fintype_fun_eq_card] at hdF
  change Module.finrank K C+Module.finrank K (A⊓f.ker:Submodule K (I→K))=Module.finrank K A+Module.finrank K f.ker at hdim
  change Module.finrank K F.range+Module.finrank K (A.map f)≤G.card
  omega

#print axioms supportRestrict_surjective
#print axioms support_rank_budget
end M3Foundation
