import CriticalProductAlgebra
import MMRank.ConnectivityCost
import MMRank.CoordinateDuality

/-! Spectral fiber splitting for a diagonal invariant code.  The
projectors are the existing all-field polynomial class masks. -/
namespace M3CriticalFive
open M3Foundation
open scoped BigOperators
variable {K I : Type*} [Field K] [Fintype I]

noncomputable def fiberValues (x : I→K) : Finset K := by
  classical
  exact Finset.univ.image x

def fiberSet (x : I→K) (a:K) : Set I := {i | x i=a}

abbrev fiberSection (G : Submodule K (I→K)) (x : I→K) (a:K) :=
  MMRank.coordinateSection K G (fiberSet x a)

theorem fiber_projection_stable (G : Submodule K (I→K)) (x : I→K)
    (hx : ∀ v∈G,x*v∈G) (a : ↥(fiberValues x)) :
    ∀ v∈G,MMRank.coordinateProjection K (fiberSet x a.val) v∈G := by
  classical
  let p : I→K→ₗ[K]K := fun i=>x i • LinearMap.id
  have hp : DiagInvariant p G := by
    intro c v hv
    have hh := G.smul_mem c (hx v hv)
    convert hh using 1
    funext j
    simp [p,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,mul_assoc,mul_left_comm]
  have hpa (i j:I) : p i=p j ↔ x i=x j := by
    constructor
    · intro he
      simpa [p,smul_eq_mul] using LinearMap.congr_fun he (1:K)
    · intro he
      simp [p,he]
  obtain ⟨i,hi,he⟩:=Finset.mem_image.mp a.property
  intro v hv
  have heq : MMRank.coordinateProjection K (fiberSet x a.val) v=classMask p i v := by
    funext j
    by_cases hj:x j=a.val
    · have hpj:p j=p i := (hpa j i).mpr (hj.trans he.symm)
      simp [fiberSet,classMask,hj,hpj]
    · have hpj:p j≠p i := fun h=>hj (((hpa j i).mp h).trans he)
      simp [fiberSet,classMask,hj,hpj]
  rw [heq]
  exact classMask_mem hp i v hv

theorem fiber_disjoint (x : I→K) :
    Pairwise (fun a b:↥(fiberValues x)=>Disjoint (fiberSet x a.val) (fiberSet x b.val)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro i hi hj
  exact hab (Subtype.ext (hi.symm.trans hj))

theorem fiber_cover (x : I→K) :
    ∀ i:I,∃ a:↥(fiberValues x),i∈fiberSet x a.val := by
  classical
  intro i
  exact ⟨⟨x i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩,rfl⟩

theorem fiber_iSup (G : Submodule K (I→K)) (x : I→K)
    (hx : ∀ v∈G,x*v∈G) :
    (⨆ a:↥(fiberValues x),fiberSection G x a.val)=G :=
  MMRank.coordinateSections_iSup_eq G (fun a:↥(fiberValues x)=>fiberSet x a.val)
    (fiber_disjoint x) (fiber_cover x) (fiber_projection_stable G x hx)

theorem fiber_sum_rank (G : Submodule K (I→K)) (x : I→K)
    (hx : ∀ v∈G,x*v∈G) :
    (∑ a:↥(fiberValues x),Module.finrank K (fiberSection G x a.val)) =
      Module.finrank K G := by
  have hh:=MMRank.finrank_iSup_eq_sum_of_iSupIndep
    (fun a:↥(fiberValues x)=>fiberSection G x a.val)
    (MMRank.coordinateSections_iSupIndep G (fun a:↥(fiberValues x)=>fiberSet x a.val) (fiber_disjoint x))
  rw [fiber_iSup G x hx] at hh
  exact hh.symm

set_option backward.isDefEq.respectTransparency false in
theorem fiber_section_rank_le_card (G : Submodule K (I→K)) (x : I→K) (a:K) :
    Module.finrank K (fiberSection G x a)≤Nat.card {i // x i=a} := by
  classical
  let J := fiberSet x a
  let F : fiberSection G x a→ₗ[K](J→K) := MMRank.coordinateRestriction _ J
  have hi : Function.Injective F := by
    intro u v huv
    apply Subtype.ext
    funext i
    by_cases h : i∈J
    · exact congrFun huv ⟨i,h⟩
    · exact ((MMRank.mem_coordinateSection.mp u.property).2 i h).trans
        (((MMRank.mem_coordinateSection.mp v.property).2 i h).symm)
  have hh:=LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_fintype_fun_eq_card] at hh
  rw [Nat.card_eq_fintype_card]
  change Module.finrank K (fiberSection G x a)≤Fintype.card J
  exact hh

theorem fiber_products_disjoint (G : Submodule K (I→K)) (x : I→K) {a b:K}
    (hab:a≠b) : fiberSection G x a*fiberSection G x b=⊥ := by
  apply eq_bot_iff.mpr
  apply Submodule.mul_le.mpr
  intro u hu v hv
  rw [Submodule.mem_bot]
  funext i
  by_cases hi : x i=a
  · have hj : i∉fiberSet x b := fun he=>hab (hi.symm.trans he)
    simp [Pi.mul_apply,(MMRank.mem_coordinateSection.mp hv).2 i hj]
  · have hj : i∉fiberSet x a := hi
    simp [Pi.mul_apply,(MMRank.mem_coordinateSection.mp hu).2 i hj]

theorem fiber_products_supported (G : Submodule K (I→K)) (x : I→K) (a:K) :
    fiberSection G x a*fiberSection G x a≤fiberSection (⊤:Submodule K (I→K)) x a := by
  apply Submodule.mul_le.mpr
  intro u hu v hv
  exact MMRank.mem_coordinateSection.mpr ⟨Submodule.mem_top,fun i hi=>by
    simp [Pi.mul_apply,(MMRank.mem_coordinateSection.mp hu).2 i hi]⟩

theorem fiber_square_le (G : Submodule K (I→K)) (x : I→K)
    (hx : ∀ v∈G,x*v∈G) :
    G*G≤⨆ a:↥(fiberValues x),fiberSection G x a.val*fiberSection G x a.val := by
  classical
  conv_lhs=>rw [← fiber_iSup G x hx]
  rw [Submodule.iSup_mul]
  apply iSup_le
  intro a
  rw [Submodule.mul_iSup]
  apply iSup_le
  intro b
  by_cases he:a=b
  · subst b
    exact le_iSup (fun c:↥(fiberValues x)=>fiberSection G x c.val*fiberSection G x c.val) a
  · rw [fiber_products_disjoint G x (fun h=>he (Subtype.ext h))]
    exact bot_le

set_option backward.isDefEq.respectTransparency false in
theorem finrank_iSup_le_sum {J:Type*} [Fintype J] (D:J→Submodule K (I→K)) :
    Module.finrank K ↥(⨆ j,D j)≤∑ j,Module.finrank K (D j) := by
  classical
  letI : Module.Finite K (DirectSum J fun i=>↥(D i)) := Module.Finite.equiv DFinsupp.linearEquivFunOnFintype.symm
  have hh:=LinearMap.finrank_range_le (DirectSum.coeLinearMap D)
  rw [DirectSum.range_coeLinearMap,Module.finrank_directSum] at hh
  exact hh

theorem fiber_square_rank_bound (G : Submodule K (I→K)) (x : I→K)
    (hx : ∀ v∈G,x*v∈G) :
    Module.finrank K (G*G)≤
      ∑ a:↥(fiberValues x),(Module.finrank K (fiberSection G x a.val)+1).choose 2 := by
  apply (Submodule.finrank_mono (fiber_square_le G x hx)).trans
  apply (finrank_iSup_le_sum _).trans
  exact Finset.sum_le_sum (fun a _=>square_finrank_le_choose (fiberSection G x a.val))

#print axioms fiber_projection_stable
#print axioms fiber_sum_rank
#print axioms fiber_section_rank_le_card
#print axioms fiber_square_rank_bound
end M3CriticalFive
