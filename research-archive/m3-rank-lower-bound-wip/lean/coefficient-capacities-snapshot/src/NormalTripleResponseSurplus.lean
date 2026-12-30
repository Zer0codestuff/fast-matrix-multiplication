import NormalTriplePlaneKernel
/-! A one-dimensional projected response surplus cannot separate a
physical two-dimensional test family if its literal response maps have
rank at most one. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K X Y Z I:Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z] [Fintype I]

theorem common_kernel_rank_one_family (Q:I→X→ₗ[K]Y)
    (hX:2≤Module.finrank K X)
    (hSpan:Module.finrank K (Submodule.span K (Set.range Q))≤1)
    (hRank:∀ i,Module.finrank K (Q i).range≤1) :
    ∃ x:X,x≠0∧∀ i,Q i x=0 := by
  classical
  by_cases hn:∃ i,Q i≠0
  · obtain ⟨i,hi⟩:=hn
    let L:=Submodule.span K (Set.range Q)
    have hmem:Q i∈L:=Submodule.subset_span ⟨i,rfl⟩
    have hline:K∙Q i=L:=by
      apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)
      rw [finrank_span_singleton hi]
      exact hSpan
    have hd:=LinearMap.finrank_range_add_finrank_ker (Q i)
    have hr:=hRank i
    have hk:(Q i).ker≠⊥:=by
      intro he
      rw [he,finrank_bot] at hd
      omega
    obtain ⟨x,hx,hx0⟩:=(Q i).ker.ne_bot_iff.mp hk
    refine ⟨x,hx0,?_⟩
    intro j
    have hj:Q j∈L:=Submodule.subset_span ⟨j,rfl⟩
    rw [← hline] at hj
    obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hj
    rw [← ha,LinearMap.smul_apply,LinearMap.mem_ker.mp hx,smul_zero]
  · push_neg at hn
    haveI:Nontrivial X:=Module.nontrivial_of_finrank_pos (by omega : 0<Module.finrank K X)
    obtain ⟨x,hx⟩:=exists_ne (0:X)
    exact ⟨x,hx,fun i=>by rw [hn i];rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem image_finrank_le_of_large_kernel (H L:Submodule K X) (hHL:H≤L)
    (F:X→ₗ[K]Y) (hH:∀ x∈H,F x=0) (n:ℕ)
    (hbudget:Module.finrank K L≤Module.finrank K H+n) :
    Module.finrank K (L.map F)≤n := by
  let G:L→ₗ[K]Y:=F.comp L.subtype
  let J:H→ₗ[K]G.ker:={
    toFun x:=⟨⟨x.val,hHL x.property⟩,LinearMap.mem_ker.mpr (hH x.val x.property)⟩
    map_add' x y:=rfl
    map_smul' c x:=rfl }
  have hi:Function.Injective J:=fun x y he=>Subtype.ext (congrArg (fun q:G.ker=>q.val.val) he)
  have hk:=LinearMap.finrank_le_finrank_of_injective hi
  have hd:=LinearMap.finrank_range_add_finrank_ker (V:=↥L) (V₂:=Y) G
  have he:G.range=L.map F:=LinearMap.range_domRestrict _ _
  rw [he] at hd
  omega

theorem response_one_surplus_common_kernel
    (Q:I→X→ₗ[K]Y) (F:(X→ₗ[K]Y)→ₗ[K](Z→ₗ[K]Y))
    (H:Submodule K (X→ₗ[K]Y))
    (hHL:H≤Submodule.span K (Set.range Q))
    (hH:∀ q∈H,F q=0)
    (hBudget:Module.finrank K (Submodule.span K (Set.range Q))≤Module.finrank K H+1)
    (hZ:2≤Module.finrank K Z)
    (hRank:∀ i,Module.finrank K (F (Q i)).range≤1) :
    ∃ z:Z,z≠0∧∀ i,F (Q i) z=0 := by
  apply common_kernel_rank_one_family (fun i=>F (Q i)) hZ _ hRank
  have hdim:=image_finrank_le_of_large_kernel H (Submodule.span K (Set.range Q)) hHL F hH 1 hBudget
  have hEq:Submodule.span K (Set.range (fun i=>F (Q i)))=(Submodule.span K (Set.range Q)).map F:=by
    rw [Submodule.map_span]
    congr 1
    ext x; constructor
    · rintro ⟨i,rfl⟩
      exact ⟨Q i,⟨i,rfl⟩,rfl⟩
    · rintro ⟨y,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
  rw [hEq]
  exact hdim

#print axioms common_kernel_rank_one_family
#print axioms image_finrank_le_of_large_kernel
#print axioms response_one_surplus_common_kernel
end M3Foundation
