import CriticalPairCubic

/-! Exact field-polymorphic variant of the corresponding previously audited cubic-source body. -/
noncomputable section
namespace M3Integration.RawStation
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

noncomputable def criticalCubicWords (M : Submodule K (I→K)) (d0 d1 : I→K)
    (m0 m1 m2 : M) : Fin 4→I→K := ![d1*m0.val,-(d1*m1.val),d1*m2.val,d0*m2.val]

/-- The mask-chain syzygies give the whole four-dimensional product
span, including all inactive coordinates. -/
theorem criticalCubicWords_span (M : Submodule K (I→K)) (d0 d1 : I→K) (m0 m1 m2 : M)
    (htop : K∙m0⊔K∙m1⊔K∙m2=⊤)
    (h0 : ∀ i,d0 i*m0.val i+d1 i*m1.val i=0)
    (h1 : ∀ i,d0 i*m1.val i+d1 i*m2.val i=0) :
    Submodule.span K (Set.range (criticalCubicWords M d0 d1 m0 m1 m2))=productSpan M (Submodule.span K {d0,d1}) := by
  classical
  let E := Submodule.span K (Set.range (criticalCubicWords M d0 d1 m0 m1 m2))
  have he (j : Fin 4) : criticalCubicWords M d0 d1 m0 m1 m2 j∈E := Submodule.subset_span ⟨j,rfl⟩
  have h00 : d1*m0.val∈E := he 0
  have h01' : -(d1*m1.val)∈E := he 1
  have h01 : d1*m1.val∈E := by simpa using Submodule.neg_mem E h01'
  have h02 : d1*m2.val∈E := he 2
  have h12 : d0*m2.val∈E := he 3
  have h10 : d0*m0.val∈E := by
    have hh : d0*m0.val= -(d1*m1.val) := by funext i; exact eq_neg_of_add_eq_zero_left (h0 i)
    exact hh.symm ▸ h01'
  have h11 : d0*m1.val∈E := by
    have hh : d0*m1.val= -(d1*m2.val) := by funext i; exact eq_neg_of_add_eq_zero_left (h1 i)
    exact hh.symm ▸ Submodule.neg_mem E h02
  have hmap (d : I→K) (h0 : d*m0.val∈E) (h1 : d*m1.val∈E) (h2 : d*m2.val∈E) (m : M) : d*m.val∈E := by
    let f := (diagMul d).comp M.subtype
    have hle : K∙m0⊔K∙m1⊔K∙m2≤E.comap f := sup_le
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr h0) ((Submodule.span_singleton_le_iff_mem _ _).mpr h1))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr h2)
    exact hle (htop.symm ▸ Submodule.mem_top)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    fin_cases j
    · change d1*m0.val∈_
      rw [mul_comm]
      exact mul_mem_productSpan m0.property (Submodule.subset_span (by simp))
    · change -(d1*m1.val)∈_
      apply Submodule.neg_mem
      rw [mul_comm]
      exact mul_mem_productSpan m1.property (Submodule.subset_span (by simp))
    · change d1*m2.val∈_
      rw [mul_comm]
      exact mul_mem_productSpan m2.property (Submodule.subset_span (by simp))
    · change d0*m2.val∈_
      rw [mul_comm]
      exact mul_mem_productSpan m2.property (Submodule.subset_span (by simp))
  · rw [← criticalPairMap_range]
    rintro _ ⟨v,rfl⟩
    rw [criticalPairMap_apply]
    exact Submodule.add_mem _ (hmap d0 h10 h11 h12 v.1) (hmap d1 h00 h01 h02 v.2)


set_option pp.fullNames true
#print axioms criticalCubicWords_span
end M3Integration.RawStation
