import CriticalPairVeronese
/-! The exact four coefficient words have cubic coordinates in the
same binary parameter as the quadratic mask. The pointwise statement
keeps the active-support condition explicit. -/
open scoped BigOperators Matrix
namespace M3Atoms
open M3Conductor
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]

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

/-- Four independent words with literal cubic Veronese values, from
the zero-free critical pair. -/
theorem criticalPair_cubic_coordinates (M : Submodule K (I→K)) (d0 d1 : I→K)
    (hd1 : d1≠0) (hd0 : d0∉K∙d1) (hM : Module.finrank K M=3)
    (h1 : (1 : I→K)∈M) (hE : Module.finrank K (productSpan M (Submodule.span K {d0,d1}))=4)
    (hnz : ∀ m∈M,∀ d∈Submodule.span K {d0,d1},m≠0→d≠0→m*d≠0) :
    ∃ b : Fin 4→I→K,LinearIndependent K b∧Submodule.span K (Set.range b)=productSpan M (Submodule.span K {d0,d1})∧
      (∀ i,d0 i=0∧d1 i=0→∀ j,b j i=0)∧
      ∀ i,d0 i≠0∨d1 i≠0→∃ c : K,c≠0∧∀ j,b j i=c*(d1 i)^(3-j.val)*(d0 i)^j.val := by
  obtain ⟨m0,m1,m2,htop,h0,h1'⟩ := criticalPair_chain_masks M d0 d1 hd1 hd0 hM hE hnz
  let b := criticalCubicWords M d0 d1 m0 m1 m2
  have hspan := criticalCubicWords_span M d0 d1 m0 m1 m2 htop h0 h1'
  refine ⟨b,?_,hspan,?_,?_⟩
  · apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card (Fin 4)=Module.finrank K (Submodule.span K (Set.range b))
    rw [show Submodule.span K (Set.range b)=_ from hspan,hE,Fintype.card_fin]
  · intro i hi j
    fin_cases j <;> simp [b,criticalCubicWords,hi.1,hi.2]
  · intro i hi
    have hh0 : m0.val i*d0 i+m1.val i*d1 i=0 := by simpa [mul_comm] using h0 i
    have hh1 : m1.val i*d0 i+m2.val i*d1 i=0 := by simpa [mul_comm] using h1' i
    obtain ⟨c,ha,hb,hc⟩ := binary_pencil_rankone_coordinates (m0.val i) (m1.val i) (m2.val i) (d0 i) (d1 i) hi hh0 hh1
    have hc0 : c≠0 := by
      intro hz
      rw [hz,zero_mul] at ha hc
      simp [hz] at hb
      let f : M→ₗ[K] K := (LinearMap.proj i).comp M.subtype
      have hle : K∙m0⊔K∙m1⊔K∙m2≤f.ker := sup_le (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr ha))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr hb)))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr hc))
      have hone : (⟨1,h1⟩ : M)∈K∙m0⊔K∙m1⊔K∙m2 := htop.symm ▸ Submodule.mem_top
      exact one_ne_zero (LinearMap.mem_ker.mp (hle hone))
    refine ⟨c,hc0,?_⟩
    intro j
    fin_cases j <;> simp [b,criticalCubicWords,ha,hb,hc] <;> ring

#print axioms criticalCubicWords_span
#print axioms criticalPair_cubic_coordinates
end M3Atoms
