import NativeFourSupport
/-! Full projected banks with zero mixed tensor admit disjoint
literal bases. This is the native rank-two off-diagonal deletion guard. -/
open scoped BigOperators
namespace M3Native
open M3Foundation
variable {K I X Y : Type*} [Field K] [Fintype I] [DecidableEq I]
  [AddCommGroup X] [Module K X] [Module.Finite K X]
  [AddCommGroup Y] [Module K Y] [Module.Finite K Y]

theorem disjoint_literal_pivots (G:Finset I) (u:I→X) (v:I→Y) (c:I→K)
    (hu:labelSpan (K:=K) u G=⊤) (hv:labelSpan (K:=K) v G=⊤)
    (hc:∀ i∈G,c i≠0)
    (hzero:∀ f:Y→ₗ[K]K,∑ i∈G,(c i*f (v i)) • u i=0) :
    ∃ J⊆G,∃ L⊆G\J,
      J.card=Module.finrank K X ∧ L.card=Module.finrank K Y ∧
      LinearIndependent K (fun i:↥J=>u i.val) ∧ LinearIndependent K (fun i:↥L=>v i.val) := by
  classical
  obtain ⟨J,hJ,hli,hcard⟩:=finset_span_basis (K:=K) G u
  have hJc : J.card=Module.finrank K X := by
    change J.card=Module.finrank K (labelSpan (K:=K) u G) at hcard
    rw [hu,finrank_top] at hcard
    exact hcard
  have hrem : labelSpan (K:=K) v (G\J)=⊤ := by
    by_contra hn
    obtain ⟨y,hy⟩ := SetLike.exists_notMem_of_ne_top _ hn
    obtain ⟨f,hf,hann⟩:=Submodule.exists_le_ker_of_notMem hy
    have hz (i:I) (hi:i∈G\J) : f (v i)=0:=
      LinearMap.mem_ker.mp (hann (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩))
    have hsum : ∑ i:↥J,(c i.val*f (v i.val)) • u i.val=0 := by
      rw [← Finset.sum_subtype J (fun _=>Iff.rfl) (fun i:I=>(c i*f (v i)) • u i)]
      rw [← hzero f]
      apply Finset.sum_subset hJ
      intro i hiG hiJ
      simp [hz i (Finset.mem_sdiff.mpr ⟨hiG,hiJ⟩)]
    have hall (i:I) (hi:i∈G) : f (v i)=0 := by
      by_cases hj:i∈J
      · have he:=Fintype.linearIndependent_iff.mp hli (fun i:↥J=>c i.val*f (v i.val)) hsum ⟨i,hj⟩
        exact (mul_eq_zero.mp he).resolve_left (hc i hi)
      · exact hz i (Finset.mem_sdiff.mpr ⟨hi,hj⟩)
    have hle : labelSpan (K:=K) v G≤f.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact LinearMap.mem_ker.mpr (hall i.val i.property)
    rw [hv] at hle
    exact hf (LinearMap.mem_ker.mp (hle (Submodule.mem_top : y∈(⊤ : Submodule K Y))))
  obtain ⟨L,hL,hliL,hcardL⟩:=finset_span_basis (K:=K) (G\J) v
  have hLc : L.card=Module.finrank K Y := by
    change L.card=Module.finrank K (labelSpan (K:=K) v (G\J)) at hcardL
    rw [hrem,finrank_top] at hcardL
    exact hcardL
  exact ⟨J,hJ,L,hL,hJc,hLc,hli,hliL⟩

#print axioms disjoint_literal_pivots
end M3Native
