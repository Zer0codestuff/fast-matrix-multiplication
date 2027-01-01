import OneStationCriticalPair
import ConicAffineChart

/-! Choose the conductor pair before the Veronese chain: a genuinely
coupled station is the infinity node, while an uncoupled pair can
avoid every active infinity node. No projective rebase of the tape. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem pair_span_of_nonparallel (L:Submodule K (I→K))
    (hL:Module.finrank K L=2) (d0 d1:I→K)
    (hd0:d0∈L) (hd1:d1∈L) (hn1:d1≠0) (hn0:d0∉K∙d1) :
    Submodule.span K {d0,d1}=L := by
  have hline:K∙d1≤L:=(Submodule.span_singleton_le_iff_mem _ _).mpr hd1
  have hsub:K∙d1⊔K∙d0≤L:=sup_le hline ((Submodule.span_singleton_le_iff_mem _ _).mpr hd0)
  have hdim:Module.finrank K ↥(K∙d1⊔K∙d0)=2 := by
    rw [Submodule.finrank_sup_span_singleton hn0,finrank_span_singleton hn1]
  have he:=Submodule.eq_of_le_of_finrank_le hsub (by rw [hL];exact hdim.ge)
  rw [←he,←Submodule.span_union]
  congr 1
  ext i
  simp [or_comm]

theorem pair_basis_of_coordinate_nonzero (L:Submodule K (I→K))
    (hL:Module.finrank K L=2) (k:I) (d0:I→K) (hd0:d0∈L) (hk:d0 k≠0) :
    ∃ d1:I→K,d1≠0∧d0∉K∙d1∧Submodule.span K {d0,d1}=L∧d1 k=0 := by
  let H:=coordinateKernel L k
  have hH:Module.finrank K H=1 := by
    have h:=coordinateKernel_finrank L k d0 hd0 hk
    change Module.finrank K L=Module.finrank K H+1 at h
    omega
  have hne:H≠⊥:=by intro he;rw [he,finrank_bot] at hH;omega
  obtain ⟨d1,hd1,hd1n⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hz:d1 k=0:=hd1.2
  have hd0n:d0∉K∙d1 := by
    intro h
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp h
    have hh:=congrFun hc k
    change c*d1 k=d0 k at hh
    rw [hz,mul_zero] at hh
    exact hk hh.symm
  exact ⟨d1,hd1n,hd0n,pair_span_of_nonparallel L hL d0 d1 hd0 hd1.1 hd1n hd0n,hz⟩

theorem spanning_pair_nonparallel (L:Submodule K (I→K)) (hL:Module.finrank K L=2)
    (d0 d1:I→K) (hspan:Submodule.span K {d0,d1}=L) : d1≠0∧d0∉K∙d1 := by
  have hd0:d0∈L:=hspan ▸ Submodule.subset_span (by simp)
  have hd1:d1∈L:=hspan ▸ Submodule.subset_span (by simp)
  have hn1:d1≠0 := by
    intro hz
    have hle:L≤K∙d0:=by rw [←hspan];apply Submodule.span_le.mpr;intro d hd;rcases Set.mem_insert_iff.mp hd with rfl|hd;exact Submodule.mem_span_singleton_self _;rw [Set.mem_singleton_iff.mp hd,hz];exact Submodule.zero_mem _
    have h:=Submodule.finrank_mono hle
    rw [hL] at h
    by_cases hz0:d0=0
    · rw [hz0,Submodule.span_zero_singleton,finrank_bot] at h
      omega
    · rw [finrank_span_singleton hz0] at h
      omega
  refine ⟨hn1,?_⟩
  intro he
  have hle:L≤K∙d1:=by
    rw [←hspan]
    apply Submodule.span_le.mpr
    intro d hd
    rcases Set.mem_insert_iff.mp hd with rfl|hd
    · exact he
    · rw [Set.mem_singleton_iff.mp hd];exact Submodule.mem_span_singleton_self _
  have h:=Submodule.finrank_mono hle
  rw [hL,finrank_span_singleton hn1] at h
  omega

theorem affine_basis_of_two_dimensional_code (L:Submodule K (I→K)) (hL:Module.finrank K L=2) :
    ∃ d0 d1:I→K,d1≠0∧d0∉K∙d1∧Submodule.span K {d0,d1}=L∧
      ∀ i,(∃ d∈L,d i≠0)→d1 i≠0 := by
  classical
  obtain ⟨d0,d1,hd1,hd0,hspan⟩:=two_word_basis_of_finrank_two L hL
  let J:={i:I // d0 i≠0∨d1 i≠0}
  obtain ⟨r,hr⟩:=affine_chart_avoids_finite_infinity (fun i:J=>d1 i.val) (fun i:J=>d0 i.val)
    (fun i=>i.property.elim Or.inr Or.inl)
  let e:=d1+r • d0
  have hspan':Submodule.span K {d0,e}=L := by
    have hd0L:d0∈L:=hspan ▸ Submodule.subset_span (by simp)
    have hd1L:d1∈L:=hspan ▸ Submodule.subset_span (by simp)
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro d hd
      rcases Set.mem_insert_iff.mp hd with rfl|hd
      · exact hd0L
      · rw [Set.mem_singleton_iff.mp hd];exact L.add_mem hd1L (L.smul_mem r hd0L)
    · rw [←hspan]
      apply Submodule.span_le.mpr
      intro d hd
      rcases Set.mem_insert_iff.mp hd with rfl|hd
      · exact Submodule.subset_span (by simp)
      · rw [Set.mem_singleton_iff.mp hd]
        have h0:d0∈Submodule.span K {d0,e}:=Submodule.subset_span (by simp)
        have h1:e∈Submodule.span K {d0,e}:=Submodule.subset_span (by simp)
        have he:d1=e-r • d0:=by dsimp [e];abel
        rw [he]
        exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ r h0)
  obtain ⟨he,h0⟩:=spanning_pair_nonparallel L hL d0 e hspan'
  refine ⟨d0,e,he,h0,hspan',?_⟩
  rintro i ⟨d,hd,hi⟩
  have hact:d0 i≠0∨d1 i≠0 := by
    by_contra! h
    have hle:L≤(LinearMap.proj i:(I→K)→ₗ[K]K).ker:=by
      rw [←hspan];apply Submodule.span_le.mpr;intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl|hz
      · exact h.1
      · rw [Set.mem_singleton_iff.mp hz];exact h.2
    exact hi (hle hd)
  exact hr ⟨i,hact⟩

set_option pp.fullNames true
#print axioms pair_span_of_nonparallel
#print axioms pair_basis_of_coordinate_nonzero
#print axioms spanning_pair_nonparallel
#print axioms affine_basis_of_two_dimensional_code
end M3Integration
