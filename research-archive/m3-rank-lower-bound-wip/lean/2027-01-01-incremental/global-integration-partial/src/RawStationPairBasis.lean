import OneStationCriticalPair

/-! Exact field-polymorphic variant of the corresponding previously audited cubic-source body. -/
noncomputable section
namespace M3Integration.RawStation
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

theorem two_word_basis_of_finrank_two (L : Submodule K (I→K)) (hL : Module.finrank K L=2) :
    ∃ d0 d1 : I→K,d1≠0∧d0∉K∙d1∧Submodule.span K {d0,d1}=L := by
  classical
  have hn : L≠⊥ := by intro hz; rw [hz,finrank_bot] at hL; omega
  obtain ⟨d1,hd1,hd1n⟩ := (Submodule.ne_bot_iff _).mp hn
  have hline : K∙d1≤L := (Submodule.span_singleton_le_iff_mem _ _).mpr hd1
  have hnot : ¬L≤K∙d1 := by
    intro he
    have hh := Submodule.finrank_mono he
    rw [hL,finrank_span_singleton hd1n] at hh
    omega
  have hex : ∃ d : I→K,d∈L∧d∉K∙d1 := by
    by_contra hn
    apply hnot
    intro d hd
    by_contra hz
    exact hn ⟨d,hd,hz⟩
  obtain ⟨d0,hd0,hd0n⟩ := hex
  have hsub : K∙d1⊔K∙d0≤L := sup_le hline ((Submodule.span_singleton_le_iff_mem _ _).mpr hd0)
  have hdim : Module.finrank K (show Submodule K (I→K) from K∙d1⊔K∙d0)=2 := by
    rw [Submodule.finrank_sup_span_singleton hd0n,finrank_span_singleton hd1n]
  have he := Submodule.eq_of_le_of_finrank_le hsub (by rw [hL]; exact hdim.ge)
  refine ⟨d0,d1,hd1n,hd0n,?_⟩
  rw [← he,← Submodule.span_union]
  congr 1
  ext i
  simp [or_comm]


set_option pp.fullNames true
#print axioms two_word_basis_of_finrank_two
end M3Integration.RawStation
