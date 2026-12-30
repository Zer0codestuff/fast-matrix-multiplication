import PencilNoDefectEigenbasis
open scoped BigOperators

/-! Pairwise commuting semisimple triples have a common eigenbasis.
Derived from the verified pair proof, without a new Mathlib import. -/
namespace M3Native
variable {K V : Type*} [Field K] [IsAlgClosed K]
  [AddCommGroup V] [Module K V] [Module.Finite K V]

theorem commuting_eigenspace_invariant (A B:Module.End K V) (h:Commute A B) (c:K) :
    Set.MapsTo B (A.eigenspace c) (A.eigenspace c) := by
  intro x hx
  apply Module.End.mem_eigenspace_iff.mpr
  have he:=Module.End.mem_eigenspace_iff.mp hx
  have hc : A (B x)=B (A x):=LinearMap.congr_fun h.eq x
  rw [hc,he,map_smul]

theorem simultaneous_triple_eigenbasis_of_no_defect
    (A B C : Module.End K V) (hab:Commute A B) (hac:Commute A C) (hbc:Commute B C)
    (hA:∀ c:K,(A-c • 1).ker⊓(A-c • 1).range=(⊥ : Submodule K V))
    (hB:∀ c:K,(B-c • 1).ker⊓(B-c • 1).range=(⊥ : Submodule K V))
    (hC:∀ c:K,(C-c • 1).ker⊓(C-c • 1).range=(⊥ : Submodule K V)) :
    ∃ b : Module.Basis (Fin (Module.finrank K V)) K V,
      ∃ a d e:Fin (Module.finrank K V)→K,
        (∀ i,A (b i)=a i • b i)∧(∀ i,B (b i)=d i • b i)∧(∀ i,C (b i)=e i • b i) := by
  classical
  let E : Set V := {v | ∃ a d e:K,A v=a • v∧B v=d • v∧C v=e • v}
  have ht : Submodule.span K E=⊤ := by
    apply eq_top_iff.mpr
    rw [← eigenspace_span_of_no_defect A hA]
    apply iSup_le
    intro c
    let H:=A.eigenspace c
    have hBH : Set.MapsTo B H H:=commuting_eigenspace_invariant A B hab c
    have hCH : Set.MapsTo C H H:=commuting_eigenspace_invariant A C hac c
    let B' : Module.End K H := B.restrict hBH
    let C' : Module.End K H := C.restrict hCH
    have hbc' : Commute B' C' := by
      change B'.comp C'=C'.comp B'
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact LinearMap.congr_fun hbc.eq x.val
    obtain ⟨b,d,e,hd,he⟩:=simultaneous_pair_eigenbasis_of_no_defect B' C' hbc'
      (no_defect_restrict B H hBH hB) (no_defect_restrict C H hCH hC)
    intro x hx
    let y:H:=⟨x,hx⟩
    have hsum : (∑ i,b.repr y i • (b i).val)=x := by
      have hh := congrArg H.subtype (b.sum_repr y)
      simpa only [map_sum,map_smul,Submodule.subtype_apply] using hh
    rw [← hsum]
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨c,d i,e i,Module.End.mem_eigenspace_iff.mp (b i).property,?_,?_⟩
    · exact congrArg Subtype.val (hd i)
    · exact congrArg Subtype.val (he i)
  obtain ⟨f,hf,hspan,hli⟩:=Submodule.exists_fun_fin_finrank_span_eq K E
  have hd : Module.finrank K (Submodule.span K E)=Module.finrank K V := by rw [ht,finrank_top]
  let e:=finCongr hd.symm
  have hspan' : Submodule.span K (Set.range (f ∘ e))=⊤ := by
    rw [Set.range_comp,Set.range_eq_univ.mpr e.surjective,Set.image_univ,hspan,ht]
  let b:=Module.Basis.mk (hli.comp _ e.injective) (by rw [hspan'])
  have hb (i:Fin (Module.finrank K V)) : ∃ a d e:K,
      A (b i)=a • b i∧B (b i)=d • b i∧C (b i)=e • b i := by
    simpa [b,E] using hf (e i)
  choose a d e ha hd he using hb
  exact ⟨b,a,d,e,ha,hd,he⟩

#print axioms simultaneous_triple_eigenbasis_of_no_defect
end M3Native
