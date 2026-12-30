import NativeFourSupport
/-! Capacity transfer through a linear quotient of the literal coefficient
space. Counts include the entire annihilator baseline. -/
open scoped Classical
namespace M3Native
variable {K I X Y : Type*} [Field K] [Fintype I]
  [AddCommGroup X] [Module K X] [Module.Finite K X]
  [AddCommGroup Y] [Module K Y] [Module.Finite K Y]

theorem finrank_comap_le_ker_add (f : X→ₗ[K]Y) (L:Submodule K Y) :
    Module.finrank K (L.comap f)≤Module.finrank K f.ker+Module.finrank K L := by
  let g:=f.domRestrict (L.comap f)
  have hker : g.ker.map (L.comap f).subtype≤f.ker := by
    rintro x ⟨v,hv,rfl⟩
    exact hv
  have hk:=Submodule.finrank_mono hker
  rw [← (Submodule.equivMapOfInjective _ Subtype.val_injective g.ker).finrank_eq] at hk
  have hr : g.range≤L := by
    rintro y ⟨v,rfl⟩
    exact v.property
  have hh:=Submodule.finrank_mono hr
  have hd:=LinearMap.finrank_range_add_finrank_ker g
  omega

theorem projected_coefficient_outside_count (v : I→X) (f : X→ₗ[K]Y)
    (L:Submodule K Y) (d c : ℕ)
    (hr : Module.finrank K f.ker+Module.finrank K L≤d)
    (hcap : ∀ G : Finset I,Module.finrank K (labelSpan (K:=K) v G)≤d→G.card≤c)
    (G : Finset I) (hG:∀ i∉G,f (v i)=0) :
    Fintype.card I-c≤(G.filter (fun i=>f (v i)∉L)).card := by
  classical
  let J := Finset.univ.filter (fun i=>f (v i)∈L)
  have hsub : labelSpan (K:=K) v J≤L.comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (Finset.mem_filter.mp i.property).2
  have hrank := (Submodule.finrank_mono hsub).trans ((finrank_comap_le_ker_add f L).trans hr)
  have hc:=hcap J hrank
  have he : G.filter (fun i=>f (v i)∉L)=Finset.univ\J := by
    ext i
    by_cases h : f (v i)∈L
    · simp [J,h]
    · have hi : i∈G := by
        by_contra hn
        apply h
        rw [hG i hn]
        exact L.zero_mem
      simp [J,h,hi]
  rw [he,Finset.card_sdiff]
  simp only [Finset.univ_inter,Finset.inter_univ,Finset.card_univ]
  omega

#print axioms finrank_comap_le_ker_add
#print axioms projected_coefficient_outside_count
end M3Native
