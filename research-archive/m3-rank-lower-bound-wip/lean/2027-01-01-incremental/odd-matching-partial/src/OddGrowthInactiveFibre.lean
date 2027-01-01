import OddGrowthFlagFibre

/-! Fibres missing from the active power-chain support project
the entire one-dimensional extension into the invariant core G. -/
namespace M3CriticalFive
open scoped BigOperators
variable {K X:Type*} [Field K] [Fintype X]

namespace GrowthFlag
variable {S R:Submodule K (X→K)} {t:X→K} (F:GrowthFlag S R t)

theorem inactive_fibre_in_G (a:K) (ha:a∈fiberValues t) (hn:a∉F.activeValues)
    (v:X→K) (hv:v∈R):flagFibre t v a∈F.G:=by
  classical
  have hf:flagFibre t F.seed a∈F.G:=by
    by_contra hf
    exact hn (Finset.mem_filter.mpr ⟨ha,hf⟩)
  rw [F.span_R] at hv
  obtain ⟨g,hg,u,hu,rfl⟩:=Submodule.mem_sup.mp hv
  obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun K).mp hu
  rw [←hc]
  unfold flagFibre
  rw [map_add,map_sum]
  apply Submodule.add_mem
  · exact fiber_projection_stable F.G t F.invariant ⟨a,ha⟩ g hg
  · apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    change c i • flagFibre t (t^(i:ℕ)*F.seed) a∈F.G
    rw [flagFibre_power]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hf)

theorem inactive_fibre_in_S (a:K) (ha:a∈fiberValues t) (hn:a∉F.activeValues)
    (v:X→K) (hv:v∈R):flagFibre t v a∈S:=
  F.G_le (F.inactive_fibre_in_G a ha hn v hv)

end GrowthFlag

#print axioms GrowthFlag.inactive_fibre_in_G
#print axioms GrowthFlag.inactive_fibre_in_S
end M3CriticalFive
