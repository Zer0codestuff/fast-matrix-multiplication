import CriticalFiber

/-! Spectral support of a single growth-one power chain. No generic
interpolation or rank assumption is imposed on the unused fibres. -/
namespace M3CriticalFive
open scoped BigOperators
variable {K X:Type*} [Field K] [Fintype X]

noncomputable def flagFibre (t f:X→K) (a:K):X→K :=
  MMRank.coordinateProjection K (fiberSet t a) f

theorem flagFibre_power (t f:X→K) (a:K) (n:ℕ):
    flagFibre t (t^n*f) a=a^n • flagFibre t f a:=by
  classical
  funext i
  by_cases hi:t i=a
  · simp [flagFibre,fiberSet,hi,Pi.mul_apply,Pi.pow_apply,Pi.smul_apply,smul_eq_mul]
  · simp [flagFibre,fiberSet,hi]

theorem flagFibre_sum (t f:X→K) (n:ℕ):
    ∑ a:↥(fiberValues t),a.val^n • flagFibre t f a.val=t^n*f:=by
  classical
  simp_rw [←flagFibre_power]
  exact MMRank.sum_coordinateProjection_eq (fun a:↥(fiberValues t)=>fiberSet t a.val)
    (fiber_disjoint t) (fiber_cover t) (t^n*f)

namespace GrowthFlag
variable {S R:Submodule K (X→K)} {t:X→K} (F:GrowthFlag S R t)

noncomputable def activeValues:Finset K := by
  classical
  exact (fiberValues t).filter fun a=>flagFibre t F.seed a∉F.G

noncomputable def activeSpan:Submodule K (X→K):=
  Submodule.span K (Set.range fun a:↥F.activeValues=>flagFibre t F.seed a.val)

theorem power_le_active (n:ℕ):t^n*F.seed∈F.G⊔F.activeSpan:=by
  classical
  rw [←flagFibre_sum t F.seed n]
  apply Submodule.sum_mem
  intro a _
  apply Submodule.smul_mem
  by_cases ha:flagFibre t F.seed a.val∈F.G
  · exact (show F.G≤F.G⊔F.activeSpan from le_sup_left) ha
  · have hm:a.val∈F.activeValues:=Finset.mem_filter.mpr ⟨a.property,ha⟩
    exact (show F.activeSpan≤F.G⊔F.activeSpan from le_sup_right) (Submodule.subset_span ⟨⟨a.val,hm⟩,rfl⟩)

theorem R_le_active : R≤F.G⊔F.activeSpan:=by
  exact F.span_R.le.trans (sup_le le_sup_left (Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact F.power_le_active i.val)))

theorem activeSpan_rank_le :Module.finrank K F.activeSpan≤F.activeValues.card:=by
  classical
  unfold activeSpan
  let v:↥F.activeValues→(X→K):=fun a=>flagFibre t F.seed a.val
  change Module.finrank K (Submodule.span K (Set.range v))≤F.activeValues.card
  exact (finrank_span_le_card _).trans (by
    rw [Set.toFinset_card,←show Fintype.card ↥F.activeValues=F.activeValues.card from Fintype.card_coe _]
    exact Fintype.card_range_le v)

theorem active_count_lower (hR:Module.finrank K R=Module.finrank K S+1):
    F.d+1≤F.activeValues.card:=by
  have ha:=F.activeSpan_rank_le
  have hr:=Submodule.finrank_mono F.R_le_active
  have hg:=F.rank_sum
  have hsup:=Submodule.finrank_sup_add_finrank_inf_eq F.G F.activeSpan
  omega

theorem active_eigen_invariant:∀v∈F.activeSpan,t*v∈F.activeSpan:=by
  classical
  intro v hv
  obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun K).mp hv
  rw [←hc]
  simp only [Finset.mul_sum]
  apply Submodule.sum_mem
  intro a _
  have hmem:flagFibre t F.seed a.val∈F.activeSpan:=Submodule.subset_span ⟨a,rfl⟩
  have he:t*(c a • flagFibre t F.seed a.val)=(c a*a.val)•flagFibre t F.seed a.val:=by
    funext i
    by_cases hi:t i=a.val
    · simp [flagFibre,fiberSet,hi,Pi.mul_apply,Pi.smul_apply,smul_eq_mul] <;> ring
    · simp [flagFibre,fiberSet,hi]
  rw [he]
  exact Submodule.smul_mem _ _ hmem

theorem active_minimum_invariant (hR:Module.finrank K R=Module.finrank K S+1)
    (ha:F.activeValues.card=F.d+1):∀v∈R,t*v∈R:=by
  have hr:=Submodule.finrank_mono F.R_le_active
  have hg:=F.rank_sum
  have hs:=F.activeSpan_rank_le
  have hsup:=Submodule.finrank_sup_add_finrank_inf_eq F.G F.activeSpan
  have he:R=F.G⊔F.activeSpan:=Submodule.eq_of_le_of_finrank_le F.R_le_active (by omega)
  rw [he]
  intro v hv
  obtain ⟨g,hg,u,hu,rfl⟩:=Submodule.mem_sup.mp hv
  rw [mul_add]
  exact Submodule.add_mem _ ((show F.G≤F.G⊔F.activeSpan from le_sup_left) (F.invariant g hg)) ((show F.activeSpan≤F.G⊔F.activeSpan from le_sup_right) (F.active_eigen_invariant u hu))

/-- If the new power-chain space is not invariant, it has at least
two more active eigenvalues than the length of the chain in S. -/
theorem active_count_noninvariant (hR:Module.finrank K R=Module.finrank K S+1)
    (hnot:¬∀v∈R,t*v∈R):F.d+2≤F.activeValues.card:=by
  have hl:=F.active_count_lower hR
  by_contra! h
  exact hnot (F.active_minimum_invariant hR (by omega))

end GrowthFlag

#print axioms flagFibre_power
#print axioms flagFibre_sum
#print axioms GrowthFlag.active_count_lower
#print axioms GrowthFlag.active_minimum_invariant
#print axioms GrowthFlag.active_count_noninvariant
end M3CriticalFive
