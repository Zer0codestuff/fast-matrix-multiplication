import PhysicalBound
/-! Equality in the physical-bound inequality gives exact control of every
coefficient physical map on the trace annihilator. -/
open scoped BigOperators
namespace M3Foundation
open M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

/-! Factor the span inclusion and the saturation geometry into separate
small lemmas, to keep reduction over literal matrix expressions bounded. -/
def MatrixTape.physicalMapSpan (T : MatrixTape K P Q S I) (eta : Q → K) :
    Submodule K (Matrix S P K →ₗ[K] (Q → K)) :=
  Submodule.span K (Set.range (T.physicalQ eta))

theorem MatrixTape.BrentExact.physicalRankMap_mem [Nonempty Q]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (eta : Q → K) (C : Matrix P S K) :
    physicalRankMap C eta ∈ T.physicalMapSpan eta := by
  classical
  change physicalRankMap C eta ∈ Submodule.span K (Set.range (T.physicalQ eta))
  rw [← h.physicalQ_sum_gamma eta C]
  exact Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))

theorem MatrixTape.BrentExact.physicalE_rankMap_mem [Nonempty Q]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (eta : Q → K) (heta : eta ≠ 0) (C : Matrix P S K)
    (hC : C ∈ T.physicalE eta) (theta : Q → K) :
    physicalRankMap C theta ∈ T.physicalMapSpan eta := by
  classical
  let L : Submodule K (Matrix S P K →ₗ[K] (Q → K)) := T.physicalMapSpan eta
  change physicalRankMap C theta ∈ L
  let F := L.comap (physicalRankMapLin theta)
  have hle : T.conductorE eta ≤ F.map T.gammaLin := by
    apply Submodule.span_le.mpr
    rintro w ⟨m,hm,d,hd,rfl⟩
    obtain ⟨u,rfl⟩ := hm
    obtain ⟨C',hrep⟩ := T.exists_conductor_rep eta d hd
    have hmem : physicalRankMap (C' u) theta ∈ L := by
      rw [← h.physicalQ_sum_conductor eta heta d C' hrep theta u]
      exact L.sum_mem (fun i hi => L.smul_mem _
        (Submodule.subset_span ⟨i,rfl⟩))
    refine ⟨C' u,hmem,?_⟩
    funext i
    exact hrep u i
  have hw := hle hC
  obtain ⟨C',hm,he⟩ := hw
  have he' : C' = C := h.gammaLin_injective he
  subst C'
  exact hm

theorem physicalCombined_span_surjective
    (E : Submodule K (Matrix P S K))
    (L : Submodule K (Matrix S P K →ₗ[K] (Q → K)))
    (eta : Q → K) (q₀ : Q) (hq₀ : eta q₀ ≠ 0) [DecidableEq Q]
    (hEta : ∀ C, physicalRankMap C eta ∈ L)
    (hE : ∀ C ∈ E, ∀ theta, physicalRankMap C theta ∈ L)
    (hL : Module.finrank K L ≤ Fintype.card P * Fintype.card S +
      (Fintype.card Q - 1) * Module.finrank K E) :
    ∀ F ∈ L, ∃ x, physicalCombined E eta q₀ x = F := by
  let f := physicalCombined E eta q₀
  have hf : f.range ≤ L := by
    rintro z ⟨x,rfl⟩
    exact L.add_mem (hEta x.1) (L.sum_mem (fun j hj => hE _ (x.2 j).property _))
  have hinj : Function.Injective f := physicalCombined_injective E eta q₀ hq₀
  have hd : Module.finrank K (Matrix P S K × ({q : Q // q ≠ q₀} → E)) =
      Fintype.card P * Fintype.card S + (Fintype.card Q - 1) * Module.finrank K E := by
    rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_pi_fintype]
    simp only [Module.finrank_self,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hc : Fintype.card {q : Q // q ≠ q₀} = Fintype.card Q - 1 := by
      rw [Fintype.card_subtype_compl (fun q : Q => q = q₀), Fintype.card_subtype_eq]
    rw [hc]
    simp
  have hr := LinearMap.finrank_range_of_inj (f := f) hinj
  have heq : f.range = L := Submodule.eq_of_le_of_finrank_le hf (by rw [hr,hd]; exact hL)
  intro F hF
  rw [← heq] at hF
  exact hF

theorem physicalCombined_annihilate
    (E : Submodule K (Matrix P S K))
    (eta : Q → K) (q₀ : Q) [DecidableEq Q]
    (x : Matrix P S K × ({q : Q // q ≠ q₀} → E))
    (X : Matrix S P K) (hann : ∀ C ∈ E, tracePairLin C X = 0) :
    physicalCombined E eta q₀ x X = tracePairLin x.1 X • eta := by
  funext q
  by_cases hq : q = q₀
  · subst q
    exact physicalCombined_apply_main E eta q₀ x X
  · have hv := physicalCombined_apply_other E eta q₀ x X ⟨q,hq⟩
    rw [hann _ (x.2 ⟨q,hq⟩).property, add_zero] at hv
    exact hv

theorem MatrixTape.BrentExact.physicalQ_saturated_annihilator [Nonempty Q]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (eta : Q → K) (heta : eta ≠ 0)
    (hcard : Fintype.card I = Fintype.card P * Fintype.card S +
      (Fintype.card Q - 1) * Module.finrank K (T.conductorE eta))
    (X : Matrix S P K)
    (hann : ∀ C ∈ T.physicalE eta, tracePairLin C X = 0) (i : I) :
    ∃ l : K, T.physicalQ eta i X = l • eta := by
  classical
  obtain ⟨q₀,hq₀⟩ := M3Pointcap.exists_nonzero_coord heta
  have hL : Module.finrank K (T.physicalMapSpan eta) ≤ Fintype.card P * Fintype.card S +
      (Fintype.card Q - 1) * Module.finrank K (T.physicalE eta) := by
    rw [h.finrank_physicalE eta, ← hcard]
    exact finrank_range_le_card (T.physicalQ eta)
  obtain ⟨x,hx⟩ := physicalCombined_span_surjective (T.physicalE eta)
    (T.physicalMapSpan eta) eta q₀ hq₀
    (h.physicalRankMap_mem eta) (h.physicalE_rankMap_mem eta heta) hL
    (T.physicalQ eta i) (Submodule.subset_span ⟨i,rfl⟩)
  refine ⟨tracePairLin x.1 X, ?_⟩
  rw [← hx]
  exact physicalCombined_annihilate _ _ _ _ _ hann

#print axioms MatrixTape.BrentExact.physicalRankMap_mem
#print axioms MatrixTape.BrentExact.physicalE_rankMap_mem
#print axioms physicalCombined_span_surjective
#print axioms physicalCombined_annihilate
#print axioms MatrixTape.BrentExact.physicalQ_saturated_annihilator
end M3Foundation
