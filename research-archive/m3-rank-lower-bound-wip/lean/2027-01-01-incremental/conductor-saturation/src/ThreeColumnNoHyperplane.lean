import ThreeColumnHyperplane
/-! A subspace of product of three physical planes with dimension ≥5,
full coordinate projections and every weighted sum of dimension ≤2
forces one common plane. -/
open scoped BigOperators
namespace M3Foundation
variable {K : Type*} [Field K] [Infinite K]

theorem coordinateSum_ker_le_of_big
    (H : Fin 3 → Submodule K (V3 K))
    (M : Submodule K (∀ i,H i))
    (hD : Module.finrank K (∀ i,H i) ≤ 6)
    (hM : 5 ≤ Module.finrank K M)
    (hfull : H 0 ⊔ H 1 ⊔ H 2 = ⊤)
    (t : V3 K) (ht : ∀ i, t i ≠ 0)
    (hsmall : Module.finrank K (M.map (coordinateSum H t)) ≤ 2) :
    (coordinateSum H t).ker ≤ M ∧ Module.finrank K (∀ i,H i) = 6 := by
  let f := coordinateSum H t
  change Module.finrank K (M.map f)≤2 at hsmall

  have hr : f.range = ⊤ := by
    change (coordinateSum H t).range = ⊤
    rw [coordinateSum_range H t ht,hfull]
  have hproper : M≠⊤ := by
    intro he
    rw [he,Submodule.map_top,hr,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hsmall
    omega
  have hlt : Module.finrank K M < Module.finrank K (∀ i,H i) := by
    have hb := Submodule.finrank_mono (show M≤⊤ from le_top)
    rw [finrank_top] at hb
    by_contra! hh
    apply hproper
    exact Submodule.eq_top_of_finrank_eq (by omega)
  have hdim : Module.finrank K (∀ i,H i) = 6 := by omega
  have hM5 : Module.finrank K M=5 := by omega
  refine ⟨?_,hdim⟩
  intro x hx
  by_contra hxm
  have htop : M⊔K∙x=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton hxm,hM5,hdim]
  have he : M.map f=⊤ := by
    apply eq_top_iff.mpr
    intro y hy
    obtain ⟨z,hz⟩ : ∃ z, f z=y := LinearMap.range_eq_top.mp hr y
    have hzmem : z∈M⊔K∙x := by rw [htop]; exact Submodule.mem_top
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hzmem
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
    refine ⟨a,ha,?_⟩
    rw [map_add,map_smul,show f x=0 from hx,smul_zero,add_zero] at hz
    exact hz
  rw [he,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hsmall
  omega

theorem threeColumn_sum_not_full
    (H : Fin 3 → Submodule K (V3 K))
    (M : Submodule K (∀ i,H i))
    (hH : ∀ i, Module.finrank K (H i) ≤ 2)
    (hM : 5 ≤ Module.finrank K M)
    (hproj : ∀ i, ∀ v : H i, ∃ x ∈ M, x i=v)
    (hsmall : ∀ t : V3 K, Module.finrank K (M.map (coordinateSum H t)) ≤ 2) :
    H 0 ⊔ H 1 ⊔ H 2 ≠ ⊤ := by
  classical
  intro hfull
  have hD : Module.finrank K (∀ i,H i) ≤ 6 := by
    rw [Module.finrank_pi_fintype,Fin.sum_univ_three]
    have h0 := hH 0
    have h1 := hH 1
    have h2 := hH 2
    omega
  have hker (t : V3 K) (ht : ∀i,t i≠0) :=
    coordinateSum_ker_le_of_big H M hD hM hfull t ht (hsmall t)
  have hD6 := (hker 1 (fun _ => one_ne_zero)).2
  rw [Module.finrank_pi_fintype,Fin.sum_univ_three] at hD6
  have h2D : ∀ i, Module.finrank K (H i)=2 := by
    intro i
    have h0 := hH 0
    have h1 := hH 1
    have h2 := hH 2
    fin_cases i
    · change Module.finrank K (H 0)=2
      omega
    · change Module.finrank K (H 1)=2
      omega
    · change Module.finrank K (H 2)=2
      omega
  have hproper : M≠⊤ := by
    intro he
    have hh := hsmall 1
    rw [he,Submodule.map_top,coordinateSum_range H 1 (fun _ => one_ne_zero),
      hfull,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    omega
  have hAnn : M.dualAnnihilator ≠ ⊥ := by
    intro he
    exact hproper (Submodule.dualAnnihilator_eq_bot_iff.mp he)
  obtain ⟨l,hl,hl0⟩ := (Submodule.ne_bot_iff _).mp hAnn
  have hkerL (t : V3 K) (ht : ∀i,t i≠0) (x : ∀i,H i)
      (hx : coordinateSum H t x=0) : l x=0 :=
    (Submodule.mem_dualAnnihilator l).mp hl x ((hker t ht).1 hx)
  have hdead0 (hne : H 1≠H 2) (v : H 0) : l (Pi.single 0 v)=0 :=
    annihilates_one_from_other_two H l hkerL 0 1 2 (by decide) (by decide)
      (by decide) (distinct_column_planes_sup_top _ _ (h2D 1) (h2D 2) hne) v
  have hdead1 (hne : H 0≠H 2) (v : H 1) : l (Pi.single 1 v)=0 :=
    annihilates_one_from_other_two H l hkerL 1 0 2 (by decide) (by decide)
      (by decide) (distinct_column_planes_sup_top _ _ (h2D 0) (h2D 2) hne) v
  have hdead2 (hne : H 0≠H 1) (v : H 2) : l (Pi.single 2 v)=0 :=
    annihilates_one_from_other_two H l hkerL 2 0 1 (by decide) (by decide)
      (by decide) (distinct_column_planes_sup_top _ _ (h2D 0) (h2D 1) hne) v
  apply hl0
  by_cases h01 : H 0=H 1
  · have h02 : H 0≠H 2 := by
      intro hh
      rw [← h01,← hh,sup_idem,sup_idem] at hfull
      have hd := h2D 0
      rw [hfull,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
      omega
    have h12 : H 1≠H 2 := fun h => h02 (h01.trans h)
    apply annihilator_zero_of_two_dead_coordinates H M hproj l hl 2
    intro j hj v
    fin_cases j
    · exact hdead0 h12 v
    · exact hdead1 h02 v
    · exact False.elim (hj rfl)
  · by_cases h02 : H 0=H 2
    · have h12 : H 1≠H 2 := fun h => h01 (h02.trans h.symm)
      apply annihilator_zero_of_two_dead_coordinates H M hproj l hl 1
      intro j hj v
      fin_cases j
      · exact hdead0 h12 v
      · exact False.elim (hj rfl)
      · exact hdead2 h01 v
    · apply annihilator_zero_of_two_dead_coordinates H M hproj l hl 0
      intro j hj v
      fin_cases j
      · exact False.elim (hj rfl)
      · exact hdead1 h02 v
      · exact hdead2 h01 v

#print axioms threeColumn_sum_not_full
end M3Foundation
