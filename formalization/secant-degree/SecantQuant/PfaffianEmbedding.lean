import SecantQuant.TwoForm

noncomputable section
namespace SecantQuant
open Finset Matrix
open scoped Classical ComplexOrder

/-- Helper: reindexing `pfaffian` along a strictly monotone embedding `f : Fin M -> Fin N`. -/
lemma pfaffian_submatrix_strictMono {M N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    {f : Fin M → Fin N} (hf : StrictMono f) (A : Finset (Fin M)) :
    pfaffian (S.submatrix f f) A = pfaffian S (A.image f) := by
  have hsign' : ∀ (X Y : Finset (Fin M)),
      shuffleSign X Y = shuffleSign (X.image f) (Y.image f) := by
    intro X Y
    unfold shuffleSign
    congr 1
    refine Finset.card_bij (fun p _ => (f p.1, f p.2)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hab
      have h := Finset.mem_filter.mp hab
      have hprod := Finset.mem_product.mp h.1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem f hprod.1, Finset.mem_image_of_mem f hprod.2⟩,
         hf h.2⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      exact Prod.ext (hf.injective (congrArg Prod.fst h)) (hf.injective (congrArg Prod.snd h))
    · intro ⟨x, y⟩ hxy
      have h := Finset.mem_filter.mp hxy
      have hprod := Finset.mem_product.mp h.1
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hprod.1
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hprod.2
      exact ⟨(a, b), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hf.lt_iff_lt.mp h.2⟩, rfl⟩
  have htwo : ∀ C : Finset (Fin M), twoForm (S.submatrix f f) C = twoForm S (C.image f) := by
    intro C
    unfold twoForm
    by_cases hcard : C.card = 2
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hl : twoForm (S.submatrix f f) {a, b} = S (f a) (f b) := by
          unfold twoForm
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b]
            · simp [hlt]
            · intro j _ hjb; split_ifs with h
              · exfalso
                have : j ∈ ({a, b} : Finset (Fin M)) := h.2.symm ▸ by simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl
                · exact lt_irrefl _ h.1
                · exact hjb rfl
              · rfl
            · intro h; exact (h (Finset.mem_univ b)).elim
          · intro i _ hia
            refine Finset.sum_eq_zero fun j _ => ?_
            split_ifs with h
            · exfalso
              have hi : i ∈ ({a, b} : Finset (Fin M)) := h.2.symm ▸ by simp
              have hj : j ∈ ({a, b} : Finset (Fin M)) := h.2.symm ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
              rcases hi with rfl | rfl
              · exact hia rfl
              · rcases hj with rfl | rfl
                · exact lt_asymm hlt h.1
                · exact lt_irrefl _ h.1
            · rfl
          · intro h; exact (h (Finset.mem_univ a)).elim
        have hr : twoForm S (({a, b} : Finset (Fin M)).image f) = S (f a) (f b) := by
          rw [Finset.image_insert, Finset.image_singleton]
          unfold twoForm
          have hflt : f a < f b := hf hlt
          rw [Finset.sum_eq_single (f a)]
          · rw [Finset.sum_eq_single (f b)]
            · simp [hflt]
            · intro j _ hjb; split_ifs with h
              · exfalso
                have : j ∈ ({f a, f b} : Finset (Fin N)) := h.2.symm ▸ by simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl
                · exact lt_irrefl _ h.1
                · exact hjb rfl
              · rfl
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro i _ hia
            refine Finset.sum_eq_zero fun j _ => ?_
            split_ifs with h
            · exfalso
              have hi : i ∈ ({f a, f b} : Finset (Fin N)) := h.2.symm ▸ by simp
              have hj : j ∈ ({f a, f b} : Finset (Fin N)) := h.2.symm ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
              rcases hi with rfl | rfl
              · exact hia rfl
              · rcases hj with rfl | rfl
                · exact lt_asymm hflt h.1
                · exact lt_irrefl _ h.1
            · rfl
          · intro h; exact (h (Finset.mem_univ _)).elim
        exact hl.trans hr.symm
      · have hpair : ({a, b} : Finset (Fin M)) = {b, a} := Finset.pair_comm a b
        rw [hpair]
        have hl : twoForm (S.submatrix f f) {b, a} = S (f b) (f a) := by
          unfold twoForm
          rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single a]
            · simp [hgt]
            · intro j _ hja; split_ifs with h
              · exfalso
                have : j ∈ ({b, a} : Finset (Fin M)) := h.2.symm ▸ by simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl
                · exact lt_irrefl _ h.1
                · exact hja rfl
              · rfl
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro i _ hib
            refine Finset.sum_eq_zero fun j _ => ?_
            split_ifs with h
            · exfalso
              have hi : i ∈ ({b, a} : Finset (Fin M)) := h.2.symm ▸ by simp
              have hj : j ∈ ({b, a} : Finset (Fin M)) := h.2.symm ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
              rcases hi with rfl | rfl
              · exact hib rfl
              · rcases hj with rfl | rfl
                · exact lt_asymm hgt h.1
                · exact lt_irrefl _ h.1
            · rfl
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hr : twoForm S (({b, a} : Finset (Fin M)).image f) = S (f b) (f a) := by
          rw [Finset.image_insert, Finset.image_singleton]
          unfold twoForm
          have hflt : f b < f a := hf hgt
          rw [Finset.sum_eq_single (f b)]
          · rw [Finset.sum_eq_single (f a)]
            · simp [hflt]
            · intro j _ hja; split_ifs with h
              · exfalso
                have : j ∈ ({f b, f a} : Finset (Fin N)) := h.2.symm ▸ by simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl
                · exact lt_irrefl _ h.1
                · exact hja rfl
              · rfl
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro i _ hib
            refine Finset.sum_eq_zero fun j _ => ?_
            split_ifs with h
            · exfalso
              have hi : i ∈ ({f b, f a} : Finset (Fin N)) := h.2.symm ▸ by simp
              have hj : j ∈ ({f b, f a} : Finset (Fin N)) := h.2.symm ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
              rcases hi with rfl | rfl
              · exact hib rfl
              · rcases hj with rfl | rfl
                · exact lt_asymm hflt h.1
                · exact lt_irrefl _ h.1
            · rfl
          · intro h; exact (h (Finset.mem_univ _)).elim
        exact hl.trans hr.symm
    · have hcard_img : (C.image f).card ≠ 2 := by
        rw [Finset.card_image_of_injective C hf.injective]; exact hcard
      have h1 : twoForm (S.submatrix f f) C = 0 := by
        unfold twoForm
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        split_ifs with h
        · exfalso; rw [h.2, Finset.card_pair h.1.ne] at hcard; exact hcard rfl
        · rfl
      have h2 : twoForm S (C.image f) = 0 := by
        unfold twoForm
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        split_ifs with h
        · exfalso; rw [h.2, Finset.card_pair h.1.ne] at hcard_img; exact hcard_img rfl
        · rfl
      exact h1.trans h2.symm
  have hpow : ∀ (k : ℕ) (C : Finset (Fin M)),
      extPow (twoForm (S.submatrix f f)) k C = extPow (twoForm S) k (C.image f) := by
    intro k
    induction k with
    | zero =>
      intro C
      simp only [extPow, extOne, Finset.image_eq_empty]
    | succ k ih =>
      intro C
      rw [extPow, extPow]
      unfold wedge
      refine Finset.sum_bij (fun B _ => B.image f)
        (fun B hB => Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hB)))
        (fun B₁ _ B₂ _ h => Finset.image_injective hf.injective h)
        (fun D hD => ?_)
        (fun B hB => ?_)
      · have hsub := Finset.mem_powerset.mp hD
        refine ⟨C.filter fun x => f x ∈ D, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
        ext y
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨_, hfx⟩, rfl⟩; exact hfx
        · intro hy
          obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp (hsub hy)
          exact ⟨x, ⟨hxC, hy⟩, rfl⟩
      · have hsdiff : C.image f \ B.image f = (C \ B).image f :=
          (Finset.image_sdiff C B hf.injective).symm
        rw [hsdiff, ← hsign', ih B, htwo (C \ B)]
  unfold pfaffian extExp
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  -- Both sums only have a nonzero term at k = A.card / 2 (when A.card is even)
  have hMN : M ≤ N := by
    have h1 : Fintype.card (Fin M) ≤ Fintype.card (Fin N) := Fintype.card_le_of_injective f hf.injective
    simpa using h1
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hMN))]
  · refine Finset.sum_congr rfl fun k _ => by rw [hpow k A]
  · intro k _ hk
    have hgt : M < k := by simp only [Finset.mem_range, not_lt] at hk; omega
    have hne : (A.image f).card ≠ 2 * k := by
      rw [Finset.card_image_of_injective A hf.injective]
      have hle : A.card ≤ M := by simpa using Finset.card_le_univ A
      omega
    rw [extPow_twoForm_card S k (A.image f) hne, mul_zero]

end SecantQuant
