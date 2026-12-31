import ReedLogFree.ChainEnds
import ReedLogFree.Analytic

/-!
# Two-way count (Lemma 4) and recursive chain expectation bound (Lemma 6)

Implements Section 4 of the proof:
- Subfamilies `subfamily G k t W I ch` and distance-2 indicator `beta`.
- Lemma 4: two-way transfer injection + Lemma 3 + quadratic inequality.
- Walk counting bound `numWalks` and Lemma 6: `E c_x ≤ m_1 + D J_0 ρ^{J_0} B`.
-/

namespace ReedLogFree

section TwoWay

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Subfamily `A` of `C(W, I)` matching a chain prescription `ch`. -/
def subfamily (k t : ℕ) (W I : Finset V) (ch : Chain V k) : Finset (V → Option (Fin k)) :=
  (condColorings G k t W I).filter fun φ => ch.Matches φ

@[simp] lemma mem_subfamily {k t : ℕ} {W I : Finset V} {ch : Chain V k}
    {φ : V → Option (Fin k)} :
    φ ∈ subfamily G k t W I ch ↔ φ ∈ condColorings G k t W I ∧ ch.Matches φ := by
  simp [subfamily]

/-- Indicator `β(h)`: `1` if `h` is free and some `b ∈ I` within distance 2 of `h` has
`H_b ≥ t - 1`, and `0` otherwise. -/
noncomputable def beta {k : ℕ} (t : ℕ) (W I : Finset V) (φ : V → Option (Fin k)) (h : V) : ℝ :=
  if h ∈ freeSet φ W ∧ ∃ b ∈ I, b ∈ ball2 G h ∧ t - 1 ≤ H G φ W b then 1 else 0

lemma beta_nonneg {k : ℕ} (t : ℕ) (W I : Finset V) (φ : V → Option (Fin k)) (h : V) :
    0 ≤ beta G t W I φ h := by
  unfold beta; split_ifs <;> norm_num

lemma beta_eq_zero_of_not_free {k : ℕ} (t : ℕ) (W I : Finset V) (φ : V → Option (Fin k))
    {h : V} (hh : h ∉ freeSet φ W) : beta G t W I φ h = 0 := by
  unfold beta
  simp [hh]

/-- Pointwise quadratic inequality: if `0 ≤ G*`, `0 ≤ T ≤ N * G*`, then `2 m T - m^2 G* ≤ N T`. -/
private lemma quad_trick {T N Gs m : ℝ} (hGs : 0 ≤ Gs) (hT : 0 ≤ T) (hle : T ≤ N * Gs) :
    2 * m * T - m ^ 2 * Gs ≤ N * T := by
  by_cases hGs0 : Gs = 0
  · subst hGs0
    have hT0 : T = 0 := le_antisymm (by simpa using hle) hT
    simp [hT0]
  · have hGs_pos : 0 < Gs := lt_of_le_of_ne hGs (Ne.symm hGs0)
    have hsq : 0 ≤ (T - m * Gs) ^ 2 := sq_nonneg _
    have h1 : (2 * m * T - m ^ 2 * Gs) * Gs ≤ T ^ 2 := by nlinarith
    have h2 : T ^ 2 ≤ (N * T) * Gs := by
      calc T ^ 2 = T * T := sq T
        _ ≤ (N * Gs) * T := mul_le_mul_of_nonneg_right hle hT
        _ = (N * T) * Gs := by ring
    nlinarith

/-- **Lemma 4.** Two-way count inequality for a prescribed chain `ch`. -/
theorem lemma4 {k D w s t : ℕ} {W I : Finset V}
    (hwD : w ≤ D) (hkD : k ≤ D)
    (hdelta : (w : ℝ) + 2 * (s : ℝ) ≤ 2 * (k : ℝ) - D)
    (hD : ∀ v : V, (G.neighborFinset v).card ≤ D)
    (hcf : G.CliqueFree (w + 1))
    {ch : Chain V k} (hval : ch.Valid)
    {m : ℝ} (hmw : m < (w : ℝ))
    (hm' : 8 ≤ mStep D w s ch.depth m) :
    let m' := mStep D w s ch.depth m
    let κ := (w : ℝ) + 2 * s - ch.depth - 1 + 2 * m + m'
    κ * ∑ φ ∈ subfamily G k t W I ch,
          (ch.Tval G (freeSet φ W) - m * ch.Gstar G (freeSet φ W))
      ≤ ∑ φ ∈ subfamily G k t W I ch, ∑ γ ∈ Finset.univ \ ch.usedColors,
          ((Chain.step ch γ (colorClass φ γ)).Tval G (freeSet φ W) -
            m' * (Chain.step ch γ (colorClass φ γ)).Gstar G (freeSet φ W))
        + (D : ℝ) * ∑ φ ∈ subfamily G k t W I ch,
            ∑ h ∈ ch.K G ∩ freeSet φ W, beta G t W I φ h := by
  intro m' κ
  set A := subfamily G k t W I ch
  let goodDonors : (V → Option (Fin k)) → V → Finset V := fun φ h =>
    (donorSetOutside G φ ch.usedColors h).filter fun y =>
      transfer φ h y ∈ condColorings G k t W I
  -- Step 1: Lower bound on weighted good transfers
  have hlower_each : ∀ φ ∈ A, ∀ h ∈ ch.K G ∩ freeSet φ W,
      ((w : ℝ) + 2 * s + ((ch.K G ∩ freeSet φ W).card : ℝ) - 1 - ch.depth) *
          ch.Gval G (freeSet φ W) h - (D : ℝ) * beta G t W I φ h
        ≤ ∑ _y ∈ goodDonors φ h, ch.Gval G (freeSet φ W) h := by
    intro φ hφ h hh
    have hφ_cond : φ ∈ condColorings G k t W I := (mem_subfamily G).mp hφ |>.1
    have hmatch : ch.Matches φ := (mem_subfamily G).mp hφ |>.2
    have hmax : IsMaxPartial G k φ := (mem_condColorings G).mp hφ_cond |>.1
    have hhK : h ∈ ch.K G := (Finset.mem_inter.mp hh).1
    have hhF : h ∈ freeSet φ W := (Finset.mem_inter.mp hh).2
    have hh_blank : φ h = none := (mem_freeSet.mp hhF).1
    have hG_nn : 0 ≤ ch.Gval G (freeSet φ W) h := ch.Gval_nonneg G (freeSet φ W) h
    have hG_le1 : ch.Gval G (freeSet φ W) h ≤ 1 := ch.Gstar_le_one G ((freeSet φ W).erase h)
    -- Blank neighbors of h ≥ N - 1 by Lemma 1
    have hbl_ge : ((ch.K G ∩ freeSet φ W).card : ℝ) - 1 ≤
        ((G.neighborFinset h ∩ blankSet φ).card : ℝ) := by
      have hsub : (ch.K G ∩ freeSet φ W).erase h ⊆ G.neighborFinset h ∩ blankSet φ := by
        intro v hv
        have hvh : v ≠ h := (Finset.mem_erase.mp hv).1
        have hvKF : v ∈ ch.K G ∩ freeSet φ W := (Finset.mem_erase.mp hv).2
        have hcl := lemma1_blank_clique G hval hmax hmatch
        have hadj : G.Adj h v := hcl
          (Finset.mem_coe.mpr (Finset.inter_subset_inter_left (freeSet_subset_blankSet φ W) hh))
          (Finset.mem_coe.mpr (Finset.inter_subset_inter_left (freeSet_subset_blankSet φ W) hvKF))
          hvh.symm
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G h v).mpr hadj,
          freeSet_subset_blankSet φ W (Finset.mem_inter.mp hvKF).2⟩
      have hcard_er : (ch.K G ∩ freeSet φ W).card - 1 ≤ (G.neighborFinset h ∩ blankSet φ).card := by
        rw [← Finset.card_erase_of_mem hh]
        exact Finset.card_le_card hsub
      have h1_le : 1 ≤ (ch.K G ∩ freeSet φ W).card := Finset.one_le_card.mpr ⟨h, hh⟩
      have hcast : (((ch.K G ∩ freeSet φ W).card - 1 : ℕ) : ℝ) ≤
          ((G.neighborFinset h ∩ blankSet φ).card : ℝ) := by exact_mod_cast hcard_er
      rw [Nat.cast_sub h1_le, Nat.cast_one] at hcast
      exact hcast
    -- Donor count outside J
    have hdon_ge : ((w : ℝ) + 2 * s + ((ch.K G ∩ freeSet φ W).card : ℝ) - 1 - ch.depth) ≤
        ((donorSetOutside G φ ch.usedColors h).card : ℝ) := by
      have hdb := donor_outside_count_bound G hD hmax (J := ch.usedColors) hh_blank
      rw [ch.card_usedColors hval] at hdb
      linarith
    -- Check if any donor exits C(W, I)
    by_cases hexit : ∃ y ∈ donorSetOutside G φ ch.usedColors h,
        transfer φ h y ∉ condColorings G k t W I
    · obtain ⟨y, hy_in, hy_exit⟩ := hexit
      have hy_don : IsDonor G φ h y :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hy_in).1).2
      obtain ⟨b, hbI, hb2, hbH⟩ := transfer_exit_cond G hφ_cond hhF hy_don hy_exit
      have hbeta1 : beta G t W I φ h = 1 := by
        unfold beta
        rw [if_pos ⟨hhF, b, hbI, hb2, hbH⟩]
      have hdon_le_D : ((donorSetOutside G φ ch.usedColors h).card : ℝ) ≤ (D : ℝ) := by
        have h1 : (donorSetOutside G φ ch.usedColors h).card ≤ (donorSet G φ h).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : (donorSet G φ h).card ≤ k := card_donorSet_le_k G hh_blank
        exact_mod_cast (h1.trans h2).trans hkD
      have hrhs_nn : 0 ≤ ∑ _y ∈ goodDonors φ h, ch.Gval G (freeSet φ W) h :=
        Finset.sum_nonneg fun _ _ => hG_nn
      rw [hbeta1, mul_one]
      have hcoef_le_D : (w : ℝ) + 2 * s + ((ch.K G ∩ freeSet φ W).card : ℝ) - 1 - ch.depth ≤ D :=
        hdon_ge.trans hdon_le_D
      have hmul_le : ((w : ℝ) + 2 * s + ((ch.K G ∩ freeSet φ W).card : ℝ) - 1 - ch.depth) *
          ch.Gval G (freeSet φ W) h ≤ (D : ℝ) := by
        calc ((w : ℝ) + 2 * s + ((ch.K G ∩ freeSet φ W).card : ℝ) - 1 - ch.depth) *
              ch.Gval G (freeSet φ W) h
            ≤ (D : ℝ) * ch.Gval G (freeSet φ W) h :=
              mul_le_mul_of_nonneg_right hcoef_le_D hG_nn
          _ ≤ (D : ℝ) * 1 := mul_le_mul_of_nonneg_left hG_le1 (Nat.cast_nonneg D)
          _ = (D : ℝ) := mul_one _
      linarith
    · push Not at hexit
      have hgood_eq : goodDonors φ h = donorSetOutside G φ ch.usedColors h := by
        ext y
        simp only [goodDonors, Finset.mem_filter, and_iff_left_iff_imp]
        exact hexit y
      rw [hgood_eq, Finset.sum_const, nsmul_eq_mul]
      have hbeta_nn : 0 ≤ (D : ℝ) * beta G t W I φ h :=
        mul_nonneg (Nat.cast_nonneg D) (beta_nonneg G t W I φ h)
      have hmul := mul_le_mul_of_nonneg_right hdon_ge hG_nn
      linarith
  have hlower :
      ∑ φ ∈ A, ((w : ℝ) + 2 * s + ((ch.K G ∩ freeSet φ W).card : ℝ) - 1 - ch.depth) *
          ch.Tval G (freeSet φ W)
        - (D : ℝ) * ∑ φ ∈ A, ∑ h ∈ ch.K G ∩ freeSet φ W, beta G t W I φ h
      ≤ ∑ φ ∈ A, ∑ h ∈ ch.K G ∩ freeSet φ W, ∑ _y ∈ goodDonors φ h, ch.Gval G (freeSet φ W) h := by
    have hsum_A :
        ∑ φ ∈ A, (∑ h ∈ ch.K G ∩ freeSet φ W,
          (((w : ℝ) + 2 * s + ((ch.K G ∩ freeSet φ W).card : ℝ) - 1 - ch.depth) *
              ch.Gval G (freeSet φ W) h - (D : ℝ) * beta G t W I φ h))
        ≤ ∑ φ ∈ A, ∑ h ∈ ch.K G ∩ freeSet φ W,
            ∑ _y ∈ goodDonors φ h, ch.Gval G (freeSet φ W) h :=
      Finset.sum_le_sum fun φ hφ => Finset.sum_le_sum fun h hh => hlower_each φ hφ h hh
    have hrew :
        ∑ φ ∈ A, (∑ h ∈ ch.K G ∩ freeSet φ W,
          (((w : ℝ) + 2 * s + ((ch.K G ∩ freeSet φ W).card : ℝ) - 1 - ch.depth) *
              ch.Gval G (freeSet φ W) h - (D : ℝ) * beta G t W I φ h))
        = ∑ φ ∈ A, ((w : ℝ) + 2 * s + ((ch.K G ∩ freeSet φ W).card : ℝ) - 1 - ch.depth) *
            ch.Tval G (freeSet φ W)
          - (D : ℝ) * ∑ φ ∈ A, ∑ h ∈ ch.K G ∩ freeSet φ W, beta G t W I φ h := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    linarith
  -- Step 2: Upper bound on weighted good transfers via injective transfer map
  have hupper :
      ∑ φ ∈ A, ∑ h ∈ ch.K G ∩ freeSet φ W, ∑ _y ∈ goodDonors φ h, ch.Gval G (freeSet φ W) h
      ≤ ∑ φ' ∈ A, ∑ γ ∈ Finset.univ \ ch.usedColors,
          ∑ y ∈ (Chain.step ch γ (colorClass φ' γ)).K G ∩ freeSet φ' W,
            ch.Gval G (freeSet φ' W) y := by
    by_cases hk0 : k = 0
    · subst hk0
      have hleft0 :
          ∑ φ ∈ A, ∑ h ∈ ch.K G ∩ freeSet φ W,
            ∑ _y ∈ goodDonors φ h, ch.Gval G (freeSet φ W) h = 0 := by
        apply Finset.sum_eq_zero; intro φ _
        apply Finset.sum_eq_zero; intro h _
        have hemp : goodDonors φ h = ∅ := by
          ext y
          simp only [goodDonors, donorSetOutside, donorSet, Finset.mem_filter,
            Finset.notMem_empty, iff_false]
          rintro ⟨⟨⟨_, hd⟩, _⟩, _⟩
          rcases hd.2 with ⟨c, _⟩
          exact Fin.elim0 c
        rw [hemp, Finset.sum_empty]
      rw [hleft0]
      exact Finset.sum_nonneg fun φ' _ => Finset.sum_nonneg fun γ _ =>
        Finset.sum_nonneg fun y _ => ch.Gval_nonneg G (freeSet φ' W) y
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      let c0 : Fin k := ⟨0, hkpos⟩
      let S_good := A.sigma fun φ => (ch.K G ∩ freeSet φ W).sigma fun h => goodDonors φ h
      let S_tgt := A.sigma fun φ' => (Finset.univ \ ch.usedColors).sigma fun γ =>
        (Chain.step ch γ (colorClass φ' γ)).K G ∩ freeSet φ' W
      let f : (Σ _ : V → Option (Fin k), Σ _ : V, V) →
          (Σ _ : V → Option (Fin k), Σ _ : Fin k, V) :=
        fun ⟨φ, ⟨h, y⟩⟩ => ⟨transfer φ h y, ⟨(φ y).getD c0, y⟩⟩
      let wt_tgt : (Σ _ : V → Option (Fin k), Σ _ : Fin k, V) → ℝ :=
        fun ⟨φ', ⟨_, y⟩⟩ => ch.Gval G (freeSet φ' W) y
      have hf_mem : ∀ x ∈ S_good, f x ∈ S_tgt := by
        rintro ⟨φ, ⟨h, y⟩⟩ hx
        simp only [S_good, Finset.mem_sigma] at hx
        rcases hx with ⟨hφ, hh, hy⟩
        have hφ_cond : φ ∈ condColorings G k t W I := (mem_subfamily G).mp hφ |>.1
        have hmatch : ch.Matches φ := (mem_subfamily G).mp hφ |>.2
        have hmax : IsMaxPartial G k φ := (mem_condColorings G).mp hφ_cond |>.1
        have hW : W ⊆ blankSet φ := (mem_condColorings G).mp hφ_cond |>.2.1
        have hhK : h ∈ ch.K G := (Finset.mem_inter.mp hh).1
        have hhF : h ∈ freeSet φ W := (Finset.mem_inter.mp hh).2
        have hy_out : y ∈ donorSetOutside G φ ch.usedColors h := (Finset.mem_filter.mp hy).1
        have htr_cond : transfer φ h y ∈ condColorings G k t W I := (Finset.mem_filter.mp hy).2
        have hdon : IsDonor G φ h y :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hy_out).1).2
        have hout : ∀ c ∈ ch.usedColors, φ y ≠ some c := (Finset.mem_filter.mp hy_out).2
        rcases hdon.color_eq with ⟨γ, hyγ, _⟩
        have hgetD : (φ y).getD c0 = γ := by simp [hyγ]
        have hγ_not : γ ∉ ch.usedColors := fun hc => hout γ hc hyγ
        have htr_match : ch.Matches (transfer φ h y) := by
          apply Chain.matches_of_eq_on_used hmatch
          intro c hc
          exact colorClass_transfer_ne G hdon (hout c hc)
        have hrev : IsDonor G (transfer φ h y) y h := isDonor_transfer_rev G hmax.1 hdon
        have hcell : y ∈ cell G (colorClass (transfer φ h y) γ) h := by
          rw [mem_cell]
          exact hrev.unique_color G (by rw [transfer_apply_h, hyγ])
        have hyF' : y ∈ freeSet (transfer φ h y) W := by
          rw [freeSet_transfer G hW (mem_freeSet.mp hhF).2 hdon]
          exact Finset.mem_insert_self y _
        simp only [S_tgt, A, f, hgetD, Finset.mem_sigma, mem_subfamily, Finset.mem_sdiff,
          Finset.mem_univ, true_and, Finset.mem_inter, Chain.mem_K_step]
        exact ⟨⟨htr_cond, htr_match⟩, hγ_not, ⟨h, hhK, hcell⟩, hyF'⟩
      have hf_inj : Set.InjOn f (↑S_good : Set _) := by
        rintro ⟨φ₁, ⟨h₁, y₁⟩⟩ hx₁ ⟨φ₂, ⟨h₂, y₂⟩⟩ hx₂ heq
        simp only [Finset.mem_coe, S_good, Finset.mem_sigma] at hx₁ hx₂
        rcases hx₁ with ⟨hφ₁, hh₁, hy₁⟩
        rcases hx₂ with ⟨hφ₂, hh₂, hy₂⟩
        have hφ₁_max := ((mem_condColorings G).mp ((mem_subfamily G).mp hφ₁).1).1
        have hφ₂_max := ((mem_condColorings G).mp ((mem_subfamily G).mp hφ₂).1).1
        have hdon₁ : IsDonor G φ₁ h₁ y₁ :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy₁).1).1).2
        have hdon₂ : IsDonor G φ₂ h₂ y₂ :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy₂).1).1).2
        rcases hdon₁.color_eq with ⟨γ₁, hy₁γ, _⟩
        rcases hdon₂.color_eq with ⟨γ₂, hy₂γ, _⟩
        simp only [f, hy₁γ, hy₂γ, Option.getD_some, Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨htr_eq, hγ_eq, hy_eq⟩
        subst hγ_eq hy_eq
        have hrev₁ := isDonor_transfer_rev G hφ₁_max.1 hdon₁
        have hrev₂ := isDonor_transfer_rev G hφ₂_max.1 hdon₂
        have hset₁ : G.neighborFinset y₁ ∩ colorClass (transfer φ₁ h₁ y₁) γ₁ = {h₁} :=
          hrev₁.unique_color G (by rw [transfer_apply_h, hy₁γ])
        have hset₂ : G.neighborFinset y₁ ∩ colorClass (transfer φ₂ h₂ y₁) γ₁ = {h₂} :=
          hrev₂.unique_color G (by rw [transfer_apply_h, hy₂γ])
        rw [htr_eq] at hset₁
        rw [hset₁] at hset₂
        have hh_eq : h₁ = h₂ := Finset.singleton_injective hset₂
        subst hh_eq
        have hφ_eq : φ₁ = φ₂ := by
          rw [← transfer_involutive G hdon₁, ← transfer_involutive G hdon₂, htr_eq]
        subst hφ_eq
        rfl
      have hwt_eq : ∀ x ∈ S_good, wt_tgt (f x) = ch.Gval G (freeSet x.1 W) x.2.1 := by
        rintro ⟨φ, ⟨h, y⟩⟩ hx
        simp only [S_good, Finset.mem_sigma] at hx
        rcases hx with ⟨hφ, hh, hy⟩
        have hW : W ⊆ blankSet φ := ((mem_condColorings G).mp ((mem_subfamily G).mp hφ).1).2.1
        have hhF : h ∈ freeSet φ W := (Finset.mem_inter.mp hh).2
        have hdon : IsDonor G φ h y :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).2
        simp only [wt_tgt, f, Chain.Gval]
        rw [freeSet_transfer_erase G hW (mem_freeSet.mp hhF).2 hdon]
      have hsum_good :
          ∑ φ ∈ A, ∑ h ∈ ch.K G ∩ freeSet φ W,
            ∑ _y ∈ goodDonors φ h, ch.Gval G (freeSet φ W) h =
          ∑ x ∈ S_good, ch.Gval G (freeSet x.1 W) x.2.1 := by
        simp only [S_good, Finset.sum_sigma]
      have hsum_tgt :
          ∑ φ' ∈ A, ∑ γ ∈ Finset.univ \ ch.usedColors,
            ∑ y ∈ (Chain.step ch γ (colorClass φ' γ)).K G ∩ freeSet φ' W,
              ch.Gval G (freeSet φ' W) y =
          ∑ z ∈ S_tgt, wt_tgt z := by
        simp only [S_tgt, wt_tgt, Finset.sum_sigma]
      rw [hsum_good, hsum_tgt]
      calc ∑ x ∈ S_good, ch.Gval G (freeSet x.1 W) x.2.1
          = ∑ x ∈ S_good, wt_tgt (f x) :=
            Finset.sum_congr rfl fun x hx => (hwt_eq x hx).symm
        _ = ∑ z ∈ S_good.image f, wt_tgt z := (Finset.sum_image hf_inj).symm
        _ ≤ ∑ z ∈ S_tgt, wt_tgt z :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hf_mem)
              (fun z _ _ => ch.Gval_nonneg G (freeSet z.1 W) z.2.2)
  -- Step 3: Apply Lemma 3 to each φ ∈ A and combine with quadratic trick and (5)
  have hlem3 :
      ∑ φ ∈ A, ∑ γ ∈ Finset.univ \ ch.usedColors,
        ∑ y ∈ (Chain.step ch γ (colorClass φ γ)).K G ∩ freeSet φ W, ch.Gval G (freeSet φ W) y
      ≤ ∑ φ ∈ A,
          (((w : ℝ) - (ch.K G ∩ freeSet φ W).card) * (m' + 3 / 4) * ch.Gstar G (freeSet φ W)
            + 3 * (D : ℝ) * ch.Gstar G (freeSet φ W)
            + ∑ γ ∈ Finset.univ \ ch.usedColors,
                ((Chain.step ch γ (colorClass φ γ)).Tval G (freeSet φ W)
                  - m' * (Chain.step ch γ (colorClass φ γ)).Gstar G (freeSet φ W))) := by
    apply Finset.sum_le_sum
    intro φ hφ
    have hmax := ((mem_condColorings G).mp ((mem_subfamily G).mp hφ).1).1
    have hmatch := ((mem_subfamily G).mp hφ).2
    exact lemma3 G hwD hD hcf hval W hmax hmatch hm'
  have hcombined :
      ∑ φ ∈ A, ((w : ℝ) + 2 * s + ((ch.K G ∩ freeSet φ W).card : ℝ) - 1 - ch.depth) *
          ch.Tval G (freeSet φ W)
      ≤ ∑ φ ∈ A,
          (((w : ℝ) - (ch.K G ∩ freeSet φ W).card) * (m' + 3 / 4) * ch.Gstar G (freeSet φ W)
            + 3 * (D : ℝ) * ch.Gstar G (freeSet φ W)
            + ∑ γ ∈ Finset.univ \ ch.usedColors,
                ((Chain.step ch γ (colorClass φ γ)).Tval G (freeSet φ W)
                  - m' * (Chain.step ch γ (colorClass φ γ)).Gstar G (freeSet φ W)))
        + (D : ℝ) * ∑ φ ∈ A, ∑ h ∈ ch.K G ∩ freeSet φ W, beta G t W I φ h := by
    linarith
  -- Pointwise algebraic step for each φ ∈ A using quadratic trick and mStep_identity
  have hid : (w : ℝ) * m' + (3 / 4 : ℝ) * w + 3 * D + m ^ 2 = κ * m :=
    mStep_identity hmw
  have hpt : ∀ φ ∈ A,
      κ * (ch.Tval G (freeSet φ W) - m * ch.Gstar G (freeSet φ W))
      ≤ ((w : ℝ) + 2 * s + ((ch.K G ∩ freeSet φ W).card : ℝ) - 1 - ch.depth) *
            ch.Tval G (freeSet φ W)
        - (((w : ℝ) - (ch.K G ∩ freeSet φ W).card) * (m' + 3 / 4) * ch.Gstar G (freeSet φ W)
            + 3 * (D : ℝ) * ch.Gstar G (freeSet φ W)) := by
    intro φ _
    set T := ch.Tval G (freeSet φ W)
    set Gs := ch.Gstar G (freeSet φ W)
    set N : ℝ := ((ch.K G ∩ freeSet φ W).card : ℝ)
    have hGs_nn : 0 ≤ Gs := ch.Gstar_nonneg G (freeSet φ W)
    have hT_nn : 0 ≤ T := ch.Tval_nonneg G (freeSet φ W)
    have hN_nn : 0 ≤ N := Nat.cast_nonneg _
    have hT_le : T ≤ N * Gs := ch.Tval_le_card_mul_Gstar G (freeSet φ W)
    have hm'T : m' * T ≤ N * m' * Gs := by
      have hm'_nn : 0 ≤ m' := by linarith
      nlinarith
    have hquad : 2 * m * T - m ^ 2 * Gs ≤ N * T := quad_trick hGs_nn hT_nn hT_le
    have h34 : 0 ≤ (3 / 4 : ℝ) * N * Gs := by positivity
    have hκ_def : κ = (w : ℝ) + 2 * s - ch.depth - 1 + 2 * m + m' := rfl
    nlinarith [hid, hκ_def]
  have hsum_pt := Finset.sum_le_sum hpt
  rw [← Finset.mul_sum] at hsum_pt
  have hsplit_rhs :
      ∑ φ ∈ A,
        (((w : ℝ) - (ch.K G ∩ freeSet φ W).card) * (m' + 3 / 4) * ch.Gstar G (freeSet φ W)
          + 3 * (D : ℝ) * ch.Gstar G (freeSet φ W)
          + ∑ γ ∈ Finset.univ \ ch.usedColors,
              ((Chain.step ch γ (colorClass φ γ)).Tval G (freeSet φ W)
                - m' * (Chain.step ch γ (colorClass φ γ)).Gstar G (freeSet φ W)))
      = (∑ φ ∈ A,
          (((w : ℝ) - (ch.K G ∩ freeSet φ W).card) * (m' + 3 / 4) * ch.Gstar G (freeSet φ W)
            + 3 * (D : ℝ) * ch.Gstar G (freeSet φ W)))
        + ∑ φ ∈ A, ∑ γ ∈ Finset.univ \ ch.usedColors,
            ((Chain.step ch γ (colorClass φ γ)).Tval G (freeSet φ W)
              - m' * (Chain.step ch γ (colorClass φ γ)).Gstar G (freeSet φ W)) :=
    Finset.sum_add_distrib
  conv at hsum_pt => rhs; rw [Finset.sum_sub_distrib]
  rw [hsplit_rhs] at hcombined
  linarith

/-! ### Walk counting and Lemma 6 -/

/-- Number of free vertices having `x` as a donor (`0` if `x` is blank). -/
def donorCount {k : ℕ} (φ : V → Option (Fin k)) (W : Finset V) (x : V) : ℕ :=
  if (φ x).isSome then (recipSet G φ W x).card else 0

/-- Number of walks of length `r` in `G` from `u` to `h`. -/
def numWalks (u : V) : ℕ → V → ℕ
  | 0, h => if h = u then 1 else 0
  | r + 1, h => ∑ v ∈ G.neighborFinset u, numWalks v r h

lemma sum_numWalks_le {D : ℕ} (hD : ∀ v : V, (G.neighborFinset v).card ≤ D)
    (u : V) (r : ℕ) : ∑ h : V, numWalks G u r h ≤ D ^ r := by
  induction r generalizing u with
  | zero =>
    simp [numWalks]
  | succ r ih =>
    simp only [numWalks]
    rw [Finset.sum_comm]
    calc ∑ v ∈ G.neighborFinset u, ∑ h : V, numWalks G v r h
        ≤ ∑ _v ∈ G.neighborFinset u, D ^ r := Finset.sum_le_sum fun v _ => ih v
      _ = (G.neighborFinset u).card * D ^ r := by simp
      _ ≤ D * D ^ r := Nat.mul_le_mul_right _ (hD u)
      _ = D ^ (r + 1) := by rw [pow_succ']

/-- Number of `r`-step distinct-color extensions of `ch` matching `φ` whose final set `K`
contains `h`. -/
def phiCount {k : ℕ} (ch : Chain V k) (φ : V → Option (Fin k)) : ℕ → V → ℕ
  | 0, h => if h ∈ ch.K G then 1 else 0
  | r + 1, h =>
    ∑ γ ∈ Finset.univ \ ch.usedColors,
      phiCount (Chain.step ch γ (colorClass φ γ)) φ r h

lemma phiCount_le_sum_numWalks {k : ℕ} (ch : Chain V k) (φ : V → Option (Fin k))
    (r : ℕ) (h : V) :
    phiCount G ch φ r h ≤ ∑ u ∈ ch.K G, numWalks G u r h := by
  induction r generalizing ch with
  | zero =>
    simp only [phiCount, numWalks]
    by_cases hh : h ∈ ch.K G
    · rw [if_pos hh, Finset.sum_ite_eq (ch.K G) h, if_pos hh]
    · rw [if_neg hh, Finset.sum_ite_eq (ch.K G) h, if_neg hh]
  | succ r ih =>
    simp only [phiCount]
    calc ∑ γ ∈ Finset.univ \ ch.usedColors,
          phiCount G (Chain.step ch γ (colorClass φ γ)) φ r h
        ≤ ∑ γ ∈ Finset.univ \ ch.usedColors,
            ∑ v ∈ (Chain.step ch γ (colorClass φ γ)).K G, numWalks G v r h :=
          Finset.sum_le_sum fun γ _ => ih _
      _ = ∑ γ ∈ Finset.univ \ ch.usedColors,
            ∑ u ∈ ch.K G, ∑ v ∈ cell G (colorClass φ γ) u, numWalks G v r h := by
          apply Finset.sum_congr rfl; intro γ _
          simp only [Chain.K]
          rw [Finset.sum_biUnion]
          intro u₁ _ u₂ _ hne
          exact cell_disjoint G (colorClass φ γ) hne
      _ = ∑ u ∈ ch.K G, ∑ γ ∈ Finset.univ \ ch.usedColors,
            ∑ v ∈ cell G (colorClass φ γ) u, numWalks G v r h := Finset.sum_comm
      _ ≤ ∑ u ∈ ch.K G, numWalks G u (r + 1) h := by
          apply Finset.sum_le_sum
          intro u _
          simp only [numWalks]
          cases hfu : φ u with
          | none =>
            have h0 : ∀ γ ∈ Finset.univ \ ch.usedColors,
                cell G (colorClass φ γ) u = ∅ := by
              intro γ _
              ext v
              simp only [mem_cell, Finset.notMem_empty, iff_false]
              intro heq
              have hu_mem : u ∈ G.neighborFinset v ∩ colorClass φ γ := by rw [heq]; simp
              have huc : φ u = some γ := mem_colorClass.mp (Finset.mem_inter.mp hu_mem).2
              rw [hfu] at huc; cases huc
            have hsum0 : ∑ γ ∈ Finset.univ \ ch.usedColors,
                ∑ v ∈ cell G (colorClass φ γ) u, numWalks G v r h = 0 := by
              apply Finset.sum_eq_zero; intro γ hγ; rw [h0 γ hγ, Finset.sum_empty]
            rw [hsum0]; exact Nat.zero_le _
          | some γ₀ =>
            have hother : ∀ γ ∈ Finset.univ \ ch.usedColors, γ ≠ γ₀ →
                cell G (colorClass φ γ) u = ∅ := by
              intro γ _ hne
              ext v
              simp only [mem_cell, Finset.notMem_empty, iff_false]
              intro heq
              have hu_mem : u ∈ G.neighborFinset v ∩ colorClass φ γ := by rw [heq]; simp
              have huc : φ u = some γ := mem_colorClass.mp (Finset.mem_inter.mp hu_mem).2
              rw [hfu] at huc
              exact hne (Option.some.inj huc).symm
            have hle_single :
                ∑ γ ∈ Finset.univ \ ch.usedColors,
                  ∑ v ∈ cell G (colorClass φ γ) u, numWalks G v r h ≤
                ∑ v ∈ cell G (colorClass φ γ₀) u, numWalks G v r h := by
              by_cases hγ₀ : γ₀ ∈ Finset.univ \ ch.usedColors
              · rw [← Finset.add_sum_erase _ _ hγ₀]
                have hrest0 : ∑ γ ∈ (Finset.univ \ ch.usedColors).erase γ₀,
                    ∑ v ∈ cell G (colorClass φ γ) u, numWalks G v r h = 0 := by
                  apply Finset.sum_eq_zero; intro γ hγ
                  rw [hother γ (Finset.mem_erase.mp hγ).2 (Finset.mem_erase.mp hγ).1,
                    Finset.sum_empty]
                rw [hrest0, add_zero]
              · have h0 : ∑ γ ∈ Finset.univ \ ch.usedColors,
                    ∑ v ∈ cell G (colorClass φ γ) u, numWalks G v r h = 0 := by
                  apply Finset.sum_eq_zero; intro γ hγ
                  rw [hother γ hγ (fun heq => hγ₀ (heq ▸ hγ)), Finset.sum_empty]
                rw [h0]; exact Nat.zero_le _
            have hsub : cell G (colorClass φ γ₀) u ⊆ G.neighborFinset u := by
              intro v hv
              exact (SimpleGraph.mem_neighborFinset G u v).mpr (cell_adj G hv).symm
            exact hle_single.trans (Finset.sum_le_sum_of_subset hsub)

/-- Weighted error sum at depth offset `r` for a fixed coloring `φ` and chain `ch`. -/
noncomputable def phiErrSum {k : ℕ} (t : ℕ) (W I : Finset V)
    (ch : Chain V k) (φ : V → Option (Fin k)) (r : ℕ) : ℝ :=
  ∑ h : V, (phiCount G ch φ r h : ℝ) * beta G t W I φ h

lemma phiErrSum_zero {k : ℕ} (t : ℕ) (W I : Finset V)
    (ch : Chain V k) (φ : V → Option (Fin k)) :
    phiErrSum G t W I ch φ 0 = ∑ h ∈ ch.K G ∩ freeSet φ W, beta G t W I φ h := by
  unfold phiErrSum
  simp only [phiCount]
  calc ∑ h : V, ((if h ∈ ch.K G then 1 else 0 : ℕ) : ℝ) * beta G t W I φ h
      = ∑ h ∈ ch.K G, beta G t W I φ h := by
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ h ∈ ch.K G ∩ freeSet φ W, beta G t W I φ h := by
        symm
        apply Finset.sum_subset Finset.inter_subset_left
        intro h hhK hh_not
        have hh_notF : h ∉ freeSet φ W := fun hf => hh_not (Finset.mem_inter.mpr ⟨hhK, hf⟩)
        exact beta_eq_zero_of_not_free G t W I φ hh_notF

lemma phiErrSum_succ {k : ℕ} (t : ℕ) (W I : Finset V)
    (ch : Chain V k) (φ : V → Option (Fin k)) (r : ℕ) :
    phiErrSum G t W I ch φ (r + 1) =
      ∑ γ ∈ Finset.univ \ ch.usedColors,
        phiErrSum G t W I (Chain.step ch γ (colorClass φ γ)) φ r := by
  unfold phiErrSum
  simp only [phiCount, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- Partition identity: summing over all color classes `A : Finset V` of `subfamily (step ch γ A)`
recovers the sum over `subfamily ch`. -/
private lemma sum_subfamily_step {k t : ℕ} {W I : Finset V} (ch : Chain V k) (γ : Fin k)
    (f : (V → Option (Fin k)) → Finset V → ℝ) :
    ∑ A : Finset V, ∑ φ ∈ subfamily G k t W I (Chain.step ch γ A), f φ A =
      ∑ φ ∈ subfamily G k t W I ch, f φ (colorClass φ γ) := by
  have h1 : ∀ A : Finset V,
      subfamily G k t W I (Chain.step ch γ A) =
        (subfamily G k t W I ch).filter fun φ => A = colorClass φ γ := by
    intro A; ext φ; simp only [mem_subfamily, Chain.Matches, Finset.mem_filter, and_assoc]
  simp_rw [h1, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro φ _
  rw [Finset.sum_ite_eq' Finset.univ (colorClass φ γ)]
  simp

/-- Downward induction on `d = J₀ - ch.depth` for the recursive chain excess `E_j`. -/
private lemma excess_bound_rec {k D w s t J₀ : ℕ} {W I : Finset V} {y : ℝ}
    (hwD : w ≤ D) (hkD : k ≤ D) (hdelta : (w : ℝ) + 2 * s ≤ 2 * k - D)
    (hD : ∀ v : V, (G.neighborFinset v).card ≤ D) (hcf : G.CliqueFree (w + 1))
    (hw2s_pos : (0 : ℝ) < (w : ℝ) + 2 * s)
    (hJ₀_ge : (w : ℝ) ≤ mSeq D w s y J₀)
    (hJ₀_steps : ∀ j, 1 ≤ j → j < J₀ →
      mSeq D w s y j < (w : ℝ) ∧ 8 ≤ mSeq D w s y j ∧
      mSeq D w s y j ≤ mSeq D w s y (j + 1) ∧
      (w : ℝ) + 2 * s ≤ kappaVal D w s y j) :
    ∀ d : ℕ, ∀ ch : Chain V k, ch.Valid → 1 ≤ ch.depth → ch.depth ≤ J₀ →
      J₀ - ch.depth = d →
      max 0 (∑ φ ∈ subfamily G k t W I ch,
        (ch.Tval G (freeSet φ W) - mSeq D w s y ch.depth * ch.Gstar G (freeSet φ W)))
      ≤ ∑ r ∈ Finset.range d,
          (D : ℝ) * (((w : ℝ) + 2 * s) ^ (r + 1))⁻¹ *
            ∑ φ ∈ subfamily G k t W I ch, phiErrSum G t W I ch φ r := by
  intro d
  induction d with
  | zero =>
    intro ch hval _ hle hdiff
    have hdep : ch.depth = J₀ := by omega
    rw [Finset.range_zero, Finset.sum_empty]
    apply max_le le_rfl
    apply Finset.sum_nonpos
    intro φ hφ
    have hmax := ((mem_condColorings G).mp ((mem_subfamily G).mp hφ).1).1
    have hmatch := ((mem_subfamily G).mp hφ).2
    have hN_le : ((ch.K G ∩ freeSet φ W).card : ℝ) ≤ (w : ℝ) := by
      exact_mod_cast lemma1_free_card_le_w G hcf hval W hmax hmatch
    have hT_le := ch.Tval_le_card_mul_Gstar G (freeSet φ W)
    have hGs_nn := ch.Gstar_nonneg G (freeSet φ W)
    rw [hdep]
    have hwm : (w : ℝ) * ch.Gstar G (freeSet φ W) ≤ mSeq D w s y J₀ * ch.Gstar G (freeSet φ W) :=
      mul_le_mul_of_nonneg_right hJ₀_ge hGs_nn
    have hNw : ((ch.K G ∩ freeSet φ W).card : ℝ) * ch.Gstar G (freeSet φ W) ≤
        (w : ℝ) * ch.Gstar G (freeSet φ W) :=
      mul_le_mul_of_nonneg_right hN_le hGs_nn
    linarith
  | succ d ih =>
    intro ch hval hge1 hle hdiff
    have hlt : ch.depth < J₀ := by omega
    obtain ⟨hmj_lt, hmj_ge8, hmj_le_next, hkappa_ge⟩ := hJ₀_steps ch.depth hge1 hlt
    have hm_step_eq : mSeq D w s y (ch.depth + 1) = mStep D w s ch.depth (mSeq D w s y ch.depth) := by
      obtain ⟨r, hr⟩ : ∃ r, ch.depth = r + 1 := ⟨ch.depth - 1, (Nat.sub_add_cancel hge1).symm⟩
      rw [hr]
      show mSeq D w s y (r + 2) = _
      simp only [mSeq]
      rw [if_pos (hr ▸ hmj_lt)]
    have hm'_ge8 : 8 ≤ mStep D w s ch.depth (mSeq D w s y ch.depth) := by
      rw [← hm_step_eq]; linarith
    have hlem4 := lemma4 G (t := t) (W := W) (I := I) hwD hkD hdelta hD hcf hval hmj_lt hm'_ge8
    dsimp only at hlem4
    rw [← hm_step_eq] at hlem4
    set κ := kappaVal D w s y ch.depth
    have hκ_eq : (w : ℝ) + 2 * s - ch.depth - 1 + 2 * mSeq D w s y ch.depth +
        mSeq D w s y (ch.depth + 1) = κ := rfl
    rw [hκ_eq] at hlem4
    have hκ_pos : 0 < κ := lt_of_lt_of_le hw2s_pos hkappa_ge
    -- Rewrite the double sum over γ and A and apply IH to each step extension
    have hstep_sum :
        ∑ φ ∈ subfamily G k t W I ch, ∑ γ ∈ Finset.univ \ ch.usedColors,
          ((Chain.step ch γ (colorClass φ γ)).Tval G (freeSet φ W) -
            mSeq D w s y (ch.depth + 1) *
              (Chain.step ch γ (colorClass φ γ)).Gstar G (freeSet φ W))
        ≤ ∑ r ∈ Finset.range d,
            (D : ℝ) * (((w : ℝ) + 2 * s) ^ (r + 1))⁻¹ *
              ∑ φ ∈ subfamily G k t W I ch, phiErrSum G t W I ch φ (r + 1) := by
      rw [Finset.sum_comm]
      have h1 :
          ∑ γ ∈ Finset.univ \ ch.usedColors,
            ∑ φ ∈ subfamily G k t W I ch,
              ((Chain.step ch γ (colorClass φ γ)).Tval G (freeSet φ W) -
                mSeq D w s y (ch.depth + 1) *
                  (Chain.step ch γ (colorClass φ γ)).Gstar G (freeSet φ W))
          = ∑ γ ∈ Finset.univ \ ch.usedColors, ∑ A : Finset V,
              ∑ φ ∈ subfamily G k t W I (Chain.step ch γ A),
                ((Chain.step ch γ A).Tval G (freeSet φ W) -
                  mSeq D w s y (ch.depth + 1) *
                    (Chain.step ch γ A).Gstar G (freeSet φ W)) := by
        apply Finset.sum_congr rfl; intro γ _
        symm
        exact sum_subfamily_step G ch γ fun φ A =>
          (Chain.step ch γ A).Tval G (freeSet φ W) -
            mSeq D w s y (ch.depth + 1) * (Chain.step ch γ A).Gstar G (freeSet φ W)
      rw [h1]
      calc ∑ γ ∈ Finset.univ \ ch.usedColors, ∑ A : Finset V,
            ∑ φ ∈ subfamily G k t W I (Chain.step ch γ A),
              ((Chain.step ch γ A).Tval G (freeSet φ W) -
                mSeq D w s y (ch.depth + 1) * (Chain.step ch γ A).Gstar G (freeSet φ W))
          ≤ ∑ γ ∈ Finset.univ \ ch.usedColors, ∑ A : Finset V,
              max 0 (∑ φ ∈ subfamily G k t W I (Chain.step ch γ A),
                ((Chain.step ch γ A).Tval G (freeSet φ W) -
                  mSeq D w s y (ch.depth + 1) * (Chain.step ch γ A).Gstar G (freeSet φ W))) := by
            apply Finset.sum_le_sum; intro γ _
            apply Finset.sum_le_sum; intro A _
            exact le_max_right _ _
        _ ≤ ∑ γ ∈ Finset.univ \ ch.usedColors, ∑ A : Finset V,
              ∑ r ∈ Finset.range d,
                (D : ℝ) * (((w : ℝ) + 2 * s) ^ (r + 1))⁻¹ *
                  ∑ φ ∈ subfamily G k t W I (Chain.step ch γ A),
                    phiErrSum G t W I (Chain.step ch γ A) φ r := by
            apply Finset.sum_le_sum; intro γ hγ
            apply Finset.sum_le_sum; intro A _
            have hval' : (Chain.step ch γ A).Valid := ⟨hval, (Finset.mem_sdiff.mp hγ).2⟩
            have hdep' : (Chain.step ch γ A).depth = ch.depth + 1 := rfl
            exact ih (Chain.step ch γ A) hval' (by omega) (by omega) (by omega)
        _ = ∑ r ∈ Finset.range d,
              (D : ℝ) * (((w : ℝ) + 2 * s) ^ (r + 1))⁻¹ *
                ∑ φ ∈ subfamily G k t W I ch, phiErrSum G t W I ch φ (r + 1) := by
            trans (∑ γ ∈ Finset.univ \ ch.usedColors, ∑ r ∈ Finset.range d,
              (D : ℝ) * (((w : ℝ) + 2 * s) ^ (r + 1))⁻¹ *
                ∑ φ ∈ subfamily G k t W I ch,
                  phiErrSum G t W I (Chain.step ch γ (colorClass φ γ)) φ r)
            · apply Finset.sum_congr rfl; intro γ _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro r _
              rw [← Finset.mul_sum]
              congr 1
              exact sum_subfamily_step G ch γ fun φ A =>
                phiErrSum G t W I (Chain.step ch γ A) φ r
            · rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro r _
              rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro φ _
              exact (phiErrSum_succ G t W I ch φ r).symm
    -- Combine with the r = 0 error term and divide by κ ≥ w + 2s
    have herr0 : ∑ φ ∈ subfamily G k t W I ch, ∑ h ∈ ch.K G ∩ freeSet φ W, beta G t W I φ h =
        ∑ φ ∈ subfamily G k t W I ch, phiErrSum G t W I ch φ 0 :=
      Finset.sum_congr rfl fun φ _ => (phiErrSum_zero G t W I ch φ).symm
    rw [herr0] at hlem4
    have hRHS_eq :
        ((w : ℝ) + 2 * s)⁻¹ *
          ((∑ r ∈ Finset.range d,
              (D : ℝ) * (((w : ℝ) + 2 * s) ^ (r + 1))⁻¹ *
                ∑ φ ∈ subfamily G k t W I ch, phiErrSum G t W I ch φ (r + 1))
            + (D : ℝ) * ∑ φ ∈ subfamily G k t W I ch, phiErrSum G t W I ch φ 0) =
        ∑ r ∈ Finset.range (d + 1),
          (D : ℝ) * (((w : ℝ) + 2 * s) ^ (r + 1))⁻¹ *
            ∑ φ ∈ subfamily G k t W I ch, phiErrSum G t W I ch φ r := by
      rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro r _
        have hpow : (((w : ℝ) + 2 * s) ^ (r + 1 + 1))⁻¹ =
            ((w : ℝ) + 2 * s)⁻¹ * (((w : ℝ) + 2 * s) ^ (r + 1))⁻¹ := by
          rw [pow_succ, mul_inv]; ring
        rw [hpow]; ring
      · rw [pow_one]; ring
    have hRHS_nn : 0 ≤ ∑ r ∈ Finset.range (d + 1),
        (D : ℝ) * (((w : ℝ) + 2 * s) ^ (r + 1))⁻¹ *
          ∑ φ ∈ subfamily G k t W I ch, phiErrSum G t W I ch φ r := by
      apply Finset.sum_nonneg; intro r _
      apply mul_nonneg (by positivity)
      apply Finset.sum_nonneg; intro φ _
      exact Finset.sum_nonneg fun h _ =>
        mul_nonneg (Nat.cast_nonneg _) (beta_nonneg G t W I φ h)
    apply max_le hRHS_nn
    rw [← hRHS_eq]
    have hmul_le : κ * ∑ φ ∈ subfamily G k t W I ch,
          (ch.Tval G (freeSet φ W) - mSeq D w s y ch.depth * ch.Gstar G (freeSet φ W))
        ≤ (∑ r ∈ Finset.range d,
              (D : ℝ) * (((w : ℝ) + 2 * s) ^ (r + 1))⁻¹ *
                ∑ φ ∈ subfamily G k t W I ch, phiErrSum G t W I ch φ (r + 1))
            + (D : ℝ) * ∑ φ ∈ subfamily G k t W I ch, phiErrSum G t W I ch φ 0 := by
      linarith
    have hsum_nn : 0 ≤ (∑ r ∈ Finset.range d,
          (D : ℝ) * (((w : ℝ) + 2 * s) ^ (r + 1))⁻¹ *
            ∑ φ ∈ subfamily G k t W I ch, phiErrSum G t W I ch φ (r + 1))
        + (D : ℝ) * ∑ φ ∈ subfamily G k t W I ch, phiErrSum G t W I ch φ 0 := by
      apply add_nonneg
      · apply Finset.sum_nonneg; intro r _
        apply mul_nonneg (by positivity)
        apply Finset.sum_nonneg; intro φ _
        exact Finset.sum_nonneg fun h _ =>
          mul_nonneg (Nat.cast_nonneg _) (beta_nonneg G t W I φ h)
      · apply mul_nonneg (Nat.cast_nonneg D)
        apply Finset.sum_nonneg; intro φ _
        exact Finset.sum_nonneg fun h _ =>
          mul_nonneg (Nat.cast_nonneg _) (beta_nonneg G t W I φ h)
    have hdiv : ∑ φ ∈ subfamily G k t W I ch,
          (ch.Tval G (freeSet φ W) - mSeq D w s y ch.depth * ch.Gstar G (freeSet φ W))
        ≤ κ⁻¹ * ((∑ r ∈ Finset.range d,
              (D : ℝ) * (((w : ℝ) + 2 * s) ^ (r + 1))⁻¹ *
                ∑ φ ∈ subfamily G k t W I ch, phiErrSum G t W I ch φ (r + 1))
            + (D : ℝ) * ∑ φ ∈ subfamily G k t W I ch, phiErrSum G t W I ch φ 0) := by
      rw [inv_mul_eq_div, le_div_iff₀' hκ_pos]
      exact hmul_le
    have hinv_le : κ⁻¹ ≤ ((w : ℝ) + 2 * s)⁻¹ := inv_anti₀ hw2s_pos hkappa_ge
    exact hdiv.trans (mul_le_mul_of_nonneg_right hinv_le hsum_nn)

/-- **Lemma 6.** Unnormalized expectation bound for `c_x` over `C(W, I)`:
`∑_{φ ∈ C(W, I)} c_x(φ) ≤ (4 √y + D * J₀ * ρ^{J₀} * B) * |C(W, I)|`. -/
theorem lemma6 {k D w s t J₀ : ℕ} {W I : Finset V} {y B : ℝ}
    (hwD : w ≤ D) (hkD : k ≤ D) (hdelta : (w : ℝ) + 2 * s ≤ 2 * k - D)
    (hD : ∀ v : V, (G.neighborFinset v).card ≤ D) (hcf : G.CliqueFree (w + 1))
    (hw2s_pos : (0 : ℝ) < (w : ℝ) + 2 * s) (hB_nn : 0 ≤ B)
    (hJ₀_pos : 1 ≤ J₀) (hJ₀_ge : (w : ℝ) ≤ mSeq D w s y J₀)
    (hJ₀_steps : ∀ j, 1 ≤ j → j < J₀ →
      mSeq D w s y j < (w : ℝ) ∧ 8 ≤ mSeq D w s y j ∧
      mSeq D w s y j ≤ mSeq D w s y (j + 1) ∧
      (w : ℝ) + 2 * s ≤ kappaVal D w s y j)
    (hbeta : ∀ h : V,
      ∑ φ ∈ condColorings G k t W I, beta G t W I φ h ≤ B * (condColorings G k t W I).card)
    (x : V) :
    ∑ φ ∈ condColorings G k t W I, (donorCount G φ W x : ℝ) ≤
      (4 * Real.sqrt y + (D : ℝ) * (J₀ : ℝ) * (max 1 ((D : ℝ) / ((w : ℝ) + 2 * s))) ^ J₀ * B) *
        ((condColorings G k t W I).card : ℝ) := by
  set CWI := condColorings G k t W I
  set m1 : ℝ := 4 * Real.sqrt y
  set ρ : ℝ := max 1 ((D : ℝ) / ((w : ℝ) + 2 * s))
  have hm1_nn : 0 ≤ m1 := by positivity
  have hm1_eq : mSeq D w s y 1 = m1 := rfl
  -- Partition CWI by φ x = some α and A = colorClass φ α (with x ∈ A), plus φ x = none
  let coloredX := CWI.filter fun φ => (φ x).isSome
  have hsum_cx :
      ∑ φ ∈ CWI, ((donorCount G φ W x : ℝ) - m1)
      ≤ ∑ α : Fin k, ∑ A ∈ (Finset.univ : Finset (Finset V)).filter (fun A => x ∈ A),
          ∑ φ ∈ subfamily G k t W I (Chain.base α A x),
            ((Chain.base α A x).Tval G (freeSet φ W) -
              mSeq D w s y 1 * (Chain.base α A x).Gstar G (freeSet φ W)) := by
    have hsplit_CWI :
        ∑ φ ∈ CWI, ((donorCount G φ W x : ℝ) - m1) ≤
          ∑ φ ∈ coloredX, ((donorCount G φ W x : ℝ) - m1) := by
      have hpart : CWI = coloredX ∪ CWI.filter (fun φ => ¬ (φ x).isSome) := by
        ext φ; simp only [coloredX, Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint coloredX (CWI.filter fun φ => ¬ (φ x).isSome) := by
        rw [Finset.disjoint_left]; intro φ h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [hpart, Finset.sum_union hdisj]
      have hnonpos : ∑ φ ∈ CWI.filter (fun φ => ¬ (φ x).isSome),
          ((donorCount G φ W x : ℝ) - m1) ≤ 0 := by
        apply Finset.sum_nonpos; intro φ hφ
        have hnot : ¬ (φ x).isSome := (Finset.mem_filter.mp hφ).2
        simp only [donorCount, if_neg hnot, Nat.cast_zero]
        linarith
      linarith
    -- On coloredX, each φ matches a unique base (α, A, x) with x ∈ A
    have hpart_colored :
        ∑ φ ∈ coloredX, ((donorCount G φ W x : ℝ) - m1) =
        ∑ α : Fin k, ∑ A ∈ (Finset.univ : Finset (Finset V)).filter (fun A => x ∈ A),
          ∑ φ ∈ subfamily G k t W I (Chain.base α A x),
            ((Chain.base α A x).Tval G (freeSet φ W) -
              mSeq D w s y 1 * (Chain.base α A x).Gstar G (freeSet φ W)) := by
      have hsub_eq : ∀ (α : Fin k) (A : Finset V), x ∈ A →
          subfamily G k t W I (Chain.base α A x) =
            coloredX.filter (fun φ => φ x = some α ∧ A = colorClass φ α) := by
        intro α A hxA
        ext φ
        simp only [mem_subfamily, Chain.Matches, coloredX, Finset.mem_filter]
        constructor
        · rintro ⟨hφ, hA⟩
          have hfx : φ x = some α := mem_colorClass.mp (hA ▸ hxA)
          exact ⟨⟨hφ, by simp [hfx]⟩, hfx, hA⟩
        · rintro ⟨⟨hφ, _⟩, _, hA⟩
          exact ⟨hφ, hA⟩
      have hval_eq : ∀ (α : Fin k) (A : Finset V), x ∈ A →
          ∀ φ ∈ subfamily G k t W I (Chain.base α A x),
            ((Chain.base α A x).Tval G (freeSet φ W) -
              mSeq D w s y 1 * (Chain.base α A x).Gstar G (freeSet φ W)) =
            (donorCount G φ W x : ℝ) - m1 := by
        intro α A hxA φ hφ
        have hA : A = colorClass φ α := (mem_subfamily G).mp hφ |>.2
        have hfx : φ x = some α := mem_colorClass.mp (hA ▸ hxA)
        have hT : (Chain.base α A x).Tval G (freeSet φ W) = (donorCount G φ W x : ℝ) := by
          unfold Chain.Tval Chain.Gval Chain.Gstar Chain.K donorCount
          simp only [hfx, Option.isSome_some, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hA, recipSet_eq_cell_inter G hfx]
        rw [hT, hm1_eq]
        simp [Chain.Gstar]
      calc ∑ φ ∈ coloredX, ((donorCount G φ W x : ℝ) - m1)
          = ∑ α : Fin k, ∑ A ∈ (Finset.univ : Finset (Finset V)).filter (fun A => x ∈ A),
              ∑ φ ∈ coloredX.filter (fun φ => φ x = some α ∧ A = colorClass φ α),
                ((donorCount G φ W x : ℝ) - m1) := by
            simp_rw [Finset.sum_filter]
            trans (∑ φ ∈ coloredX, ∑ α : Fin k,
              ∑ A : Finset V,
                if x ∈ A then (if φ x = some α ∧ A = colorClass φ α
                  then (donorCount G φ W x : ℝ) - m1 else 0) else 0)
            · apply Finset.sum_congr rfl; intro φ hφ
              have hsome : (φ x).isSome := (Finset.mem_filter.mp hφ).2
              cases hfx : φ x with
              | none => simp [hfx] at hsome
              | some α₀ =>
                rw [Finset.sum_eq_single α₀]
                · rw [Finset.sum_eq_single (colorClass φ α₀)]
                  · simp [hfx]
                  · intro A _ hAne; simp [hAne]
                  · intro h; exact (h (Finset.mem_univ _)).elim
                · intro α _ hne
                  apply Finset.sum_eq_zero; intro A _
                  split_ifs with hxA hcond
                  · exact (hne (Option.some.inj hcond.1).symm).elim
                  · rfl
                  · rfl
                · intro h; exact (h (Finset.mem_univ _)).elim
            · rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro α _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro A _
              split_ifs <;> simp
        _ = _ := by
            apply Finset.sum_congr rfl; intro α _
            apply Finset.sum_congr rfl; intro A hA
            have hxA : x ∈ A := (Finset.mem_filter.mp hA).2
            rw [← hsub_eq α A hxA]
            exact Finset.sum_congr rfl fun φ hφ => (hval_eq α A hxA φ hφ).symm
    exact hsplit_CWI.trans hpart_colored.le
  -- Bound each base (α, A, x) via excess_bound_rec
  have hrec_base :
      ∑ α : Fin k, ∑ A ∈ (Finset.univ : Finset (Finset V)).filter (fun A => x ∈ A),
        ∑ φ ∈ subfamily G k t W I (Chain.base α A x),
          ((Chain.base α A x).Tval G (freeSet φ W) -
            mSeq D w s y 1 * (Chain.base α A x).Gstar G (freeSet φ W))
      ≤ ∑ r ∈ Finset.range (J₀ - 1),
          (D : ℝ) * (((w : ℝ) + 2 * s) ^ (r + 1))⁻¹ *
            ∑ α : Fin k, ∑ A ∈ (Finset.univ : Finset (Finset V)).filter (fun A => x ∈ A),
              ∑ φ ∈ subfamily G k t W I (Chain.base α A x),
                phiErrSum G t W I (Chain.base α A x) φ r := by
    calc ∑ α : Fin k, ∑ A ∈ (Finset.univ : Finset (Finset V)).filter (fun A => x ∈ A),
          ∑ φ ∈ subfamily G k t W I (Chain.base α A x),
            ((Chain.base α A x).Tval G (freeSet φ W) -
              mSeq D w s y 1 * (Chain.base α A x).Gstar G (freeSet φ W))
        ≤ ∑ α : Fin k, ∑ A ∈ (Finset.univ : Finset (Finset V)).filter (fun A => x ∈ A),
            max 0 (∑ φ ∈ subfamily G k t W I (Chain.base α A x),
              ((Chain.base α A x).Tval G (freeSet φ W) -
                mSeq D w s y 1 * (Chain.base α A x).Gstar G (freeSet φ W))) := by
          apply Finset.sum_le_sum; intro α _
          apply Finset.sum_le_sum; intro A _
          exact le_max_right _ _
      _ ≤ ∑ α : Fin k, ∑ A ∈ (Finset.univ : Finset (Finset V)).filter (fun A => x ∈ A),
            ∑ r ∈ Finset.range (J₀ - 1),
              (D : ℝ) * (((w : ℝ) + 2 * s) ^ (r + 1))⁻¹ *
                ∑ φ ∈ subfamily G k t W I (Chain.base α A x),
                  phiErrSum G t W I (Chain.base α A x) φ r := by
          apply Finset.sum_le_sum; intro α _
          apply Finset.sum_le_sum; intro A hA
          have hval : (Chain.base α A x).Valid := (Finset.mem_filter.mp hA).2
          exact excess_bound_rec G hwD hkD hdelta hD hcf hw2s_pos hJ₀_ge hJ₀_steps
            (J₀ - 1) (Chain.base α A x) hval le_rfl hJ₀_pos rfl
      _ = _ := by
          trans (∑ α : Fin k, ∑ r ∈ Finset.range (J₀ - 1),
            (D : ℝ) * (((w : ℝ) + 2 * s) ^ (r + 1))⁻¹ *
              ∑ A ∈ (Finset.univ : Finset (Finset V)).filter (fun A => x ∈ A),
                ∑ φ ∈ subfamily G k t W I (Chain.base α A x),
                  phiErrSum G t W I (Chain.base α A x) φ r)
          · apply Finset.sum_congr rfl; intro α _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro r _
            rw [Finset.mul_sum]
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro r _
            rw [Finset.mul_sum]
  -- Bound the walk error sum at each depth offset r
  have herr_r : ∀ r : ℕ,
      ∑ α : Fin k, ∑ A ∈ (Finset.univ : Finset (Finset V)).filter (fun A => x ∈ A),
        ∑ φ ∈ subfamily G k t W I (Chain.base α A x),
          phiErrSum G t W I (Chain.base α A x) φ r
      ≤ (D : ℝ) ^ (r + 1) * B * (CWI.card : ℝ) := by
    intro r
    have hpt_walk : ∀ (α : Fin k) (A : Finset V) (φ : V → Option (Fin k)),
        phiErrSum G t W I (Chain.base α A x) φ r ≤
          ∑ h : V, (numWalks G x (r + 1) h : ℝ) * beta G t W I φ h := by
      intro α A φ
      unfold phiErrSum
      apply Finset.sum_le_sum; intro h _
      apply mul_le_mul_of_nonneg_right _ (beta_nonneg G t W I φ h)
      have h1 : phiCount G (Chain.base α A x) φ r h ≤
          ∑ u ∈ cell G A x, numWalks G u r h :=
        phiCount_le_sum_numWalks G (Chain.base α A x) φ r h
      have h2 : ∑ u ∈ cell G A x, numWalks G u r h ≤ numWalks G x (r + 1) h := by
        simp only [numWalks]
        apply Finset.sum_le_sum_of_subset
        intro u hu
        exact (SimpleGraph.mem_neighborFinset G x u).mpr (cell_adj G hu).symm
      exact_mod_cast h1.trans h2
    calc ∑ α : Fin k, ∑ A ∈ (Finset.univ : Finset (Finset V)).filter (fun A => x ∈ A),
          ∑ φ ∈ subfamily G k t W I (Chain.base α A x),
            phiErrSum G t W I (Chain.base α A x) φ r
        ≤ ∑ α : Fin k, ∑ A ∈ (Finset.univ : Finset (Finset V)).filter (fun A => x ∈ A),
            ∑ φ ∈ subfamily G k t W I (Chain.base α A x),
              ∑ h : V, (numWalks G x (r + 1) h : ℝ) * beta G t W I φ h := by
          apply Finset.sum_le_sum; intro α _
          apply Finset.sum_le_sum; intro A _
          exact Finset.sum_le_sum fun φ _ => hpt_walk α A φ
      _ ≤ ∑ φ ∈ CWI, ∑ h : V, (numWalks G x (r + 1) h : ℝ) * beta G t W I φ h := by
          -- Every φ ∈ CWI appears at most once across (α, A) with x ∈ A
          have hsub_eq : ∀ (α : Fin k) (A : Finset V), x ∈ A →
              subfamily G k t W I (Chain.base α A x) =
                CWI.filter (fun φ => φ x = some α ∧ A = colorClass φ α) := by
            intro α A hxA; ext φ
            simp only [mem_subfamily, Chain.Matches, Finset.mem_filter, CWI]
            constructor
            · rintro ⟨hφ, hA⟩; exact ⟨hφ, mem_colorClass.mp (hA ▸ hxA), hA⟩
            · rintro ⟨hφ, _, hA⟩; exact ⟨hφ, hA⟩
          have hrew :
              ∑ α : Fin k, ∑ A ∈ (Finset.univ : Finset (Finset V)).filter (fun A => x ∈ A),
                ∑ φ ∈ subfamily G k t W I (Chain.base α A x),
                  ∑ h : V, (numWalks G x (r + 1) h : ℝ) * beta G t W I φ h
              = ∑ φ ∈ CWI, ∑ α : Fin k, ∑ A : Finset V,
                  if x ∈ A then (if φ x = some α ∧ A = colorClass φ α
                    then ∑ h : V, (numWalks G x (r + 1) h : ℝ) * beta G t W I φ h else 0) else 0 := by
            trans (∑ α : Fin k, ∑ A ∈ (Finset.univ : Finset (Finset V)).filter (fun A => x ∈ A),
              ∑ φ ∈ CWI.filter (fun φ => φ x = some α ∧ A = colorClass φ α),
                ∑ h : V, (numWalks G x (r + 1) h : ℝ) * beta G t W I φ h)
            · apply Finset.sum_congr rfl; intro α _
              apply Finset.sum_congr rfl; intro A hA
              rw [hsub_eq α A (Finset.mem_filter.mp hA).2]
            · simp_rw [Finset.sum_filter]
              symm
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro α _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro A _
              split_ifs <;> simp
          rw [hrew]
          apply Finset.sum_le_sum; intro φ _
          have hnn : 0 ≤ ∑ h : V, (numWalks G x (r + 1) h : ℝ) * beta G t W I φ h :=
            Finset.sum_nonneg fun h _ => mul_nonneg (Nat.cast_nonneg _) (beta_nonneg G t W I φ h)
          cases hfx : φ x with
          | none =>
            have h0 : ∑ α : Fin k, ∑ A : Finset V,
                (if x ∈ A then (if (none : Option (Fin k)) = some α ∧ A = colorClass φ α
                  then ∑ h : V, (numWalks G x (r + 1) h : ℝ) * beta G t W I φ h else 0) else 0) = 0 := by
              simp
            rw [h0]; exact hnn
          | some α₀ =>
            rw [Finset.sum_eq_single α₀]
            · rw [Finset.sum_eq_single (colorClass φ α₀)]
              · simp [hfx]
              · intro A _ hAne; simp [hAne]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro α _ hne
              apply Finset.sum_eq_zero; intro A _
              split_ifs with hxA hcond
              · exact (hne (Option.some.inj hcond.1).symm).elim
              · rfl
              · rfl
            · intro h; exact (h (Finset.mem_univ _)).elim
      _ = ∑ h : V, (numWalks G x (r + 1) h : ℝ) * ∑ φ ∈ CWI, beta G t W I φ h := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro h _
          rw [← Finset.mul_sum]
      _ ≤ ∑ h : V, (numWalks G x (r + 1) h : ℝ) * (B * (CWI.card : ℝ)) := by
          apply Finset.sum_le_sum; intro h _
          exact mul_le_mul_of_nonneg_left (hbeta h) (Nat.cast_nonneg _)
      _ = ((∑ h : V, numWalks G x (r + 1) h : ℕ) : ℝ) * (B * (CWI.card : ℝ)) := by
          rw [← Finset.sum_mul, Nat.cast_sum]
      _ ≤ (D : ℝ) ^ (r + 1) * (B * (CWI.card : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hB_nn (Nat.cast_nonneg _))
          exact_mod_cast sum_numWalks_le G hD x (r + 1)
      _ = (D : ℝ) ^ (r + 1) * B * (CWI.card : ℝ) := by ring
  -- Combine all r ∈ range (J₀ - 1)
  have hrho_ge1 : (1 : ℝ) ≤ ρ := le_max_left _ _
  have hrho_ge_ratio : (D : ℝ) / ((w : ℝ) + 2 * s) ≤ ρ := le_max_right _ _
  have htotal_err :
      ∑ r ∈ Finset.range (J₀ - 1),
        (D : ℝ) * (((w : ℝ) + 2 * s) ^ (r + 1))⁻¹ *
          ∑ α : Fin k, ∑ A ∈ (Finset.univ : Finset (Finset V)).filter (fun A => x ∈ A),
            ∑ φ ∈ subfamily G k t W I (Chain.base α A x),
              phiErrSum G t W I (Chain.base α A x) φ r
      ≤ (D : ℝ) * (J₀ : ℝ) * ρ ^ J₀ * B * (CWI.card : ℝ) := by
    calc _ ≤ ∑ r ∈ Finset.range (J₀ - 1),
            (D : ℝ) * (((w : ℝ) + 2 * s) ^ (r + 1))⁻¹ * ((D : ℝ) ^ (r + 1) * B * (CWI.card : ℝ)) := by
          apply Finset.sum_le_sum; intro r _
          exact mul_le_mul_of_nonneg_left (herr_r r) (by positivity)
      _ ≤ ∑ _r ∈ Finset.range (J₀ - 1), (D : ℝ) * ρ ^ J₀ * B * (CWI.card : ℝ) := by
          apply Finset.sum_le_sum; intro r hr
          have hr_le : r + 1 ≤ J₀ := by have := Finset.mem_range.mp hr; omega
          have hpow : (((w : ℝ) + 2 * s) ^ (r + 1))⁻¹ * (D : ℝ) ^ (r + 1) ≤ ρ ^ J₀ := by
            have h1 : (((w : ℝ) + 2 * s) ^ (r + 1))⁻¹ * (D : ℝ) ^ (r + 1) =
                ((D : ℝ) / ((w : ℝ) + 2 * s)) ^ (r + 1) := by
              rw [div_pow, div_eq_inv_mul]
            rw [h1]
            calc ((D : ℝ) / ((w : ℝ) + 2 * s)) ^ (r + 1)
                ≤ ρ ^ (r + 1) := pow_le_pow_left₀ (by positivity) hrho_ge_ratio _
              _ ≤ ρ ^ J₀ := pow_le_pow_right₀ hrho_ge1 hr_le
          have hrew : (D : ℝ) * (((w : ℝ) + 2 * s) ^ (r + 1))⁻¹ * ((D : ℝ) ^ (r + 1) * B * (CWI.card : ℝ)) =
              (D : ℝ) * ((((w : ℝ) + 2 * s) ^ (r + 1))⁻¹ * (D : ℝ) ^ (r + 1)) * (B * (CWI.card : ℝ)) := by
            ring
          rw [hrew]
          have hmul : (D : ℝ) * ((((w : ℝ) + 2 * s) ^ (r + 1))⁻¹ * (D : ℝ) ^ (r + 1)) * (B * (CWI.card : ℝ)) ≤
              (D : ℝ) * ρ ^ J₀ * (B * (CWI.card : ℝ)) := by
            gcongr
          linarith
      _ = ((J₀ - 1 : ℕ) : ℝ) * ((D : ℝ) * ρ ^ J₀ * B * (CWI.card : ℝ)) := by simp
      _ ≤ (J₀ : ℝ) * ((D : ℝ) * ρ ^ J₀ * B * (CWI.card : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Nat.sub_le J₀ 1
      _ = (D : ℝ) * (J₀ : ℝ) * ρ ^ J₀ * B * (CWI.card : ℝ) := by ring
  have hfinal_sub : ∑ φ ∈ CWI, ((donorCount G φ W x : ℝ) - m1) ≤
      (D : ℝ) * (J₀ : ℝ) * ρ ^ J₀ * B * (CWI.card : ℝ) :=
    (hsum_cx.trans hrec_base).trans htotal_err
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hfinal_sub
  linarith

end TwoWay

end ReedLogFree
