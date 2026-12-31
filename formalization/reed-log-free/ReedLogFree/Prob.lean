import ReedLogFree.TwoWay
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Complex.Exponential

/-!
# Proposition 7: Few blanks around every vertex

Implements Section 5 of the proof by strong induction on `|I|`:
- Bound on `beta` using the induction hypothesis on `I \ {b}` + Lemma 6 + Inequality (7).
- Far conditions (`I_far = I \ ball3 z`): one-step transfer bound on `E H_z`, falling
  factorial moments `E (H_z)_r ≤ μ^r`, finite binomial expansion of `4^{H_z}`, and
  Inequality (8) yielding `|C(W, I_far) ∩ {H_z ≥ t - 1}| ≤ (a/2) |C(W, I_far)|`.
- Restoring `≤ 2 D^3` near conditions using the induction hypothesis + Inequality (9).
-/

namespace ReedLogFree

section Prob

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Binomial identity for `4^n` in terms of falling factorials (truncated at `D ≥ n`). -/
private lemma four_pow_eq_sum_descFact {n D : ℕ} (hnD : n ≤ D) :
    (4 : ℝ) ^ n = ∑ r ∈ Finset.range (D + 1),
      ((3 : ℝ) ^ r / (Nat.factorial r : ℝ)) * ((n.descFactorial r : ℕ) : ℝ) := by
  have h1 : (4 : ℝ) ^ n = ∑ r ∈ Finset.range (n + 1), (Nat.choose n r : ℝ) * (3 : ℝ) ^ r := by
    have := add_pow (3 : ℝ) (1 : ℝ) n
    norm_num at this
    rw [this]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [h1]
  have hsub : Finset.range (n + 1) ⊆ Finset.range (D + 1) :=
    Finset.range_mono (Nat.succ_le_succ hnD)
  symm
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro r _
    have hfac : (n.descFactorial r : ℕ) = Nat.choose n r * Nat.factorial r := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    have hfac_ne : (Nat.factorial r : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
    rw [hfac]
    push_cast
    field_simp [hfac_ne]
  · intro r _ hr_not
    have hgt : n < r := by
      simp only [Finset.mem_range, not_lt] at hr_not
      omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]
    simp

/-- Moving a neighbor `h ∈ N(z) \ W'` into `W'` leaves `H_b` unchanged for `b ∉ ball3 z`. -/
private lemma mem_condColorings_insert_far {k t : ℕ} {W' I_far : Finset V} {z h : V}
    (hfar : ∀ b ∈ I_far, b ∉ ball3 G z) (hzh : G.Adj z h) (hhW : h ∉ W')
    {φ : V → Option (Fin k)} :
    φ ∈ condColorings G k t (insert h W') I_far ↔
      φ ∈ condColorings G k t W' I_far ∧ h ∈ freeSet φ W' := by
  have hHb_eq : ∀ b ∈ I_far, H G φ (insert h W') b = H G φ W' b := by
    intro b hb
    have hnadj : ¬ G.Adj b h := not_adj_of_not_mem_ball3_step1 G (hfar b hb) hzh
    unfold H
    congr 1
    ext v
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, mem_freeSet, Finset.mem_insert,
      not_or]
    constructor
    · rintro ⟨hbv, hv0, _, hvW⟩; exact ⟨hbv, hv0, hvW⟩
    · rintro ⟨hbv, hv0, hvW⟩
      refine ⟨hbv, hv0, ?_, hvW⟩
      rintro rfl
      exact hnadj hbv
  simp only [mem_condColorings, Finset.insert_subset_iff, mem_blankSet, mem_freeSet]
  constructor
  · rintro ⟨hmax, ⟨hh0, hW⟩, hI⟩
    exact ⟨⟨hmax, hW, fun b hb => by rw [← hHb_eq b hb]; exact hI b hb⟩, hh0, hhW⟩
  · rintro ⟨⟨hmax, hW, hI⟩, hh0, _⟩
    exact ⟨hmax, ⟨hh0, hW⟩, fun b hb => by rw [hHb_eq b hb]; exact hI b hb⟩

private lemma H_insert_neighbor {k : ℕ} {W' : Finset V} {z h : V}
    {φ : V → Option (Fin k)} (hh : h ∈ G.neighborFinset z ∩ freeSet φ W') :
    H G φ (insert h W') z = H G φ W' z - 1 := by
  unfold H
  have hEq : G.neighborFinset z ∩ freeSet φ (insert h W') =
      (G.neighborFinset z ∩ freeSet φ W').erase h := by
    ext v
    simp only [Finset.mem_inter, mem_freeSet, Finset.mem_insert, not_or, Finset.mem_erase]
    tauto
  rw [hEq, Finset.card_erase_of_mem hh]

/-- One-step transfer bound on `∑ H_z` when all conditions in `I_far` lie outside `ball3 z`. -/
private lemma sum_H_le_sum_donorCount_far {k D w s t : ℕ} {W' I_far : Finset V} {z : V}
    (hD : ∀ v : V, (G.neighborFinset v).card ≤ D)
    (hdelta : (w : ℝ) + 2 * (s : ℝ) ≤ 2 * (k : ℝ) - D)
    (hfar : ∀ b ∈ I_far, b ∉ ball3 G z) :
    ((w : ℝ) + 2 * s) * ∑ φ ∈ condColorings G k t W' I_far, (H G φ W' z : ℝ)
      ≤ ∑ h ∈ G.neighborFinset z, ∑ φ ∈ condColorings G k t W' I_far, (donorCount G φ W' h : ℝ) := by
  set CWI := condColorings G k t W' I_far
  let S_src := CWI.sigma fun φ => (G.neighborFinset z ∩ freeSet φ W').sigma fun h => donorSet G φ h
  let S_tgt := CWI.sigma fun φ' => (G.neighborFinset z).sigma fun h =>
    if (φ' h).isSome then recipSet G φ' W' h else ∅
  have hsrc_lb : ((w : ℝ) + 2 * s) * ∑ φ ∈ CWI, (H G φ W' z : ℝ) ≤ (S_src.card : ℝ) := by
    have hcard_eq : (S_src.card : ℝ) =
        ∑ φ ∈ CWI, ∑ h ∈ G.neighborFinset z ∩ freeSet φ W', ((donorSet G φ h).card : ℝ) := by
      simp only [S_src, Finset.card_sigma, Nat.cast_sum]
    rw [hcard_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro φ hφ
    have hmax : IsMaxPartial G k φ := ((mem_condColorings G).mp hφ).1
    calc ((w : ℝ) + 2 * s) * (H G φ W' z : ℝ)
        = ∑ _h ∈ G.neighborFinset z ∩ freeSet φ W', ((w : ℝ) + 2 * s) := by
          unfold H; rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ h ∈ G.neighborFinset z ∩ freeSet φ W', ((donorSet G φ h).card : ℝ) := by
          apply Finset.sum_le_sum
          intro h hh
          have hh_blank : φ h = none := (mem_freeSet.mp (Finset.mem_inter.mp hh).2).1
          have hdb := donor_outside_count_bound G hD hmax (J := ∅) hh_blank
          have hEq : donorSetOutside G φ ∅ h = donorSet G φ h := by
            ext y; simp [donorSetOutside]
          rw [hEq, Finset.card_empty, Nat.cast_zero, sub_zero] at hdb
          have hbl_nn : (0 : ℝ) ≤ ((G.neighborFinset h ∩ blankSet φ).card : ℝ) := Nat.cast_nonneg _
          linarith
  have hsrc_ub : S_src.card ≤ S_tgt.card := by
    let f : (Σ _ : V → Option (Fin k), Σ _ : V, V) →
        (Σ _ : V → Option (Fin k), Σ _ : V, V) :=
      fun ⟨φ, ⟨h, y⟩⟩ => ⟨transfer φ h y, ⟨h, y⟩⟩
    have hf_mem : ∀ x ∈ S_src, f x ∈ S_tgt := by
      rintro ⟨φ, ⟨h, y⟩⟩ hx
      simp only [S_src, Finset.mem_sigma] at hx
      rcases hx with ⟨hφ, hh, hy⟩
      have hφ' := (mem_condColorings G).mp hφ
      have hzh : G.Adj z h := (SimpleGraph.mem_neighborFinset G z h).mp (Finset.mem_inter.mp hh).1
      have hhF : h ∈ freeSet φ W' := (Finset.mem_inter.mp hh).2
      have hdon : IsDonor G φ h y := (Finset.mem_filter.mp hy).2
      rcases hdon.color_eq with ⟨c, hyc, _⟩
      have htr_cond : transfer φ h y ∈ CWI := by
        rw [mem_condColorings]
        refine ⟨transfer_isMaxPartial G hφ'.1 hdon,
          subset_blankSet_transfer G hφ'.2.1 (mem_freeSet.mp hhF).2 hdon, ?_⟩
        intro b hb
        have hnadj : ¬ G.Adj b y := not_adj_of_not_mem_ball3_step2 G (hfar b hb) hzh hdon.adj
        have hle := H_transfer_le G hφ'.2.1 (mem_freeSet.mp hhF).2 hdon (b := b)
        simp only [hnadj, ↓reduceIte, add_zero] at hle
        exact lt_of_le_of_lt hle (hφ'.2.2 b hb)
      have htr_some : (transfer φ h y h).isSome = true := by
        rw [transfer_apply_h, hyc]; rfl
      have hy_recip : y ∈ recipSet G (transfer φ h y) W' h := by
        rw [mem_recipSet]
        refine ⟨?_, isDonor_transfer_rev G hφ'.1.1 hdon⟩
        rw [freeSet_transfer G hφ'.2.1 (mem_freeSet.mp hhF).2 hdon]
        exact Finset.mem_insert_self y _
      simp only [S_tgt, f, Finset.mem_sigma, htr_some, ↓reduceIte]
      exact ⟨htr_cond, (Finset.mem_inter.mp hh).1, hy_recip⟩
    have hf_inj : Set.InjOn f (↑S_src : Set _) := by
      rintro ⟨φ₁, ⟨h₁, y₁⟩⟩ hx₁ ⟨φ₂, ⟨h₂, y₂⟩⟩ hx₂ heq
      simp only [f, Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨htr_eq, rfl, rfl⟩
      simp only [Finset.mem_coe, S_src, Finset.mem_sigma] at hx₁ hx₂
      rcases hx₁ with ⟨_, _, hy₁⟩
      rcases hx₂ with ⟨_, _, hy₂⟩
      have hdon₁ : IsDonor G φ₁ h₁ y₁ := (Finset.mem_filter.mp hy₁).2
      have hdon₂ : IsDonor G φ₂ h₁ y₁ := (Finset.mem_filter.mp hy₂).2
      have hφ_eq : φ₁ = φ₂ := by
        rw [← transfer_involutive G hdon₁, ← transfer_involutive G hdon₂, htr_eq]
      subst hφ_eq
      rfl
    rw [← Finset.card_image_of_injOn hf_inj]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
  have htgt_eq : (S_tgt.card : ℝ) =
      ∑ h ∈ G.neighborFinset z, ∑ φ ∈ CWI, (donorCount G φ W' h : ℝ) := by
    have h1 : S_tgt.card = ∑ φ ∈ CWI, ∑ h ∈ G.neighborFinset z, donorCount G φ W' h := by
      simp only [S_tgt, Finset.card_sigma, donorCount]
      apply Finset.sum_congr rfl; intro φ _
      apply Finset.sum_congr rfl; intro h _
      split_ifs <;> simp
    rw [h1, Finset.sum_comm]
    push_cast
    rfl
  have hsrc_ub' : (S_src.card : ℝ) ≤ (S_tgt.card : ℝ) := by exact_mod_cast hsrc_ub
  linarith

/-- Shared far-conditions tail bound: if all `b ∈ I_far` lie outside `ball3 z` and
`E c_x ≤ 4 √y + 1` on `C(W', I_far)` for every `W'`, then
`|C(W, I_far) ∩ {H_z ≥ t - 1}| ≤ (a / 2) |C(W, I_far)|`. -/
private lemma far_tail_bound {k D w s t : ℕ} {y mu : ℝ} {W I_far : Finset V} {z : V}
    (hD : ∀ v : V, (G.neighborFinset v).card ≤ D)
    (hdelta : (w : ℝ) + 2 * s ≤ 2 * k - D)
    (hw2s_pos : (0 : ℝ) < (w : ℝ) + 2 * s)
    (hmu_eq : mu = (D : ℝ) * (4 * Real.sqrt y + 1) / ((w : ℝ) + 2 * s))
    (hmu_nn : 0 ≤ mu)
    (ht_ge3 : 3 ≤ t)
    (hineq8 : 8 * Real.exp (3 * mu) ≤ (2 : ℝ) ^ t)
    (hfar : ∀ b ∈ I_far, b ∉ ball3 G z)
    (hcx : ∀ W' : Finset V, ∀ x : V,
      ∑ φ ∈ condColorings G k t W' I_far, (donorCount G φ W' x : ℝ) ≤
        (4 * Real.sqrt y + 1) * ((condColorings G k t W' I_far).card : ℝ)) :
    (((condColorings G k t W I_far).filter (fun φ => t - 1 ≤ H G φ W z)).card : ℝ)
      ≤ (((2 : ℝ) ^ t)⁻¹ / 2) * ((condColorings G k t W I_far).card : ℝ) := by
  have hH_bound : ∀ W' : Finset V,
      ∑ φ ∈ condColorings G k t W' I_far, (H G φ W' z : ℝ) ≤
        mu * ((condColorings G k t W' I_far).card : ℝ) := by
    intro W'
    have hstep := sum_H_le_sum_donorCount_far G (t := t) (W' := W') hD hdelta hfar
    have hsum_le :
        ∑ h ∈ G.neighborFinset z, ∑ φ ∈ condColorings G k t W' I_far, (donorCount G φ W' h : ℝ)
        ≤ (D : ℝ) * (4 * Real.sqrt y + 1) * ((condColorings G k t W' I_far).card : ℝ) := by
      calc _ ≤ ∑ _h ∈ G.neighborFinset z,
            (4 * Real.sqrt y + 1) * ((condColorings G k t W' I_far).card : ℝ) :=
          Finset.sum_le_sum fun h _ => hcx W' h
        _ = ((G.neighborFinset z).card : ℝ) *
            ((4 * Real.sqrt y + 1) * ((condColorings G k t W' I_far).card : ℝ)) := by simp
        _ ≤ (D : ℝ) * ((4 * Real.sqrt y + 1) * ((condColorings G k t W' I_far).card : ℝ)) := by
            apply mul_le_mul_of_nonneg_right (by exact_mod_cast hD z) (by positivity)
        _ = _ := by ring
    have hle := hstep.trans hsum_le
    rw [hmu_eq, div_mul_eq_mul_div, le_div_iff₀' hw2s_pos]
    exact hle
  have hmom : ∀ r : ℕ, ∀ W' : Finset V,
      ∑ φ ∈ condColorings G k t W' I_far, (((H G φ W' z).descFactorial r : ℕ) : ℝ) ≤
        mu ^ r * ((condColorings G k t W' I_far).card : ℝ) := by
    intro r
    induction r with
    | zero =>
      intro W'
      simp [Nat.descFactorial_zero]
    | succ r ihr =>
      intro W'
      have hrew :
          ∑ φ ∈ condColorings G k t W' I_far, (((H G φ W' z).descFactorial (r + 1) : ℕ) : ℝ)
          = ∑ h ∈ G.neighborFinset z \ W',
              ∑ φ ∈ condColorings G k t (insert h W') I_far,
                (((H G φ (insert h W') z).descFactorial r : ℕ) : ℝ) := by
        have hstep1 :
            ∑ φ ∈ condColorings G k t W' I_far, (((H G φ W' z).descFactorial (r + 1) : ℕ) : ℝ)
            = ∑ φ ∈ condColorings G k t W' I_far,
                ∑ h ∈ G.neighborFinset z ∩ freeSet φ W',
                  (((H G φ (insert h W') z).descFactorial r : ℕ) : ℝ) := by
          apply Finset.sum_congr rfl; intro φ _
          have hdesc : (H G φ W' z).descFactorial (r + 1) =
              (H G φ W' z) * (H G φ W' z - 1).descFactorial r := by
            cases hH : H G φ W' z with
            | zero => simp
            | succ m => rw [Nat.succ_descFactorial_succ]; simp
          rw [hdesc, Nat.cast_mul]
          have hcongr : ∑ h ∈ G.neighborFinset z ∩ freeSet φ W',
              (((H G φ (insert h W') z).descFactorial r : ℕ) : ℝ) =
              ∑ _h ∈ G.neighborFinset z ∩ freeSet φ W',
                (((H G φ W' z - 1).descFactorial r : ℕ) : ℝ) := by
            apply Finset.sum_congr rfl; intro h hh
            rw [H_insert_neighbor G hh]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
          rfl
        rw [hstep1]
        have hfilt_eq : ∀ φ ∈ condColorings G k t W' I_far,
            G.neighborFinset z ∩ freeSet φ W' =
              (G.neighborFinset z \ W').filter (fun h => h ∈ freeSet φ W') := by
          intro φ _; ext h
          simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_sdiff, mem_freeSet]
          tauto
        calc ∑ φ ∈ condColorings G k t W' I_far,
              ∑ h ∈ G.neighborFinset z ∩ freeSet φ W',
                (((H G φ (insert h W') z).descFactorial r : ℕ) : ℝ)
            = ∑ φ ∈ condColorings G k t W' I_far,
                ∑ h ∈ G.neighborFinset z \ W',
                  if h ∈ freeSet φ W'
                    then (((H G φ (insert h W') z).descFactorial r : ℕ) : ℝ) else 0 := by
              apply Finset.sum_congr rfl; intro φ hφ
              rw [hfilt_eq φ hφ, Finset.sum_filter]
          _ = ∑ h ∈ G.neighborFinset z \ W',
                ∑ φ ∈ (condColorings G k t W' I_far).filter (fun φ => h ∈ freeSet φ W'),
                  (((H G φ (insert h W') z).descFactorial r : ℕ) : ℝ) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro h _
              rw [Finset.sum_filter]
          _ = _ := by
              apply Finset.sum_congr rfl; intro h hh
              have hzh : G.Adj z h :=
                (SimpleGraph.mem_neighborFinset G z h).mp (Finset.mem_sdiff.mp hh).1
              have hhW : h ∉ W' := (Finset.mem_sdiff.mp hh).2
              congr 1; ext φ
              rw [Finset.mem_filter, mem_condColorings_insert_far G hfar hzh hhW]
      have hcount_sum :
          ∑ h ∈ G.neighborFinset z \ W', ((condColorings G k t (insert h W') I_far).card : ℝ)
          = ∑ φ ∈ condColorings G k t W' I_far, (H G φ W' z : ℝ) := by
        trans (∑ h ∈ G.neighborFinset z \ W',
          ∑ φ ∈ condColorings G k t (insert h W') I_far, (1 : ℝ))
        · simp
        · trans (∑ h ∈ G.neighborFinset z \ W',
            ∑ φ ∈ (condColorings G k t W' I_far).filter (fun φ => h ∈ freeSet φ W'), (1 : ℝ))
          · apply Finset.sum_congr rfl; intro h hh
            have hzh : G.Adj z h :=
              (SimpleGraph.mem_neighborFinset G z h).mp (Finset.mem_sdiff.mp hh).1
            have hhW : h ∉ W' := (Finset.mem_sdiff.mp hh).2
            congr 1; ext φ
            rw [Finset.mem_filter, mem_condColorings_insert_far G hfar hzh hhW]
          · simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro φ _
            rw [← Finset.sum_filter]
            have hEq : (G.neighborFinset z \ W').filter (fun h => h ∈ freeSet φ W') =
                G.neighborFinset z ∩ freeSet φ W' := by
              ext h; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter, mem_freeSet]
              tauto
            rw [hEq]; simp [H]
      calc ∑ φ ∈ condColorings G k t W' I_far, (((H G φ W' z).descFactorial (r + 1) : ℕ) : ℝ)
          = ∑ h ∈ G.neighborFinset z \ W',
              ∑ φ ∈ condColorings G k t (insert h W') I_far,
                (((H G φ (insert h W') z).descFactorial r : ℕ) : ℝ) := hrew
        _ ≤ ∑ h ∈ G.neighborFinset z \ W',
              mu ^ r * ((condColorings G k t (insert h W') I_far).card : ℝ) :=
            Finset.sum_le_sum fun h _ => ihr (insert h W')
        _ = mu ^ r * ∑ h ∈ G.neighborFinset z \ W',
              ((condColorings G k t (insert h W') I_far).card : ℝ) := by rw [← Finset.mul_sum]
        _ = mu ^ r * ∑ φ ∈ condColorings G k t W' I_far, (H G φ W' z : ℝ) := by rw [hcount_sum]
        _ ≤ mu ^ r * (mu * ((condColorings G k t W' I_far).card : ℝ)) :=
            mul_le_mul_of_nonneg_left (hH_bound W') (pow_nonneg hmu_nn r)
        _ = mu ^ (r + 1) * ((condColorings G k t W' I_far).card : ℝ) := by rw [pow_succ]; ring
  have hexp_bound : ∑ φ ∈ condColorings G k t W I_far, (4 : ℝ) ^ (H G φ W z) ≤
      Real.exp (3 * mu) * ((condColorings G k t W I_far).card : ℝ) := by
    have hrew : ∑ φ ∈ condColorings G k t W I_far, (4 : ℝ) ^ (H G φ W z) =
        ∑ r ∈ Finset.range (D + 1),
          ((3 : ℝ) ^ r / (Nat.factorial r : ℝ)) *
            ∑ φ ∈ condColorings G k t W I_far, (((H G φ W z).descFactorial r : ℕ) : ℝ) := by
      trans (∑ φ ∈ condColorings G k t W I_far, ∑ r ∈ Finset.range (D + 1),
        ((3 : ℝ) ^ r / (Nat.factorial r : ℝ)) * (((H G φ W z).descFactorial r : ℕ) : ℝ))
      · apply Finset.sum_congr rfl; intro φ _
        have hHD : H G φ W z ≤ D :=
          (Finset.card_le_card Finset.inter_subset_left).trans (hD z)
        exact four_pow_eq_sum_descFact hHD
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro r _
        rw [← Finset.mul_sum]
    rw [hrew]
    calc ∑ r ∈ Finset.range (D + 1),
          ((3 : ℝ) ^ r / (Nat.factorial r : ℝ)) *
            ∑ φ ∈ condColorings G k t W I_far, (((H G φ W z).descFactorial r : ℕ) : ℝ)
        ≤ ∑ r ∈ Finset.range (D + 1),
            ((3 : ℝ) ^ r / (Nat.factorial r : ℝ)) *
              (mu ^ r * ((condColorings G k t W I_far).card : ℝ)) := by
          apply Finset.sum_le_sum; intro r _
          exact mul_le_mul_of_nonneg_left (hmom r W) (by positivity)
      _ = (∑ r ∈ Finset.range (D + 1), (3 * mu) ^ r / (Nat.factorial r : ℝ)) *
            ((condColorings G k t W I_far).card : ℝ) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro r _
          rw [mul_pow]; ring
      _ ≤ Real.exp (3 * mu) * ((condColorings G k t W I_far).card : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact Real.sum_le_exp_of_nonneg (by linarith) (D + 1)
  have hmarkov :
      (((condColorings G k t W I_far).filter (fun φ => t - 1 ≤ H G φ W z)).card : ℝ) *
        (4 : ℝ) ^ (t - 1) ≤
      ∑ φ ∈ condColorings G k t W I_far, (4 : ℝ) ^ (H G φ W z) := by
    calc _ = ∑ _φ ∈ (condColorings G k t W I_far).filter (fun φ => t - 1 ≤ H G φ W z),
            (4 : ℝ) ^ (t - 1) := by simp
      _ ≤ ∑ φ ∈ (condColorings G k t W I_far).filter (fun φ => t - 1 ≤ H G φ W z),
            (4 : ℝ) ^ (H G φ W z) := by
          apply Finset.sum_le_sum; intro φ hφ
          exact pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hφ).2
      _ ≤ ∑ φ ∈ condColorings G k t W I_far, (4 : ℝ) ^ (H G φ W z) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
  have h4_key : 2 * (2 : ℝ) ^ t * Real.exp (3 * mu) ≤ (4 : ℝ) ^ (t - 1) := by
    have h4_pow : (4 : ℝ) ^ (t - 1) = (2 : ℝ) ^ (2 * (t - 1)) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    have h2t_sq : (2 : ℝ) ^ t * (2 : ℝ) ^ t = 4 * (4 : ℝ) ^ (t - 1) := by
      rw [h4_pow, ← pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
      congr 1; omega
    have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    nlinarith [hineq8, h2t_pos]
  have hdiv : Real.exp (3 * mu) / (4 : ℝ) ^ (t - 1) ≤ ((2 : ℝ) ^ t)⁻¹ / 2 := by
    rw [show ((2 : ℝ) ^ t)⁻¹ / 2 = 1 / (2 * (2 : ℝ) ^ t) by rw [inv_eq_one_div]; ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hle1 : (((condColorings G k t W I_far).filter (fun φ => t - 1 ≤ H G φ W z)).card : ℝ) ≤
      (Real.exp (3 * mu) / (4 : ℝ) ^ (t - 1)) * ((condColorings G k t W I_far).card : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact hmarkov.trans hexp_bound
  exact hle1.trans (mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _))

/-- **Proposition 7.** For all `W`, `I`, and `z`,
`|C(W, I) ∩ {H_z ≥ t - 1}| ≤ 2^{-t} |C(W, I)|`. -/
theorem prop7 {D w : ℕ} (hw : 2 ≤ w) (hwD : w ≤ D)
    (hD : ∀ v : V, (G.neighborFinset v).card ≤ D)
    (hcf : G.CliqueFree (w + 1))
    (h1 : 21 * ZParam D w < (D : ℝ) / 2)
    (hkD : kParam D w ≤ D) :
    ∀ (I W : Finset V) (z : V),
      (((condColorings G (kParam D w) (tParam D w) W I).filter
          (fun φ => tParam D w - 1 ≤ H G φ W z)).card : ℝ)
        ≤ ((2 : ℝ) ^ (tParam D w))⁻¹ *
            ((condColorings G (kParam D w) (tParam D w) W I).card : ℝ) := by
  set k := kParam D w
  set s := sParam D w
  set t := tParam D w
  set y := yParam D w
  set mu := muParam D w
  set rho := rhoParam D w
  set a : ℝ := ((2 : ℝ) ^ t)⁻¹
  have hw1 : 1 ≤ w := by omega
  have hD1764 : (1764 : ℝ) < D := D_gt_1764 hw1 hwD h1
  have hD2 : 2 ≤ D := by
    by_contra hlt; have : (D : ℝ) ≤ 1 := by exact_mod_cast (show D ≤ 1 by omega)
    linarith
  have hdelta : (w : ℝ) + 2 * s ≤ 2 * k - D := delta_ge_w_add_two_s D w
  have hw2s_pos : (0 : ℝ) < (w : ℝ) + 2 * s := by positivity
  have hmu_nn : 0 ≤ mu := by unfold mu muParam; positivity
  obtain ⟨J₀, hJ₀_pos, hJ₀_le, hJ₀_ge, hJ₀_steps⟩ := lemma5 hw hwD h1
  have hineq7 := ineq7 hw1 hwD h1 hJ₀_pos hJ₀_le
  have hineq8 := ineq8 hw1 hwD h1
  have hineq9 := ineq9 hw1 hwD h1
  have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have ha_pos : 0 < a := inv_pos.mpr h2t_pos
  have ha_le_half : a ≤ 1 / 2 := by
    have h4D3 : (2 : ℝ) ≤ (2 : ℝ) ^ t := by
      have : (2 : ℝ) ≤ 4 * (D : ℝ) ^ 3 := by nlinarith
      exact this.trans hineq9
    rw [show a = 1 / (2 : ℝ) ^ t from inv_eq_one_div _]
    exact one_div_le_one_div_of_le (by norm_num) h4D3
  have ht_ge3 : 3 ≤ t := by
    have hZ := Z_gt_42 hw1 hwD h1
    have hceil : 3 + (39 / 2 : ℝ) * ZParam D w ≤ (t : ℝ) := Nat.le_ceil _
    have : (3 : ℝ) ≤ (t : ℝ) := by linarith
    exact_mod_cast this
  suffices hind : ∀ n : ℕ, ∀ I : Finset V, I.card ≤ n → ∀ W : Finset V, ∀ z : V,
      (((condColorings G k t W I).filter (fun φ => t - 1 ≤ H G φ W z)).card : ℝ)
        ≤ a * ((condColorings G k t W I).card : ℝ) by
    intro I W z
    exact hind I.card I le_rfl W z
  intro n
  induction n with
  | zero =>
    intro I hI W z
    have hI0 : I = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hI)
    subst hI0
    have hcx_bound : ∀ W' : Finset V, ∀ x : V,
        ∑ φ ∈ condColorings G k t W' ∅, (donorCount G φ W' x : ℝ) ≤
          (4 * Real.sqrt y + 1) * ((condColorings G k t W' ∅).card : ℝ) := by
      intro W' x
      have hbeta0 : ∀ h : V,
          ∑ φ ∈ condColorings G k t W' ∅, beta G t W' ∅ φ h ≤
            0 * ((condColorings G k t W' ∅).card : ℝ) := by
        intro h
        have h0 : ∀ φ : V → Option (Fin k), beta G t W' ∅ φ h = 0 := by intro φ; simp [beta]
        simp [h0]
      have h6 := lemma6 G hwD hkD hdelta hD hcf hw2s_pos le_rfl hJ₀_pos hJ₀_ge hJ₀_steps hbeta0 x
      have hnn : (0 : ℝ) ≤ ((condColorings G k t W' ∅).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have htail := far_tail_bound G hD hdelta hw2s_pos rfl hmu_nn ht_ge3 hineq8
      (W := W) (I_far := ∅) (z := z) (by simp) hcx_bound
    have hnn : (0 : ℝ) ≤ ((condColorings G k t W ∅).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  | succ n ih =>
    intro I hI W z
    have hcx_bound : ∀ I_sub : Finset V, I_sub.card ≤ n + 1 → ∀ W' : Finset V, ∀ x : V,
        ∑ φ ∈ condColorings G k t W' I_sub, (donorCount G φ W' x : ℝ) ≤
          (4 * Real.sqrt y + 1) * ((condColorings G k t W' I_sub).card : ℝ) := by
      intro I_sub hI_sub W' x
      set B : ℝ := 2 * a * (1 + (D : ℝ) ^ 2)
      have hB_nn : 0 ≤ B := by positivity
      have hbeta : ∀ h : V,
          ∑ φ ∈ condColorings G k t W' I_sub, beta G t W' I_sub φ h ≤
            B * ((condColorings G k t W' I_sub).card : ℝ) := by
        intro h
        have hper_b : ∀ b ∈ I_sub,
            (((condColorings G k t W' I_sub).filter (fun φ => t - 1 ≤ H G φ W' b)).card : ℝ)
              ≤ 2 * a * ((condColorings G k t W' I_sub).card : ℝ) := by
          intro b hb
          let I' := I_sub.erase b
          have hI'_card : I'.card ≤ n := by
            have h1 : I'.card = I_sub.card - 1 := Finset.card_erase_of_mem hb
            omega
          have hih_b := ih I' hI'_card W' b
          have hC_eq : condColorings G k t W' I_sub =
              (condColorings G k t W' I').filter (fun φ => H G φ W' b < t) := by
            ext φ
            simp only [mem_condColorings, Finset.mem_filter, I', Finset.mem_erase]
            constructor
            · rintro ⟨hmax, hW', hall⟩
              exact ⟨⟨hmax, hW', fun u hu => hall u hu.2⟩, hall b hb⟩
            · rintro ⟨⟨hmax, hW', hall'⟩, hbt⟩
              refine ⟨hmax, hW', fun u hu => ?_⟩
              by_cases hub : u = b
              · exact hub ▸ hbt
              · exact hall' u ⟨hub, hu⟩
          have hfail_sub :
              (condColorings G k t W' I').filter (fun φ => ¬ H G φ W' b < t) ⊆
              (condColorings G k t W' I').filter (fun φ => t - 1 ≤ H G φ W' b) := by
            intro φ hφ
            rw [Finset.mem_filter] at hφ ⊢
            exact ⟨hφ.1, by omega⟩
          have hsplit : (condColorings G k t W' I').card =
              (condColorings G k t W' I_sub).card +
              ((condColorings G k t W' I').filter (fun φ => ¬ H G φ W' b < t)).card := by
            rw [hC_eq, ← Finset.card_union_of_disjoint
              (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
            congr 1; ext φ; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          have hfail_le :
              (((condColorings G k t W' I').filter (fun φ => ¬ H G φ W' b < t)).card : ℝ) ≤
              a * ((condColorings G k t W' I').card : ℝ) :=
            (by exact_mod_cast Finset.card_le_card hfail_sub : _ ≤ _).trans hih_b
          have hsplit' : ((condColorings G k t W' I').card : ℝ) =
              ((condColorings G k t W' I_sub).card : ℝ) +
              (((condColorings G k t W' I').filter (fun φ => ¬ H G φ W' b < t)).card : ℝ) := by
            exact_mod_cast hsplit
          have hC'_le : ((condColorings G k t W' I').card : ℝ) ≤
              2 * ((condColorings G k t W' I_sub).card : ℝ) := by
            have hnn : (0 : ℝ) ≤ ((condColorings G k t W' I').card : ℝ) := Nat.cast_nonneg _
            nlinarith
          have hsub_ev :
              (condColorings G k t W' I_sub).filter (fun φ => t - 1 ≤ H G φ W' b) ⊆
              (condColorings G k t W' I').filter (fun φ => t - 1 ≤ H G φ W' b) := by
            rw [hC_eq]
            intro φ hφ; simp only [Finset.mem_filter] at hφ ⊢; exact ⟨hφ.1.1, hφ.2⟩
          calc (((condColorings G k t W' I_sub).filter (fun φ => t - 1 ≤ H G φ W' b)).card : ℝ)
              ≤ (((condColorings G k t W' I').filter (fun φ => t - 1 ≤ H G φ W' b)).card : ℝ) := by
                exact_mod_cast Finset.card_le_card hsub_ev
            _ ≤ a * ((condColorings G k t W' I').card : ℝ) := hih_b
            _ ≤ a * (2 * ((condColorings G k t W' I_sub).card : ℝ)) :=
                mul_le_mul_of_nonneg_left hC'_le ha_pos.le
            _ = 2 * a * ((condColorings G k t W' I_sub).card : ℝ) := by ring
        have hbeta_le : ∀ φ ∈ condColorings G k t W' I_sub,
            beta G t W' I_sub φ h ≤
              ∑ b ∈ I_sub ∩ ball2 G h, if t - 1 ≤ H G φ W' b then (1 : ℝ) else 0 := by
          intro φ _
          unfold beta
          split_ifs with hcond
          · rcases hcond.2 with ⟨b, hbI, hb2, hbH⟩
            have hb_mem : b ∈ I_sub ∩ ball2 G h := Finset.mem_inter.mpr ⟨hbI, hb2⟩
            calc (1 : ℝ)
                = if t - 1 ≤ H G φ W' b then (1 : ℝ) else 0 := by simp [hbH]
              _ ≤ ∑ b' ∈ I_sub ∩ ball2 G h, if t - 1 ≤ H G φ W' b' then (1 : ℝ) else 0 :=
                  Finset.single_le_sum
                    (f := fun b' => if t - 1 ≤ H G φ W' b' then (1 : ℝ) else 0)
                    (fun _ _ => by split_ifs <;> norm_num) hb_mem
          · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        calc ∑ φ ∈ condColorings G k t W' I_sub, beta G t W' I_sub φ h
            ≤ ∑ φ ∈ condColorings G k t W' I_sub,
                ∑ b ∈ I_sub ∩ ball2 G h, if t - 1 ≤ H G φ W' b then (1 : ℝ) else 0 :=
              Finset.sum_le_sum hbeta_le
          _ = ∑ b ∈ I_sub ∩ ball2 G h,
                (((condColorings G k t W' I_sub).filter (fun φ => t - 1 ≤ H G φ W' b)).card : ℝ) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro b _
              rw [← Finset.sum_filter]; simp
          _ ≤ ∑ _b ∈ I_sub ∩ ball2 G h,
                2 * a * ((condColorings G k t W' I_sub).card : ℝ) :=
              Finset.sum_le_sum fun b hb => hper_b b (Finset.mem_inter.mp hb).1
          _ = ((I_sub ∩ ball2 G h).card : ℝ) *
                (2 * a * ((condColorings G k t W' I_sub).card : ℝ)) := by simp
          _ ≤ ((1 + D ^ 2 : ℕ) : ℝ) * (2 * a * ((condColorings G k t W' I_sub).card : ℝ)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              have hcard_le : (I_sub ∩ ball2 G h).card ≤ 1 + D ^ 2 :=
                (Finset.card_le_card Finset.inter_subset_right).trans (card_ball2_le G hD h)
              exact_mod_cast hcard_le
          _ = B * ((condColorings G k t W' I_sub).card : ℝ) := by
              simp only [B]; push_cast; ring
      have h6 := lemma6 G hwD hkD hdelta hD hcf hw2s_pos hB_nn hJ₀_pos hJ₀_ge hJ₀_steps hbeta x
      have herr_le1 : (D : ℝ) * (J₀ : ℝ) * (max 1 ((D : ℝ) / ((w : ℝ) + 2 * s))) ^ J₀ * B ≤ 1 := by
        show (D : ℝ) * (J₀ : ℝ) * rho ^ J₀ * (2 * ((2 : ℝ) ^ t)⁻¹ * (1 + (D : ℝ) ^ 2)) ≤ 1
        have hrew : (D : ℝ) * (J₀ : ℝ) * rho ^ J₀ * (2 * ((2 : ℝ) ^ t)⁻¹ * (1 + (D : ℝ) ^ 2)) =
            (2 * (D : ℝ) * (1 + (D : ℝ) ^ 2) * (J₀ : ℝ) * rho ^ J₀) / (2 : ℝ) ^ t := by
          rw [div_eq_mul_inv]; ring
        rw [hrew, div_le_one h2t_pos]
        exact hineq7
      have hcard_nn : (0 : ℝ) ≤ ((condColorings G k t W' I_sub).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    set I_far := I \ ball3 G z
    have hI_far_card : I_far.card ≤ n + 1 :=
      (Finset.card_le_card Finset.sdiff_subset).trans hI
    have hfar_prop : ∀ b ∈ I_far, b ∉ ball3 G z := fun b hb => (Finset.mem_sdiff.mp hb).2
    have hfar_tail := far_tail_bound G hD hdelta hw2s_pos rfl hmu_nn ht_ge3 hineq8
      (W := W) hfar_prop (hcx_bound I_far hI_far_card)
    set I_near := I ∩ ball3 G z
    have hdisj_fn : Disjoint I_far I_near := by
      rw [Finset.disjoint_left]; intro b h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have hunion_fn : I_far ∪ I_near = I := by
      ext b; simp only [I_far, I_near, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hrestore : ∀ S : Finset V, S ⊆ I_near →
        (1 - (S.card : ℝ) * a) * ((condColorings G k t W I_far).card : ℝ) ≤
          ((condColorings G k t W (I_far ∪ S)).card : ℝ) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        simp
      | @insert b S hbS ihS =>
        intro hsub
        have hS_sub : S ⊆ I_near := (Finset.subset_insert b S).trans hsub
        have hb_near : b ∈ I_near := hsub (Finset.mem_insert_self b S)
        have hb_not_far : b ∉ I_far := fun hf => Finset.disjoint_left.mp hdisj_fn hf hb_near
        have hb_not_U : b ∉ I_far ∪ S := by simp [hb_not_far, hbS]
        have hU_sub : I_far ∪ S ⊆ I := by
          rw [← hunion_fn]; exact Finset.union_subset_union_right hS_sub
        have hU_card : (I_far ∪ S).card ≤ n := by
          have hlt : (I_far ∪ S).card < I.card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset hU_sub]
            exact ⟨b, (Finset.mem_inter.mp hb_near).1, hb_not_U⟩
          omega
        have hih_U := ih (I_far ∪ S) hU_card W b
        have hC_step : condColorings G k t W (I_far ∪ insert b S) =
            (condColorings G k t W (I_far ∪ S)).filter (fun φ => H G φ W b < t) := by
          ext φ
          simp only [mem_condColorings, Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro ⟨hmax, hW, hall⟩
            exact ⟨⟨hmax, hW, fun u hu => hall u (by rcases hu with h1 | h2 <;> [exact Or.inl h1; exact Or.inr (Or.inr h2)])⟩,
              hall b (Or.inr (Or.inl rfl))⟩
          · rintro ⟨⟨hmax, hW, hall⟩, hbt⟩
            refine ⟨hmax, hW, fun u hu => ?_⟩
            rcases hu with h1 | rfl | h2
            · exact hall u (Or.inl h1)
            · exact hbt
            · exact hall u (Or.inr h2)
        have hsplit : (condColorings G k t W (I_far ∪ S)).card =
            (condColorings G k t W (I_far ∪ insert b S)).card +
            ((condColorings G k t W (I_far ∪ S)).filter (fun φ => ¬ H G φ W b < t)).card := by
          rw [hC_step, ← Finset.card_union_of_disjoint
            (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
          congr 1; ext φ; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        have hfail_sub :
            (condColorings G k t W (I_far ∪ S)).filter (fun φ => ¬ H G φ W b < t) ⊆
            (condColorings G k t W (I_far ∪ S)).filter (fun φ => t - 1 ≤ H G φ W b) := by
          intro φ hφ; rw [Finset.mem_filter] at hφ ⊢; exact ⟨hφ.1, by omega⟩
        have hU_le_far : (condColorings G k t W (I_far ∪ S)).card ≤
            (condColorings G k t W I_far).card := by
          apply Finset.card_le_card
          intro φ hφ; rw [mem_condColorings] at hφ ⊢
          exact ⟨hφ.1, hφ.2.1, fun u hu => hφ.2.2 u (Finset.mem_union_left S hu)⟩
        have hfail_le :
            (((condColorings G k t W (I_far ∪ S)).filter (fun φ => ¬ H G φ W b < t)).card : ℝ) ≤
            a * ((condColorings G k t W I_far).card : ℝ) := by
          calc _ ≤ (((condColorings G k t W (I_far ∪ S)).filter (fun φ => t - 1 ≤ H G φ W b)).card : ℝ) := by
                exact_mod_cast Finset.card_le_card hfail_sub
            _ ≤ a * ((condColorings G k t W (I_far ∪ S)).card : ℝ) := hih_U
            _ ≤ a * ((condColorings G k t W I_far).card : ℝ) :=
                mul_le_mul_of_nonneg_left (by exact_mod_cast hU_le_far) ha_pos.le
        have hprev := ihS hS_sub
        have hsplit' : ((condColorings G k t W (I_far ∪ S)).card : ℝ) =
            ((condColorings G k t W (I_far ∪ insert b S)).card : ℝ) +
            (((condColorings G k t W (I_far ∪ S)).filter (fun φ => ¬ H G φ W b < t)).card : ℝ) := by
          exact_mod_cast hsplit
        rw [Finset.card_insert_of_notMem hbS, Nat.cast_add, Nat.cast_one]
        linarith
    have hnear_card : (I_near.card : ℝ) ≤ 2 * (D : ℝ) ^ 3 := by
      have h1 : I_near.card ≤ 1 + D + D ^ 2 + D ^ 3 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (card_ball3_le G hD z)
      have h2 : (1 + D + D ^ 2 + D ^ 3 : ℕ) ≤ 2 * D ^ 3 := by
        have hD2_le : 1 + D + D ^ 2 ≤ D ^ 3 := by
          have : D ^ 3 = D * D ^ 2 := by ring
          nlinarith
        omega
      exact_mod_cast h1.trans h2
    have hnear_a : (I_near.card : ℝ) * a ≤ 1 / 2 := by
      calc (I_near.card : ℝ) * a
          ≤ (2 * (D : ℝ) ^ 3) * a := mul_le_mul_of_nonneg_right hnear_card ha_pos.le
        _ = (2 * (D : ℝ) ^ 3) / (2 : ℝ) ^ t := by rw [div_eq_mul_inv]
        _ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ h2t_pos (by norm_num)]
            linarith [hineq9]
    have hfar_le_2I : ((condColorings G k t W I_far).card : ℝ) ≤
        2 * ((condColorings G k t W I).card : ℝ) := by
      have hrest := hrestore I_near subset_rfl
      rw [hunion_fn] at hrest
      have hnn : (0 : ℝ) ≤ ((condColorings G k t W I_far).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsub_ev :
        (condColorings G k t W I).filter (fun φ => t - 1 ≤ H G φ W z) ⊆
        (condColorings G k t W I_far).filter (fun φ => t - 1 ≤ H G φ W z) := by
      intro φ hφ
      rw [Finset.mem_filter, mem_condColorings] at hφ ⊢
      exact ⟨⟨hφ.1.1, hφ.1.2.1, fun b hb => hφ.1.2.2 b (Finset.sdiff_subset hb)⟩, hφ.2⟩
    calc (((condColorings G k t W I).filter (fun φ => t - 1 ≤ H G φ W z)).card : ℝ)
        ≤ (((condColorings G k t W I_far).filter (fun φ => t - 1 ≤ H G φ W z)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub_ev
      _ ≤ (a / 2) * ((condColorings G k t W I_far).card : ℝ) := hfar_tail
      _ ≤ (a / 2) * (2 * ((condColorings G k t W I).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hfar_le_2I (by positivity)
      _ = a * ((condColorings G k t W I).card : ℝ) := by ring

end Prob

end ReedLogFree
