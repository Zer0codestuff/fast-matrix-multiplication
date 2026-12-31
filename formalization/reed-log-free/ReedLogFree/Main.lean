import ReedLogFree.Prob

/-!
# Main Theorems: Log-Free Asymptotic Reed Conjecture

Implements Section 6 of the proof:
- Theorem 1 (`reed_log_free`, `reed_log_free_exists`, `reed_log_free_chromaticNumber`,
  `reed_log_free_maxDegree`, `reed_log_free_unrounded`):
    `χ(G) ≤ ⌈(D + w) / 2⌉ + ⌊21 min(D / √w, D^(2/3))⌋`
  and also `χ(G) ≤ (D + w) / 2 + 21 min(D / √w, D^(2/3))`.
- Linear-regime corollary (`reed_linear_log_free`):
    for `w ≥ c D` (`c > 0`), `χ(G) ≤ ⌈(D + w) / 2⌉ + 21 √(D / c)`.
- Asymptotic Reed corollaries (`reed_asymptotic_uniform`, `reed_asymptotic`):
    uniform `χ(G) ≤ (D + w) / 2 + 21 D^(2/3)` and `∀ ε > 0, ∃ D₀, ...`.
-/

namespace ReedLogFree

section Main

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Under the main-regime assumptions, there exists a maximum partial `k`-coloring
with `H_z < t` for every vertex `z ∈ V`. -/
private lemma exists_low_blank_deg_coloring {D w : ℕ} (hw : 2 ≤ w) (hwD : w ≤ D)
    (hD : ∀ v : V, (G.neighborFinset v).card ≤ D)
    (hcf : G.CliqueFree (w + 1))
    (h1 : 21 * ZParam D w < (D : ℝ) / 2)
    (hkD : kParam D w ≤ D) :
    ∃ φ : V → Option (Fin (kParam D w)),
      IsProperPartial G φ ∧ ∀ z : V, H G φ ∅ z < tParam D w := by
  set k := kParam D w
  set t := tParam D w
  have hw1 : 1 ≤ w := by omega
  have hD1764 := D_gt_1764 hw1 hwD h1
  have hineq9 := ineq9 hw1 hwD h1
  have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have ha_lt1 : ((2 : ℝ) ^ t)⁻¹ < 1 := by
    have hgt1 : (1 : ℝ) < (2 : ℝ) ^ t := by
      have h1_le : (1 : ℝ) ≤ (D : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      have : (1 : ℝ) < 4 * (D : ℝ) ^ 3 := by linarith
      exact lt_of_lt_of_le this hineq9
    exact inv_lt_one_of_one_lt₀ hgt1
  -- By induction on I : Finset V, C(∅, I) is always nonempty
  have hne : ∀ I : Finset V, (condColorings G k t ∅ I).Nonempty := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      rw [condColorings_empty]
      exact maxColorings_nonempty G k
    | @insert z I hz ih =>
      have hC_step : condColorings G k t ∅ (insert z I) =
          (condColorings G k t ∅ I).filter (fun φ => H G φ ∅ z < t) := by
        ext φ
        simp only [mem_condColorings, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hmax, hW, hall⟩
          exact ⟨⟨hmax, hW, fun u hu => hall u (Or.inr hu)⟩, hall z (Or.inl rfl)⟩
        · rintro ⟨⟨hmax, hW, hall⟩, hzt⟩
          refine ⟨hmax, hW, fun u hu => ?_⟩
          rcases hu with rfl | huI
          · exact hzt
          · exact hall u huI
      have hsplit : (condColorings G k t ∅ I).card =
          (condColorings G k t ∅ (insert z I)).card +
          ((condColorings G k t ∅ I).filter (fun φ => ¬ H G φ ∅ z < t)).card := by
        rw [hC_step, ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        congr 1; ext φ; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hfail_sub :
          (condColorings G k t ∅ I).filter (fun φ => ¬ H G φ ∅ z < t) ⊆
          (condColorings G k t ∅ I).filter (fun φ => t - 1 ≤ H G φ ∅ z) := by
        intro φ hφ; rw [Finset.mem_filter] at hφ ⊢; exact ⟨hφ.1, by omega⟩
      have hp7 := prop7 G hw hwD hD hcf h1 hkD I ∅ z
      have hfail_le :
          (((condColorings G k t ∅ I).filter (fun φ => ¬ H G φ ∅ z < t)).card : ℝ) ≤
          ((2 : ℝ) ^ t)⁻¹ * ((condColorings G k t ∅ I).card : ℝ) :=
        (by exact_mod_cast Finset.card_le_card hfail_sub : _ ≤ _).trans hp7
      have hpos : (0 : ℝ) < ((condColorings G k t ∅ I).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ih
      have hsplit' : ((condColorings G k t ∅ I).card : ℝ) =
          ((condColorings G k t ∅ (insert z I)).card : ℝ) +
          (((condColorings G k t ∅ I).filter (fun φ => ¬ H G φ ∅ z < t)).card : ℝ) := by
        exact_mod_cast hsplit
      have hpos_ins : (0 : ℝ) < ((condColorings G k t ∅ (insert z I)).card : ℝ) := by
        nlinarith
      exact Finset.card_pos.mp (by exact_mod_cast hpos_ins)
  obtain ⟨φ, hφ⟩ := hne Finset.univ
  rw [mem_condColorings] at hφ
  exact ⟨φ, hφ.1.1, fun z => hφ.2.2 z (Finset.mem_univ z)⟩

/-- **Theorem 1 (Log-Free Asymptotic Reed Conjecture, sharp integer form).**
For any finite simple graph `G` of maximum degree at most `D` (`D ≥ 2`) and clique number
at most `w` (`w ≥ 1`, i.e., `G.CliqueFree (w + 1)`),
`G` is colorable in `⌈(D + w) / 2⌉ + ⌊21 min(D / √w, D^(2/3))⌋` colors. -/
theorem reed_log_free {D w : ℕ} (hD2 : 2 ≤ D) (hw1 : 1 ≤ w)
    (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ D)
    (hcf : G.CliqueFree (w + 1)) :
    G.Colorable (Nat.ceil (((D : ℝ) + w) / 2) +
      Nat.floor (21 * min ((D : ℝ) / Real.sqrt w) ((D : ℝ) ^ ((2 : ℝ) / 3)))) := by
  set Z := min ((D : ℝ) / Real.sqrt w) ((D : ℝ) ^ ((2 : ℝ) / 3))
  set M := Nat.ceil (((D : ℝ) + w) / 2) + Nat.floor (21 * Z)
  have hDpos : 0 < D := by omega
  have hZ_eq : ZParam D w = Z := ZParam_eq_min hDpos hw1
  have hZ_nn : 0 ≤ Z := by rw [← hZ_eq]; exact ZParam_nonneg D w
  -- Case 1: w = 1 (no edges)
  by_cases hw_eq1 : w = 1
  · subst hw_eq1
    have h1 : G.Colorable 1 := colorable_one_of_cliqueFree_two G hcf
    have hle : 1 ≤ M := by
      have hc : 1 ≤ Nat.ceil (((D : ℝ) + (1 : ℕ)) / 2) := by
        rw [Nat.one_le_iff_ne_zero]
        intro h0
        have : (((D : ℝ) + (1 : ℕ)) / 2) ≤ 0 := Nat.ceil_eq_zero.mp h0
        have : (2 : ℝ) ≤ D := by exact_mod_cast hD2
        push_cast at *; linarith
      unfold M; omega
    exact h1.mono hle
  -- Now w ≥ 2
  have hw2 : 2 ≤ w := by omega
  -- Case 2: w > D
  by_cases hwD : w ≤ D
  · -- Case 3: 21 Z ≥ D / 2
    by_cases h1 : 21 * ZParam D w < (D : ℝ) / 2
    · -- Case 4: kParam D w > D
      by_cases hkD : kParam D w ≤ D
      · -- Main case: apply Proposition 7 + greedy completion
        obtain ⟨φ, hprop, hH⟩ := exists_low_blank_deg_coloring G hw2 hwD hdeg hcf h1 hkD
        have hcol : G.Colorable (kParam D w + tParam D w) :=
          colorable_of_partial_low_blank_deg G hprop hH
        have hst : ((sParam D w + tParam D w : ℕ) : ℝ) ≤ 21 * Z := by
          rw [← hZ_eq]; exact s_add_t_le_21Z hw1 hwD h1
        have hst_fl : sParam D w + tParam D w ≤ Nat.floor (21 * Z) := Nat.le_floor hst
        have hle : kParam D w + tParam D w ≤ M := by
          unfold M kParam; omega
        exact hcol.mono hle
      · -- kParam D w > D, so D + 1 ≤ kParam D w ≤ M
        have hcol : G.Colorable (D + 1) := colorable_of_deg_le G hdeg
        have hst : ((sParam D w + tParam D w : ℕ) : ℝ) ≤ 21 * Z := by
          rw [← hZ_eq]; exact s_add_t_le_21Z hw1 hwD h1
        have hs_fl : sParam D w ≤ Nat.floor (21 * Z) :=
          (Nat.le_add_right _ _).trans (Nat.le_floor hst)
        have hle : D + 1 ≤ M := by
          unfold M; unfold kParam at hkD; omega
        exact hcol.mono hle
    · -- 21 Z ≥ D / 2: since w ≥ 2, M ≥ D + 1
      push Not at h1
      rw [hZ_eq] at h1
      have hcol : G.Colorable (D + 1) := colorable_of_deg_le G hdeg
      have hM_gt_D : (D : ℝ) < (M : ℝ) := by
        have hceil : ((D : ℝ) + w) / 2 ≤ (Nat.ceil (((D : ℝ) + w) / 2) : ℝ) := Nat.le_ceil _
        have hfl : 21 * Z - 1 < (Nat.floor (21 * Z) : ℝ) := by
          have := Nat.lt_floor_add_one (21 * Z)
          linarith
        have hw2' : (2 : ℝ) ≤ w := by exact_mod_cast hw2
        push_cast [M]
        linarith
      have hle : D + 1 ≤ M := by
        have : D < M := by exact_mod_cast hM_gt_D
        omega
      exact hcol.mono hle
  · -- w > D, so ⌈(D + w) / 2⌉ ≥ D + 1
    have hcol : G.Colorable (D + 1) := colorable_of_deg_le G hdeg
    have hgt : (D : ℝ) < (Nat.ceil (((D : ℝ) + w) / 2) : ℝ) := by
      have hceil : ((D : ℝ) + w) / 2 ≤ (Nat.ceil (((D : ℝ) + w) / 2) : ℝ) := Nat.le_ceil _
      have hwgt : (D : ℝ) + 1 ≤ (w : ℝ) := by exact_mod_cast (show D + 1 ≤ w by omega)
      linarith
    have hle : D + 1 ≤ M := by
      have h1 : D < Nat.ceil (((D : ℝ) + w) / 2) := by exact_mod_cast hgt
      unfold M; omega
    exact hcol.mono hle

/-- **Theorem 1 (existential real-bound form).** -/
theorem reed_log_free_exists {D w : ℕ} (hD2 : 2 ≤ D) (hw1 : 1 ≤ w)
    (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ D)
    (hcf : G.CliqueFree (w + 1)) :
    ∃ k : ℕ, G.Colorable k ∧
      (k : ℝ) ≤ (Nat.ceil (((D : ℝ) + w) / 2) : ℝ) +
        21 * min ((D : ℝ) / Real.sqrt w) ((D : ℝ) ^ ((2 : ℝ) / 3)) := by
  set Z := min ((D : ℝ) / Real.sqrt w) ((D : ℝ) ^ ((2 : ℝ) / 3))
  refine ⟨Nat.ceil (((D : ℝ) + w) / 2) + Nat.floor (21 * Z),
    reed_log_free G hD2 hw1 hdeg hcf, ?_⟩
  have hZ_nn : 0 ≤ Z := by
    have hZ_eq : Z = ZParam D w := (ZParam_eq_min (by omega) hw1).symm
    rw [hZ_eq]; exact ZParam_nonneg D w
  push_cast
  linarith [Nat.floor_le (by positivity : 0 ≤ 21 * Z)]

/-- **Theorem 1 (unrounded leading term `(D + w) / 2` form).**
Even without rounding up `(D + w) / 2`, `χ(G) ≤ (D + w) / 2 + 21 min(D / √w, D^(2/3))`. -/
theorem reed_log_free_unrounded {D w : ℕ} (hD2 : 2 ≤ D) (hw1 : 1 ≤ w)
    (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ D)
    (hcf : G.CliqueFree (w + 1)) :
    ∃ k : ℕ, G.Colorable k ∧
      (k : ℝ) ≤ ((D : ℝ) + w) / 2 +
        21 * min ((D : ℝ) / Real.sqrt w) ((D : ℝ) ^ ((2 : ℝ) / 3)) := by
  set Z := min ((D : ℝ) / Real.sqrt w) ((D : ℝ) ^ ((2 : ℝ) / 3))
  have hDpos : 0 < D := by omega
  have hZ_eq : ZParam D w = Z := ZParam_eq_min hDpos hw1
  have hZ_nn : 0 ≤ Z := by rw [← hZ_eq]; exact ZParam_nonneg D w
  have hceil_half : (Nat.ceil (((D : ℝ) + w) / 2) : ℝ) ≤ ((D : ℝ) + w) / 2 + 1 / 2 := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ((D : ℝ) + w) / 2 by positivity)
    -- Sharp bound for half-integers: ⌈n/2⌉ ≤ n/2 + 1/2
    have h2 : Nat.ceil (((D : ℝ) + w) / 2) ≤ (D + w + 1) / 2 := by
      apply Nat.ceil_le.mpr
      have : ((D + w : ℕ) : ℝ) ≤ 2 * (((D + w + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (show D + w ≤ 2 * ((D + w + 1) / 2) by omega)
      push_cast at this
      linarith
    have h3 : (((D + w + 1) / 2 : ℕ) : ℝ) ≤ ((D : ℝ) + w + 1) / 2 := by
      have : 2 * ((D + w + 1) / 2) ≤ D + w + 1 := Nat.mul_div_le (D + w + 1) 2
      have : (2 : ℝ) * (((D + w + 1) / 2 : ℕ) : ℝ) ≤ (D : ℝ) + w + 1 := by exact_mod_cast this
      linarith
    have h2' : (Nat.ceil (((D : ℝ) + w) / 2) : ℝ) ≤ (((D + w + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast h2
    linarith
  by_cases hw_eq1 : w = 1
  · subst hw_eq1
    refine ⟨1, colorable_one_of_cliqueFree_two G hcf, ?_⟩
    have hD2' : (2 : ℝ) ≤ D := by exact_mod_cast hD2
    push_cast; linarith
  have hw2 : 2 ≤ w := by omega
  by_cases hwD : w ≤ D
  · by_cases h1 : 21 * ZParam D w < (D : ℝ) / 2
    · have hZ42 := Z_gt_42 hw1 hwD h1
      have hs : (sParam D w : ℝ) < ZParam D w + 1 := Nat.ceil_lt_add_one (by linarith)
      have ht : (tParam D w : ℝ) < 3 + (39 / 2 : ℝ) * ZParam D w + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      by_cases hkD : kParam D w ≤ D
      · obtain ⟨φ, hprop, hH⟩ := exists_low_blank_deg_coloring G hw2 hwD hdeg hcf h1 hkD
        refine ⟨kParam D w + tParam D w, colorable_of_partial_low_blank_deg G hprop hH, ?_⟩
        unfold kParam
        push_cast
        rw [← hZ_eq]
        linarith
      · refine ⟨D + 1, colorable_of_deg_le G hdeg, ?_⟩
        have hle : (D + 1 : ℝ) ≤ (kParam D w : ℝ) := by exact_mod_cast (show D + 1 ≤ kParam D w by omega)
        have hk_ub : (kParam D w : ℝ) ≤ ((D : ℝ) + w) / 2 + 21 * Z := by
          unfold kParam; push_cast; rw [← hZ_eq]; linarith
        push_cast; linarith
    · push Not at h1
      rw [hZ_eq] at h1
      refine ⟨D + 1, colorable_of_deg_le G hdeg, ?_⟩
      have hw2' : (2 : ℝ) ≤ w := by exact_mod_cast hw2
      push_cast; linarith
  · refine ⟨D + 1, colorable_of_deg_le G hdeg, ?_⟩
    by_cases hw_ge : D + 2 ≤ w
    · have hw_ge' : (D : ℝ) + 2 ≤ (w : ℝ) := by exact_mod_cast hw_ge
      push_cast; linarith
    · have hw_eq : w = D + 1 := by omega
      subst hw_eq
      have hD2' : (2 : ℝ) ≤ D := by exact_mod_cast hD2
      have hDpos' : (0 : ℝ) < D := by linarith
      have h1_le_Z : (1 : ℝ) ≤ Z := by
        apply le_min
        · rw [one_le_div (Real.sqrt_pos.mpr (by positivity))]
          rw [Real.sqrt_le_left hDpos'.le]
          push_cast; nlinarith
        · exact Real.one_le_rpow (by linarith) (by norm_num)
      push_cast; linarith

/-- **Theorem 1 (`chromaticNumber` in `ℕ∞`).** -/
theorem reed_log_free_chromaticNumber {D w : ℕ} (hD2 : 2 ≤ D) (hw1 : 1 ≤ w)
    (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ D)
    (hcf : G.CliqueFree (w + 1)) :
    G.chromaticNumber ≤
      ((Nat.ceil (((D : ℝ) + w) / 2) +
        Nat.floor (21 * min ((D : ℝ) / Real.sqrt w) ((D : ℝ) ^ ((2 : ℝ) / 3))) : ℕ) : ℕ∞) :=
  (reed_log_free G hD2 hw1 hdeg hcf).chromaticNumber_le

/-- **Theorem 1 (`chromaticNumber.toNat` real bound).** -/
theorem reed_log_free_chromaticNumber_real {D w : ℕ} (hD2 : 2 ≤ D) (hw1 : 1 ≤ w)
    (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ D)
    (hcf : G.CliqueFree (w + 1)) :
    (G.chromaticNumber.toNat : ℝ) ≤
      (Nat.ceil (((D : ℝ) + w) / 2) : ℝ) +
        21 * min ((D : ℝ) / Real.sqrt w) ((D : ℝ) ^ ((2 : ℝ) / 3)) := by
  obtain ⟨k, hcol, hk⟩ := reed_log_free_exists G hD2 hw1 hdeg hcf
  have hle : G.chromaticNumber.toNat ≤ k := by
    have h1 : G.chromaticNumber ≤ (k : ℕ∞) := hcol.chromaticNumber_le
    exact ENat.toNat_le_of_le_natCast h1
  have hle' : (G.chromaticNumber.toNat : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
  exact hle'.trans hk

/-- **Theorem 1 phrased directly with `G.maxDegree`.** -/
theorem reed_log_free_maxDegree {w : ℕ} (hD2 : 2 ≤ G.maxDegree) (hw1 : 1 ≤ w)
    (hcf : G.CliqueFree (w + 1)) :
    G.Colorable (Nat.ceil (((G.maxDegree : ℝ) + w) / 2) +
      Nat.floor (21 * min ((G.maxDegree : ℝ) / Real.sqrt w) ((G.maxDegree : ℝ) ^ ((2 : ℝ) / 3)))) := by
  apply reed_log_free G hD2 hw1 _ hcf
  intro v
  rw [SimpleGraph.card_neighborFinset_eq_degree]
  exact G.degree_le_maxDegree v

/-- **Linear-regime corollary (`reed_linear_log_free`).**
If `w ≥ c D` for `c > 0`, then `χ(G) ≤ ⌈(D + w) / 2⌉ + 21 √(D / c)`. -/
theorem reed_linear_log_free {D w : ℕ} {c : ℝ}
    (hD2 : 2 ≤ D) (hw1 : 1 ≤ w) (hc : 0 < c) (hcD : c * (D : ℝ) ≤ (w : ℝ))
    (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ D)
    (hcf : G.CliqueFree (w + 1)) :
    ∃ k : ℕ, G.Colorable k ∧
      (k : ℝ) ≤ (Nat.ceil (((D : ℝ) + w) / 2) : ℝ) + 21 * Real.sqrt ((D : ℝ) / c) := by
  obtain ⟨k, hcol, hk⟩ := reed_log_free_exists G hD2 hw1 hdeg hcf
  refine ⟨k, hcol, ?_⟩
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hmin_le : min ((D : ℝ) / Real.sqrt w) ((D : ℝ) ^ ((2 : ℝ) / 3)) ≤ (D : ℝ) / Real.sqrt w :=
    min_le_left _ _
  have hdiv_le : (D : ℝ) / Real.sqrt w ≤ Real.sqrt ((D : ℝ) / c) := by
    have hsq_pos : 0 < Real.sqrt (c * D) := Real.sqrt_pos.mpr (by positivity)
    have h1 : (D : ℝ) / Real.sqrt w ≤ (D : ℝ) / Real.sqrt (c * D) :=
      div_le_div_of_nonneg_left hDpos.le hsq_pos (Real.sqrt_le_sqrt hcD)
    have h2 : (D : ℝ) / Real.sqrt (c * D) = Real.sqrt ((D : ℝ) / c) := by
      rw [Real.sqrt_mul hc.le, Real.sqrt_div hDpos.le,
        div_eq_div_iff (by positivity) (by positivity)]
      have hsqD : Real.sqrt D * Real.sqrt D = (D : ℝ) := Real.mul_self_sqrt hDpos.le
      calc (D : ℝ) * Real.sqrt c
          = (Real.sqrt D * Real.sqrt D) * Real.sqrt c := by rw [hsqD]
        _ = Real.sqrt D * (Real.sqrt c * Real.sqrt D) := by ring
    exact h1.trans h2.le
  linarith

/-- **Uniform asymptotic Reed bound (`reed_asymptotic_uniform`).**
For all `D ≥ 2`, `w ≥ 1`, `χ(G) ≤ (D + w) / 2 + 21 D^(2/3)`. -/
theorem reed_asymptotic_uniform {D w : ℕ} (hD2 : 2 ≤ D) (hw1 : 1 ≤ w)
    (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ D)
    (hcf : G.CliqueFree (w + 1)) :
    (G.chromaticNumber.toNat : ℝ) ≤ ((D : ℝ) + w) / 2 + 21 * (D : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨k, hcol, hk⟩ := reed_log_free_unrounded G hD2 hw1 hdeg hcf
  have hle : (G.chromaticNumber.toNat : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast ENat.toNat_le_of_le_natCast hcol.chromaticNumber_le
  have hmin : min ((D : ℝ) / Real.sqrt w) ((D : ℝ) ^ ((2 : ℝ) / 3)) ≤ (D : ℝ) ^ ((2 : ℝ) / 3) :=
    min_le_right _ _
  linarith

/-- **Asymptotic Reed conjecture (`reed_asymptotic`).**
For every `ε > 0`, there exists `D₀` such that every finite graph with maximum degree `≤ D`
(`D ≥ D₀`) and clique number `≤ w` (`w ≥ 1`) satisfies `χ(G) ≤ (D + w) / 2 + ε D`. -/
theorem reed_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (D w : ℕ),
      D₀ ≤ D → 1 ≤ w →
      (∀ v : V, (G.neighborFinset v).card ≤ D) →
      G.CliqueFree (w + 1) →
      (G.chromaticNumber.toNat : ℝ) ≤ ((D : ℝ) + w) / 2 + ε * D := by
  refine ⟨max 2 (Nat.ceil ((21 / ε) ^ 3)), ?_⟩
  intro V _ _ G _ D w hD0 hw1 hdeg hcf
  have hD2 : 2 ≤ D := (le_max_left _ _).trans hD0
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hD_ge : (21 / ε) ^ 3 ≤ (D : ℝ) := by
    have h1 : Nat.ceil ((21 / ε) ^ 3) ≤ D := (le_max_right _ _).trans hD0
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have h21_le : 21 * (D : ℝ) ^ ((2 : ℝ) / 3) ≤ ε * (D : ℝ) := by
    have h13_pos : 0 < (D : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hDpos _
    have h21_div : 21 / ε ≤ (D : ℝ) ^ ((1 : ℝ) / 3) := by
      have hpow : ((21 / ε) ^ 3) ^ ((1 : ℝ) / 3) ≤ (D : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hD_ge (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
      norm_num at hpow
      exact hpow
    have hmul : 21 ≤ ε * (D : ℝ) ^ ((1 : ℝ) / 3) := by
      rwa [div_le_iff₀ hε, mul_comm] at h21_div
    have hD_split : (D : ℝ) = (D : ℝ) ^ ((1 : ℝ) / 3) * (D : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hDpos]; norm_num
    calc 21 * (D : ℝ) ^ ((2 : ℝ) / 3)
        ≤ (ε * (D : ℝ) ^ ((1 : ℝ) / 3)) * (D : ℝ) ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hDpos.le _)
      _ = ε * ((D : ℝ) ^ ((1 : ℝ) / 3) * (D : ℝ) ^ ((2 : ℝ) / 3)) := by ring
      _ = ε * (D : ℝ) := by rw [← hD_split]
  exact (reed_asymptotic_uniform G hD2 hw1 hdeg hcf).trans (by linarith)

end Main

end ReedLogFree
