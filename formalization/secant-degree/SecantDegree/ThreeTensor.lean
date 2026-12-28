import SecantDegree.Adaptive

noncomputable section
namespace SecantDegree
open Finset
open scoped Classical

/-- Equation (4): explicit three-site cluster growth threshold. -/
theorem three_site_B (d : Fin 3 → ℕ) {D : ℕ} (hd : ∀ i, d i ≤ D) (a : ℕ) :
    B d a ≤ a + 3 * D * a * (a + 1) + a ^ 3 := by
  have cut_le (I : Finset (Fin 3)) (h1 : I ≠ ∅) (h2 : I ≠ univ) : cut d I ≤ D := by
    have hcard : I.card = 1 ∨ I.card = 2 := by
      have hpos : 0 < I.card := card_pos.mpr (ne_empty_iff_nonempty.mp h1)
      have hlt : I.card < 3 := by
        simpa using card_lt_card (ssubset_univ_iff.mpr h2)
      omega
    rcases hcard with h | h
    · obtain ⟨i, rfl⟩ := card_eq_one.mp h
      exact (min_le_left _ _).trans (by simpa using hd i)
    · have hc : Iᶜ.card = 1 := by
        rw [card_compl, Fintype.card_fin, h]
      obtain ⟨i, hi⟩ := card_eq_one.mp hc
      have hprod : (∏ j ∈ Iᶜ, d j) ≤ D := by rw [hi]; simpa using hd i
      exact (min_le_right _ _).trans (by convert hprod)
  have hc_univ : cut d (univ : Finset (Fin 3)) ≤ 1 := by simp [cut]
  let S : Finset (Finset (Fin 3)) := (univ : Finset (Finset (Fin 3))).erase ∅
  have hu : (univ : Finset (Fin 3)) ∈ S := mem_erase.mpr ⟨by decide, mem_univ _⟩
  have hsplit : cost d a = a ^ 3 * cut d univ + ∑ I ∈ S.erase univ, a ^ I.card * cut d I := by
    change ∑ I ∈ S, a ^ I.card * cut d I = _
    rw [← add_sum_erase S (fun I => a ^ I.card * cut d I) hu]
    simp
  have h1 : a ^ 3 * cut d univ ≤ a ^ 3 := by
    simpa using Nat.mul_le_mul_left (a ^ 3) hc_univ
  have hrest_eq : S.erase univ =
      {{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}} := by decide
  have hsum : ∑ I ∈ S.erase univ, a ^ I.card * cut d I ≤ 3 * D * a * (a + 1) := by
    rw [hrest_eq]
    have h0 : cut d {0} ≤ D := cut_le {0} (by decide) (by decide)
    have h1' : cut d {1} ≤ D := cut_le {1} (by decide) (by decide)
    have h2' : cut d {2} ≤ D := cut_le {2} (by decide) (by decide)
    have h01 : cut d {0, 1} ≤ D := cut_le {0, 1} (by decide) (by decide)
    have h02 : cut d {0, 2} ≤ D := cut_le {0, 2} (by decide) (by decide)
    have h12 : cut d {1, 2} ≤ D := cut_le {1, 2} (by decide) (by decide)
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton,
      show ({0} : Finset (Fin 3)) ≠ {1} by decide,
      show ({0} : Finset (Fin 3)) ≠ {2} by decide,
      show ({0} : Finset (Fin 3)) ≠ {0, 1} by decide,
      show ({0} : Finset (Fin 3)) ≠ {0, 2} by decide,
      show ({0} : Finset (Fin 3)) ≠ {1, 2} by decide,
      show ({1} : Finset (Fin 3)) ≠ {2} by decide,
      show ({1} : Finset (Fin 3)) ≠ {0, 1} by decide,
      show ({1} : Finset (Fin 3)) ≠ {0, 2} by decide,
      show ({1} : Finset (Fin 3)) ≠ {1, 2} by decide,
      show ({2} : Finset (Fin 3)) ≠ {0, 1} by decide,
      show ({2} : Finset (Fin 3)) ≠ {0, 2} by decide,
      show ({2} : Finset (Fin 3)) ≠ {1, 2} by decide,
      show ({0, 1} : Finset (Fin 3)) ≠ {0, 2} by decide,
      show ({0, 1} : Finset (Fin 3)) ≠ {1, 2} by decide,
      show ({0, 2} : Finset (Fin 3)) ≠ {1, 2} by decide,
      or_self, not_false_eq_true,
      show ({0} : Finset (Fin 3)).card = 1 by decide,
      show ({1} : Finset (Fin 3)).card = 1 by decide,
      show ({2} : Finset (Fin 3)).card = 1 by decide,
      show ({0, 1} : Finset (Fin 3)).card = 2 by decide,
      show ({0, 2} : Finset (Fin 3)).card = 2 by decide,
      show ({1, 2} : Finset (Fin 3)).card = 2 by decide,
      pow_one]
    have c0 := Nat.mul_le_mul_left a h0
    have c1 := Nat.mul_le_mul_left a h1'
    have c2 := Nat.mul_le_mul_left a h2'
    have c01 := Nat.mul_le_mul_left (a ^ 2) h01
    have c02 := Nat.mul_le_mul_left (a ^ 2) h02
    have c12 := Nat.mul_le_mul_left (a ^ 2) h12
    nlinarith
  unfold B
  omega

/-- Adaptive plan for three-tensors with the exact constant 64 in 64 * D * k <= r^2. -/
theorem adaptive_three (d : Fin 3 → ℕ) {D r k : ℕ}
    (hD : 0 < D) (hd : ∀ i, d i ≤ D) (hk : k ≤ D ^ 3) (budget : 64 * D * k ≤ r ^ 2) :
    ∃ n ≤ r, Plan d k n := by
  induction r generalizing k with
  | zero =>
    by_cases e : k = 0
    · subst k; exact ⟨0, le_rfl, .done⟩
    have hpos : 0 < 64 * D * k := by positivity
    omega
  | succ r ih =>
    by_cases e : k = 0
    · subst k; exact ⟨0, Nat.zero_le _, .done⟩
    have pos := Nat.pos_of_ne_zero e
    let a := (2 * k - 1) / (r + 1)
    have low : a * (r + 1) < 2 * k :=
      lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)
    have high : 2 * k ≤ (a + 1) * (r + 1) := by
      have h := Nat.mod_lt (2 * k - 1) (by omega : 0 < r + 1)
      have h' := Nat.mod_add_div (2 * k - 1) (r + 1)
      change _ + (r + 1) * a = _ at h'
      rw [show (a + 1) * (r + 1) = (r + 1) * a + (r + 1) by ring]
      omega
    have lt : 16 * D * a ^ 2 < k := by
      have hbud : (0 + 2) ^ (0 + 2) * (16 * D) * k ^ (0 + 1) ≤ (r + 1) ^ (0 + 2) := by
        have : (0 + 2) ^ (0 + 2) * (16 * D) * k ^ (0 + 1) = 64 * D * k := by ring
        rw [this]
        exact budget
      exact admissible (t := 0) (M := 16 * D) hbud low
    have ok : B d a < k := by
      by_cases ha0 : a = 0
      · simp [ha0, pos]
      have hapos : 1 ≤ a := Nat.pos_of_ne_zero ha0
      have hasmall : a ≤ D := by
        by_contra! h
        have h1 : 16 * D * D ^ 2 ≤ 16 * D * a ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le 2)
        have h2 : D ^ 3 ≤ 16 * D * D ^ 2 := by nlinarith
        exact (lt.trans_le hk).not_ge (h2.trans h1)
      have hb := three_site_B d hd a
      have ha1 : a ≤ D * a ^ 2 := by nlinarith
      have ha2 : 3 * D * a * (a + 1) ≤ 6 * D * a ^ 2 := by nlinarith
      have ha3 : a ^ 3 ≤ D * a ^ 2 := by
        calc a ^ 3 = a * a ^ 2 := by ring
          _ ≤ D * a ^ 2 := Nat.mul_le_mul_right _ hasmall
      have h8 : B d a ≤ 8 * D * a ^ 2 := by linarith
      nlinarith
    have hm : a + 1 ≤ k := by unfold B at ok; omega
    have hres : 64 * D * (k - (a + 1)) ≤ r ^ 2 := by
      have hbud : (64 * D) * k ^ (0 + 1) ≤ (r + 1) ^ (0 + 2) := by simpa using budget
      simpa using residual (t := 0) (M := 64 * D) pos hm hbud high
    obtain ⟨n, hn, plan⟩ := ih ((Nat.sub_le _ _).trans hk) hres
    exact ⟨n + 1, Nat.succ_le_succ hn, .step ok plan⟩

/-- Main quadratic degree barrier for all three-tensor secant equations:
for every format with all dimensions <= D and every r <= D^2, every nonzero equation
vanishing on sigma_r has degree > floor(r^2 / (64 * D)). -/
theorem three_tensor (d : Fin 3 → ℕ) {D r k : ℕ}
    (hD : 0 < D) (hd : ∀ i, d i ≤ D) (hr : r ≤ D ^ 2) (hk : k ≤ r ^ 2 / (64 * D)) :
    NoEquation d r k := by
  have hbudget : 64 * D * k ≤ r ^ 2 := by
    have h := Nat.mul_le_mul_left (64 * D) hk
    exact h.trans (Nat.mul_div_le (r ^ 2) (64 * D))
  have hkD : k ≤ D ^ 3 := by
    have h1 : r ^ 2 ≤ D ^ 4 := by
      calc r ^ 2 ≤ (D ^ 2) ^ 2 := Nat.pow_le_pow_left hr 2
        _ = D ^ 4 := by ring
    have h2 : 64 * D * k ≤ 64 * D * D ^ 3 := by
      calc 64 * D * k ≤ r ^ 2 := hbudget
        _ ≤ D ^ 4 := h1
        _ ≤ 64 * D * D ^ 3 := by nlinarith [pow_nonneg (Nat.zero_le D) 3]
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)
  obtain ⟨_, hn, plan⟩ := adaptive_three d hD hd hkD hbudget
  exact exclude plan hn

end SecantDegree
