import SecantThreshold.Phase
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sharp envelopes, chords, endpoint divergence, and linear degree lower bounds

Unconditional Lean 4 proofs of the optimization and asymptotic consequences in
Sections 1 and 4 of `three-factor-secant-endpoint-and-compression-rank`:
- `C_lam` and its smooth lower bound `(1/2) (1 + sqrt(lam / 2))^2`, giving
  `min(K, 4K / (2K + 1)) < 2`.
- Exact chord envelope for `C_lam` joining `(2b - 1/2, 2 - 1/(2b))` and
  `(2b + 3/2, 2 - 1/(2b + 2))`.
- Stronger envelope `C'_lam` giving `(30 + K) / 21` on `[3/2, 5]`, exact chords
  joining `(2b - 1, 2 - 1/b)` for `b >= 3`, and `<= 2K / (K + 1)` for `K >= 5`.
- Telescoping deduction from a uniform envelope bound to:
  * Endpoint divergence: `alpha_{r(d)}(d) / d -> infty` whenever `liminf r(d) / d >= 2`.
  * Eq. (2) lower bounds `max(c, c / (2 (2 - c)))` and stronger bounds
    `21 c - 30` on `[3/2, 5/3]` and `c / (2 - c)` on `[5/3, 2)`.
  * Combined `Theta_c(d)` degree scaling for all `0 < c < 2`.
-/

noncomputable section
namespace SecantEndpoint
open SecantDegree SecantThreshold Filter Finset Topology
open scoped Classical

section PriceConstants

/-- Term minimized in `C_lam` for integer `b >= 1`. -/
def cTerm (lam : ℝ) (b : ℕ) : ℝ :=
  (2 * (b : ℝ)) / (4 * (b : ℝ) - 1) + lam * (b : ℝ)

/-- Base price constant `C_lam = min_{b >= 1} (2b / (4b - 1) + lam * b)`. -/
def cLam (lam : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ b : ℕ, 1 ≤ b ∧ y = cTerm lam b}

/-- Term minimized in `C'_lam` for integer `b >= 1`. -/
def cPrimeTerm (lam : ℝ) (b : ℕ) : ℝ :=
  if b = 1 then 2 / 3 + lam else (b : ℝ) / (2 * (b : ℝ) - 1) + lam * (b : ℝ)

/-- Stronger price constant `C'_lam` from the second unit of rank loss. -/
def cPrimeLam (lam : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ b : ℕ, 1 ≤ b ∧ y = cPrimeTerm lam b}

theorem cTerm_pos {lam : ℝ} (hlam : 0 < lam) {b : ℕ} (hb : 1 ≤ b) :
    0 < cTerm lam b := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  unfold cTerm
  have h1 : 0 < 4 * (b : ℝ) - 1 := by linarith
  have h2 : 0 < 2 * (b : ℝ) / (4 * (b : ℝ) - 1) := div_pos (by linarith) h1
  have h3 : 0 < lam * (b : ℝ) := mul_pos hlam (by linarith)
  linarith

theorem cPrimeTerm_pos {lam : ℝ} (hlam : 0 < lam) {b : ℕ} (hb : 1 ≤ b) :
    0 < cPrimeTerm lam b := by
  unfold cPrimeTerm
  split_ifs with h
  · linarith
  · have hb' : (2 : ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
    have h1 : 0 < 2 * (b : ℝ) - 1 := by linarith
    have h2 : 0 < (b : ℝ) / (2 * (b : ℝ) - 1) := div_pos (by linarith) h1
    have h3 : 0 < lam * (b : ℝ) := mul_pos hlam (by linarith)
    linarith

theorem exists_min_cLam {lam : ℝ} (hlam : 0 < lam) :
    ∃ b : ℕ, 1 ≤ b ∧ cTerm lam b = cLam lam ∧ ∀ j : ℕ, 1 ≤ j → cLam lam ≤ cTerm lam j := by
  let N := max 1 (⌈(cTerm lam 1) / lam⌉₊ + 1)
  let s := Finset.Icc 1 N
  have hs : s.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩
  obtain ⟨b, hb_mem, hb_min⟩ := s.exists_min_image (cTerm lam) hs
  have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb_mem).1
  have hall : ∀ j : ℕ, 1 ≤ j → cTerm lam b ≤ cTerm lam j := by
    intro j hj
    by_cases hjN : j ≤ N
    · exact hb_min j (Finset.mem_Icc.mpr ⟨hj, hjN⟩)
    · have hj_gt : (cTerm lam 1) / lam < (j : ℝ) := by
        have h1 : ⌈(cTerm lam 1) / lam⌉₊ < j := by omega
        exact (Nat.le_ceil _).trans_lt (by exact_mod_cast h1)
      have h1 : cTerm lam b ≤ cTerm lam 1 := hb_min 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩)
      have h2 : cTerm lam 1 < lam * (j : ℝ) := by
        rw [div_lt_iff₀ hlam] at hj_gt; linarith
      have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have h3 : 0 ≤ (2 * (j : ℝ)) / (4 * (j : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
      have hj_le : lam * (j : ℝ) ≤ cTerm lam j := by unfold cTerm; linarith
      linarith
  have heq : cTerm lam b = cLam lam := by
    apply le_antisymm
    · exact le_csInf ⟨cTerm lam 1, 1, le_rfl, rfl⟩ (by rintro _ ⟨j, hj, rfl⟩; exact hall j hj)
    · exact csInf_le ⟨0, by rintro _ ⟨j, hj, rfl⟩; exact (cTerm_pos hlam hj).le⟩ ⟨b, hb1, rfl⟩
  exact ⟨b, hb1, heq, fun j hj => heq ▸ hall j hj⟩

theorem cLam_pos {lam : ℝ} (hlam : 0 < lam) : 0 < cLam lam := by
  obtain ⟨b, hb, heq, _⟩ := exists_min_cLam hlam
  rw [← heq]
  exact cTerm_pos hlam hb

theorem cLam_le {lam : ℝ} (hlam : 0 < lam) {b : ℕ} (hb : 1 ≤ b) :
    cLam lam ≤ cTerm lam b := by
  obtain ⟨_, _, _, hall⟩ := exists_min_cLam hlam
  exact hall b hb

theorem exists_min_cPrimeLam {lam : ℝ} (hlam : 0 < lam) :
    ∃ b : ℕ, 1 ≤ b ∧ cPrimeTerm lam b = cPrimeLam lam ∧
      ∀ j : ℕ, 1 ≤ j → cPrimeLam lam ≤ cPrimeTerm lam j := by
  let N := max 1 (⌈(cPrimeTerm lam 1) / lam⌉₊ + 1)
  let s := Finset.Icc 1 N
  have hs : s.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩
  obtain ⟨b, hb_mem, hb_min⟩ := s.exists_min_image (cPrimeTerm lam) hs
  have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb_mem).1
  have hall : ∀ j : ℕ, 1 ≤ j → cPrimeTerm lam b ≤ cPrimeTerm lam j := by
    intro j hj
    by_cases hjN : j ≤ N
    · exact hb_min j (Finset.mem_Icc.mpr ⟨hj, hjN⟩)
    · have hj_gt : (cPrimeTerm lam 1) / lam < (j : ℝ) := by
        have h1 : ⌈(cPrimeTerm lam 1) / lam⌉₊ < j := by omega
        exact (Nat.le_ceil _).trans_lt (by exact_mod_cast h1)
      have h1 : cPrimeTerm lam b ≤ cPrimeTerm lam 1 :=
        hb_min 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩)
      have h2 : cPrimeTerm lam 1 < lam * (j : ℝ) := by
        rw [div_lt_iff₀ hlam] at hj_gt; linarith
      have hj2 : j ≠ 1 := by omega
      have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have h3 : 0 ≤ (j : ℝ) / (2 * (j : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
      have hj_le : lam * (j : ℝ) ≤ cPrimeTerm lam j := by
        simp only [cPrimeTerm, hj2, ↓reduceIte]; linarith
      linarith
  have heq : cPrimeTerm lam b = cPrimeLam lam := by
    apply le_antisymm
    · exact le_csInf ⟨cPrimeTerm lam 1, 1, le_rfl, rfl⟩ (by rintro _ ⟨j, hj, rfl⟩; exact hall j hj)
    · exact csInf_le ⟨0, by rintro _ ⟨j, hj, rfl⟩; exact (cPrimeTerm_pos hlam hj).le⟩ ⟨b, hb1, rfl⟩
  exact ⟨b, hb1, heq, fun j hj => heq ▸ hall j hj⟩

theorem cPrimeLam_pos {lam : ℝ} (hlam : 0 < lam) : 0 < cPrimeLam lam := by
  obtain ⟨b, hb, heq, _⟩ := exists_min_cPrimeLam hlam
  rw [← heq]
  exact cPrimeTerm_pos hlam hb

theorem cPrimeLam_le {lam : ℝ} (hlam : 0 < lam) {b : ℕ} (hb : 1 ≤ b) :
    cPrimeLam lam ≤ cPrimeTerm lam b := by
  obtain ⟨_, _, _, hall⟩ := exists_min_cPrimeLam hlam
  exact hall b hb

end PriceConstants

section SmoothAndChordEnvelopes

/-- AM-GM bound for `C_lam`: `(1/2) (1 + sqrt(lam / 2))^2 <= C_lam`. -/
theorem cTerm_ge_sq {lam : ℝ} (hlam : 0 < lam) {b : ℕ} (hb : 1 ≤ b) :
    (1 / 2 : ℝ) * (1 + Real.sqrt (lam / 2)) ^ 2 ≤ cTerm lam b := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  set u : ℝ := 4 * (b : ℝ) - 1
  have hu : 0 < u := by linarith
  have hdecomp : cTerm lam b = 1 / 2 + 1 / (2 * u) + lam * (u + 1) / 4 := by
    unfold cTerm
    have hb_eq : (b : ℝ) = (u + 1) / 4 := by linarith
    rw [hb_eq]
    field_simp [hu.ne']
    ring
  have hamgm : Real.sqrt (lam / 2) ≤ 1 / (2 * u) + lam * u / 4 := by
    have hsq : 0 ≤ (1 / Real.sqrt (2 * u) - Real.sqrt (lam * u) / 2) ^ 2 := sq_nonneg _
    have h2u : 0 < 2 * u := by linarith
    have hlu : 0 < lam * u := mul_pos hlam hu
    have h1 : (1 / Real.sqrt (2 * u)) ^ 2 = 1 / (2 * u) := by
      rw [div_pow, one_pow, Real.sq_sqrt h2u.le]
    have h2 : (Real.sqrt (lam * u) / 2) ^ 2 = lam * u / 4 := by
      rw [div_pow, Real.sq_sqrt hlu.le]; norm_num
    have h3 : 2 * (1 / Real.sqrt (2 * u)) * (Real.sqrt (lam * u) / 2) = Real.sqrt (lam / 2) := by
      have hmul : Real.sqrt (lam * u) / Real.sqrt (2 * u) = Real.sqrt (lam / 2) := by
        rw [← Real.sqrt_div hlu.le]
        congr 1
        field_simp [hu.ne']
      linarith [show 2 * (1 / Real.sqrt (2 * u)) * (Real.sqrt (lam * u) / 2) =
        Real.sqrt (lam * u) / Real.sqrt (2 * u) by ring]
    nlinarith [hsq, h1, h2, h3]
  have hsq_exp : (1 / 2 : ℝ) * (1 + Real.sqrt (lam / 2)) ^ 2 =
      1 / 2 + Real.sqrt (lam / 2) + lam / 4 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ lam / 2 by linarith)
    nlinarith
  rw [hdecomp, hsq_exp]
  linarith

theorem cLam_ge_sq {lam : ℝ} (hlam : 0 < lam) :
    (1 / 2 : ℝ) * (1 + Real.sqrt (lam / 2)) ^ 2 ≤ cLam lam := by
  obtain ⟨b, hb, heq, _⟩ := exists_min_cLam hlam
  rw [← heq]
  exact cTerm_ge_sq hlam hb

/-- Evaluation of Eq. (9) at `lam = 1 / (2 K^2)` gives `4 K / (2 K + 1)`. -/
theorem smooth_envelope_bound {K : ℝ} (hK : 0 < K) :
    let lam := 1 / (2 * K ^ 2)
    (1 + lam * K) / cLam lam ≤ 4 * K / (2 * K + 1) := by
  intro lam
  have hlam : 0 < lam := by unfold lam; positivity
  have hC := cLam_ge_sq hlam
  have hCpos : 0 < cLam lam := cLam_pos hlam
  have hsqrt : Real.sqrt (lam / 2) = 1 / (2 * K) := by
    have heq : lam / 2 = (1 / (2 * K)) ^ 2 := by unfold lam; field_simp
    rw [heq, Real.sqrt_sq (by positivity)]
  rw [hsqrt] at hC
  have hpos_rhs : 0 < (1 / 2 : ℝ) * (1 + 1 / (2 * K)) ^ 2 := by positivity
  calc (1 + lam * K) / cLam lam
      ≤ (1 + lam * K) / ((1 / 2 : ℝ) * (1 + 1 / (2 * K)) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hpos_rhs hC
    _ = 4 * K / (2 * K + 1) := by
        unfold lam
        have h2K1 : 2 * K + 1 ≠ 0 := by linarith
        field_simp [hK.ne', h2K1]
        ring

theorem four_mul_div_lt_two {K : ℝ} (hK : 0 < K) : 4 * K / (2 * K + 1) < 2 := by
  rw [div_lt_iff₀ (by linarith)]
  linarith

theorem min_smooth_lt_two {K : ℝ} (hK : 0 < K) : min K (4 * K / (2 * K + 1)) < 2 :=
  (min_le_right _ _).trans_lt (four_mul_div_lt_two hK)

/-- Chord vertex `K_b = 2b - 1/2` for the base envelope `C_lam`. -/
def kChord (b : ℕ) : ℝ := 2 * (b : ℝ) - 1 / 2

/-- Optimal price for the chord joining `K_b` and `K_{b+1}` in `C_lam`. -/
def lamChord (b : ℕ) : ℝ := 2 / ((4 * (b : ℝ) - 1) * (4 * (b : ℝ) + 3))

theorem cTerm_succ_sub (lam : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    cTerm lam (j + 1) - cTerm lam j =
      lam - 2 / ((4 * (j : ℝ) - 1) * (4 * (j : ℝ) + 3)) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 : 4 * (j : ℝ) - 1 ≠ 0 := by linarith
  have h2 : 4 * (j : ℝ) + 3 ≠ 0 := by linarith
  unfold cTerm
  push_cast
  have h3 : 4 * ((j : ℝ) + 1) - 1 = 4 * (j : ℝ) + 3 := by ring
  rw [h3]
  have hfrac : 2 * ((j : ℝ) + 1) / (4 * (j : ℝ) + 3) - 2 * (j : ℝ) / (4 * (j : ℝ) - 1) =
      -(2 / ((4 * (j : ℝ) - 1) * (4 * (j : ℝ) + 3))) := by
    rw [div_sub_div _ _ h2 h1, ← neg_div]
    congr 1 <;> ring
  linarith

theorem cLam_at_chord {b : ℕ} (hb : 1 ≤ b) :
    cLam (lamChord b) = cTerm (lamChord b) b ∧
      cTerm (lamChord b) b = cTerm (lamChord b) (b + 1) ∧
      cLam (lamChord b) = (8 * (b : ℝ) * ((b : ℝ) + 1)) / ((4 * (b : ℝ) - 1) * (4 * (b : ℝ) + 3)) := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hlam : 0 < lamChord b := by
    unfold lamChord
    exact div_pos (by norm_num) (mul_pos (by linarith) (by linarith))
  have hstep_up : ∀ k : ℕ, cTerm (lamChord b) b ≤ cTerm (lamChord b) (b + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hdiff := cTerm_succ_sub (lamChord b) (b + k) (by omega)
      have hnn : 0 ≤ cTerm (lamChord b) (b + k + 1) - cTerm (lamChord b) (b + k) := by
        rw [hdiff]
        unfold lamChord
        have hle : (4 * (b : ℝ) - 1) * (4 * (b : ℝ) + 3) ≤
            (4 * ((b + k : ℕ) : ℝ) - 1) * (4 * ((b + k : ℕ) : ℝ) + 3) := by
          push_cast; nlinarith
        have hpos1 : 0 < (4 * (b : ℝ) - 1) * (4 * (b : ℝ) + 3) := by nlinarith
        have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hpos1 hle
        linarith
      rw [show b + (k + 1) = b + k + 1 by omega]
      linarith
  have hstep_down : ∀ j : ℕ, 1 ≤ j → j ≤ b → cTerm (lamChord b) b ≤ cTerm (lamChord b) j := by
    intro j hj hjb
    have hrec : ∀ d : ℕ, j + d ≤ b → cTerm (lamChord b) (j + d) ≤ cTerm (lamChord b) j := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hdiff := cTerm_succ_sub (lamChord b) (j + d) (by omega)
        have h1 : (1 : ℝ) ≤ ((j + d : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j + d by omega)
        have h2 : ((j + d : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show j + d ≤ b by omega)
        have hle : (4 * ((j + d : ℕ) : ℝ) - 1) * (4 * ((j + d : ℕ) : ℝ) + 3) ≤
            (4 * (b : ℝ) - 1) * (4 * (b : ℝ) + 3) := by nlinarith
        have hpos1 : 0 < (4 * ((j + d : ℕ) : ℝ) - 1) * (4 * ((j + d : ℕ) : ℝ) + 3) := by nlinarith
        have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hpos1 hle
        have hnp : cTerm (lamChord b) (j + d + 1) - cTerm (lamChord b) (j + d) ≤ 0 := by
          rw [hdiff]; unfold lamChord; linarith
        have hprev := ih (by omega)
        rw [show j + (d + 1) = j + d + 1 by omega]
        linarith
    have := hrec (b - j) (by omega)
    rwa [show j + (b - j) = b by omega] at this
  have hmin : cLam (lamChord b) = cTerm (lamChord b) b := by
    apply le_antisymm (cLam_le hlam hb)
    obtain ⟨j, hj, hj_eq, _⟩ := exists_min_cLam hlam
    rw [← hj_eq]
    by_cases hjb : j ≤ b
    · exact hstep_down j hj hjb
    · have := hstep_up (j - b)
      rwa [show b + (j - b) = j by omega] at this
  have heq_succ : cTerm (lamChord b) b = cTerm (lamChord b) (b + 1) := by
    have hdiff := cTerm_succ_sub (lamChord b) b hb
    have h0 : lamChord b - 2 / ((4 * (b : ℝ) - 1) * (4 * (b : ℝ) + 3)) = 0 := by
      unfold lamChord; ring
    linarith
  have hformula : cTerm (lamChord b) b =
      (8 * (b : ℝ) * ((b : ℝ) + 1)) / ((4 * (b : ℝ) - 1) * (4 * (b : ℝ) + 3)) := by
    unfold cTerm lamChord
    have h1 : 4 * (b : ℝ) - 1 ≠ 0 := by linarith
    have h2 : 4 * (b : ℝ) + 3 ≠ 0 := by linarith
    field_simp [h1, h2]
    ring
  exact ⟨hmin, heq_succ, hmin.trans hformula⟩

/-- The chord line `(1 + lamChord b * K) / cLam (lamChord b)` hits exact vertices
`(2b - 1/2, 2 - 1/(2b))` and `(2b + 3/2, 2 - 1/(2b + 2))`. -/
theorem chord_endpoints {b : ℕ} (hb : 1 ≤ b) :
    (1 + lamChord b * kChord b) / cLam (lamChord b) = 2 - 1 / (2 * (b : ℝ)) ∧
    (1 + lamChord b * kChord (b + 1)) / cLam (lamChord b) = 2 - 1 / (2 * ((b : ℝ) + 1)) := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hC := (cLam_at_chord hb).2.2
  rw [hC]
  unfold lamChord kChord
  have h1 : 4 * (b : ℝ) - 1 ≠ 0 := by linarith
  have h2 : 4 * (b : ℝ) + 3 ≠ 0 := by linarith
  have h3 : (b : ℝ) ≠ 0 := by linarith
  have h4 : (b : ℝ) + 1 ≠ 0 := by linarith
  constructor
  · field_simp [h1, h2, h3, h4]
    ring
  · push_cast
    field_simp [h1, h2, h3, h4]
    ring

/-- Step difference for `cPrimeTerm` at `j >= 2`. -/
theorem cPrimeTerm_succ_sub (lam : ℝ) (j : ℕ) (hj : 2 ≤ j) :
    cPrimeTerm lam (j + 1) - cPrimeTerm lam j =
      lam - 1 / ((2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 1)) := by
  have hj1 : j ≠ 1 := by omega
  have hj2 : j + 1 ≠ 1 := by omega
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 : 2 * (j : ℝ) - 1 ≠ 0 := by linarith
  have h2 : 2 * (j : ℝ) + 1 ≠ 0 := by linarith
  simp only [cPrimeTerm, hj1, hj2, ↓reduceIte]
  push_cast
  have h3 : 2 * ((j : ℝ) + 1) - 1 = 2 * (j : ℝ) + 1 := by ring
  rw [h3]
  have hfrac : ((j : ℝ) + 1) / (2 * (j : ℝ) + 1) - (j : ℝ) / (2 * (j : ℝ) - 1) =
      -(1 / ((2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 1))) := by
    rw [div_sub_div _ _ h2 h1, ← neg_div]
    congr 1 <;> ring
  linarith

/-- First segment of the stronger envelope: at `lam = 1/30`, `C'_{1/30} = 7/10`,
giving `(30 + K) / 21` joining `(3/2, 3/2)` and `(5, 5/3)`. -/
theorem cPrimeLam_first_segment :
    cPrimeLam (1 / 30) = 7 / 10 ∧
      (∀ K : ℝ, (1 + (1 / 30 : ℝ) * K) / cPrimeLam (1 / 30) = (30 + K) / 21) := by
  have hlam : (0 : ℝ) < 1 / 30 := by norm_num
  have h1 : cPrimeTerm (1 / 30) 1 = 7 / 10 := by unfold cPrimeTerm; norm_num
  have h2 : cPrimeTerm (1 / 30) 2 = 11 / 15 := by unfold cPrimeTerm; norm_num
  have h3 : cPrimeTerm (1 / 30) 3 = 7 / 10 := by unfold cPrimeTerm; norm_num
  have hup : ∀ k : ℕ, 7 / 10 ≤ cPrimeTerm (1 / 30) (3 + k) := by
    intro k
    induction k with
    | zero => rw [add_zero, h3]
    | succ k ih =>
      have hdiff := cPrimeTerm_succ_sub (1 / 30) (3 + k) (by omega)
      have hge : (35 : ℝ) ≤ (2 * ((3 + k : ℕ) : ℝ) - 1) * (2 * ((3 + k : ℕ) : ℝ) + 1) := by
        push_cast; nlinarith
      have hdiv : 1 / ((2 * ((3 + k : ℕ) : ℝ) - 1) * (2 * ((3 + k : ℕ) : ℝ) + 1)) ≤ 1 / 35 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hge
      rw [show 3 + (k + 1) = 3 + k + 1 by omega]
      linarith
  have hC : cPrimeLam (1 / 30) = 7 / 10 := by
    apply le_antisymm
    · rw [← h1]; exact cPrimeLam_le hlam le_rfl
    · obtain ⟨j, hj, hj_eq, _⟩ := exists_min_cPrimeLam hlam
      rw [← hj_eq]
      rcases (show j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | hj3
      · rw [h1]
      · rw [h2]; norm_num
      · have := hup (j - 3); rwa [show 3 + (j - 3) = j by omega] at this
  refine ⟨hC, fun K => ?_⟩
  rw [hC]
  ring

/-- Optimal price for the stronger envelope chord joining `2b - 1` and `2b + 1` (`b >= 3`). -/
def lamPrime (b : ℕ) : ℝ := 1 / ((2 * (b : ℝ) - 1) * (2 * (b : ℝ) + 1))

theorem cPrimeLam_at_chord {b : ℕ} (hb : 3 ≤ b) :
    cPrimeLam (lamPrime b) = (2 * (b : ℝ) * ((b : ℝ) + 1)) / ((2 * (b : ℝ) - 1) * (2 * (b : ℝ) + 1)) ∧
    (1 + lamPrime b * (2 * (b : ℝ) - 1)) / cPrimeLam (lamPrime b) = 2 - 1 / (b : ℝ) ∧
    (1 + lamPrime b * (2 * (b : ℝ) + 1)) / cPrimeLam (lamPrime b) = 2 - 1 / ((b : ℝ) + 1) := by
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hlam : 0 < lamPrime b := by
    unfold lamPrime
    exact div_pos (by norm_num) (mul_pos (by linarith) (by linarith))
  have h1 : 2 * (b : ℝ) - 1 ≠ 0 := by linarith
  have h2 : 2 * (b : ℝ) + 1 ≠ 0 := by linarith
  have hb1 : b ≠ 1 := by omega
  have hformula : cPrimeTerm (lamPrime b) b =
      (2 * (b : ℝ) * ((b : ℝ) + 1)) / ((2 * (b : ℝ) - 1) * (2 * (b : ℝ) + 1)) := by
    simp only [cPrimeTerm, hb1, ↓reduceIte, lamPrime]
    field_simp [h1, h2]
    ring
  have hup : ∀ k : ℕ, cPrimeTerm (lamPrime b) b ≤ cPrimeTerm (lamPrime b) (b + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hdiff := cPrimeTerm_succ_sub (lamPrime b) (b + k) (by omega)
      have hle : (2 * (b : ℝ) - 1) * (2 * (b : ℝ) + 1) ≤
          (2 * ((b + k : ℕ) : ℝ) - 1) * (2 * ((b + k : ℕ) : ℝ) + 1) := by
        push_cast; nlinarith
      have hpos : 0 < (2 * (b : ℝ) - 1) * (2 * (b : ℝ) + 1) := by nlinarith
      have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hpos hle
      have hnn : 0 ≤ cPrimeTerm (lamPrime b) (b + k + 1) - cPrimeTerm (lamPrime b) (b + k) := by
        rw [hdiff]; unfold lamPrime; linarith
      rw [show b + (k + 1) = b + k + 1 by omega]
      linarith
  have hdown : ∀ j : ℕ, 2 ≤ j → j ≤ b → cPrimeTerm (lamPrime b) b ≤ cPrimeTerm (lamPrime b) j := by
    intro j hj hjb
    have hrec : ∀ d : ℕ, j + d ≤ b → cPrimeTerm (lamPrime b) (j + d) ≤ cPrimeTerm (lamPrime b) j := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hdiff := cPrimeTerm_succ_sub (lamPrime b) (j + d) (by omega)
        have hle : (2 * ((j + d : ℕ) : ℝ) - 1) * (2 * ((j + d : ℕ) : ℝ) + 1) ≤
            (2 * (b : ℝ) - 1) * (2 * (b : ℝ) + 1) := by
          have h1' : (2 : ℝ) ≤ ((j + d : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ j + d by omega)
          have h2' : ((j + d : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show j + d ≤ b by omega)
          nlinarith
        have hpos : 0 < (2 * ((j + d : ℕ) : ℝ) - 1) * (2 * ((j + d : ℕ) : ℝ) + 1) := by
          have h1' : (2 : ℝ) ≤ ((j + d : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ j + d by omega)
          nlinarith
        have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hpos hle
        have hnp : cPrimeTerm (lamPrime b) (j + d + 1) - cPrimeTerm (lamPrime b) (j + d) ≤ 0 := by
          rw [hdiff]; unfold lamPrime; linarith
        have hprev := ih (by omega)
        rw [show j + (d + 1) = j + d + 1 by omega]
        linarith
    have := hrec (b - j) (by omega)
    rwa [show j + (b - j) = b by omega] at this
  have hj1_ge : cPrimeTerm (lamPrime b) b ≤ cPrimeTerm (lamPrime b) 1 := by
    rw [hformula]
    simp only [cPrimeTerm, ↓reduceIte, lamPrime]
    have hpos : 0 < 3 * ((2 * (b : ℝ) - 1) * (2 * (b : ℝ) + 1)) := by nlinarith
    rw [← sub_nonneg]
    have heq : (2 / 3 + 1 / ((2 * (b : ℝ) - 1) * (2 * (b : ℝ) + 1))) -
        2 * (b : ℝ) * ((b : ℝ) + 1) / ((2 * (b : ℝ) - 1) * (2 * (b : ℝ) + 1)) =
        (2 * (b : ℝ) ^ 2 - 6 * (b : ℝ) + 1) / (3 * ((2 * (b : ℝ) - 1) * (2 * (b : ℝ) + 1))) := by
      field_simp [h1, h2]
      ring
    rw [heq]
    exact div_nonneg (by nlinarith) hpos.le
  have hC : cPrimeLam (lamPrime b) = cPrimeTerm (lamPrime b) b := by
    apply le_antisymm (cPrimeLam_le hlam (by omega))
    obtain ⟨j, hj, hj_eq, _⟩ := exists_min_cPrimeLam hlam
    rw [← hj_eq]
    by_cases h1j : j = 1
    · rw [h1j]; exact hj1_ge
    · by_cases hjb : j ≤ b
      · exact hdown j (by omega) hjb
      · have := hup (j - b); rwa [show b + (j - b) = j by omega] at this
  have hCval : cPrimeLam (lamPrime b) =
      (2 * (b : ℝ) * ((b : ℝ) + 1)) / ((2 * (b : ℝ) - 1) * (2 * (b : ℝ) + 1)) :=
    hC.trans hformula
  refine ⟨hCval, ?_, ?_⟩
  · rw [hCval]; unfold lamPrime
    have hb0 : (b : ℝ) ≠ 0 := by linarith
    have hb1' : (b : ℝ) + 1 ≠ 0 := by linarith
    field_simp [h1, h2, hb0, hb1']
    ring
  · rw [hCval]; unfold lamPrime
    have hb0 : (b : ℝ) ≠ 0 := by linarith
    have hb1' : (b : ℝ) + 1 ≠ 0 := by linarith
    field_simp [h1, h2, hb0, hb1']
    ring

/-- Stronger envelope upper bound: for `K >= 5`, `inf_{lam > 0} (1 + lam * K) / C'_lam <= 2K / (K + 1)`. -/
theorem strong_envelope_ge_five {K : ℝ} (hK : 5 ≤ K) :
    ∃ lam : ℝ, 0 < lam ∧ (1 + lam * K) / cPrimeLam lam ≤ 2 * K / (K + 1) := by
  -- Pick integer b >= 3 with 2b - 1 <= K <= 2b + 1.
  let b : ℕ := (⌊K⌋₊ + 1) / 2
  have hK5 : 5 ≤ ⌊K⌋₊ := Nat.le_floor (by exact_mod_cast hK)
  have hb3 : 3 ≤ b := by omega
  have hlo : 2 * (b : ℝ) - 1 ≤ K := by
    have h1 : 2 * b ≤ ⌊K⌋₊ + 1 := Nat.mul_div_le (⌊K⌋₊ + 1) 2
    have h2 : (2 * b - 1 : ℕ) ≤ ⌊K⌋₊ := by omega
    have h3 : ((2 * b - 1 : ℕ) : ℝ) ≤ K := (Nat.cast_le.mpr h2).trans (Nat.floor_le (by linarith))
    have h4 : ((2 * b - 1 : ℕ) : ℝ) = 2 * (b : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
    linarith
  have hhi : K ≤ 2 * (b : ℝ) + 1 := by
    have h1 : ⌊K⌋₊ + 1 < 2 * (b + 1) := by omega
    have h2 : ⌊K⌋₊ ≤ 2 * b := by omega
    have h3 : K < (⌊K⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one K
    have h4 : (⌊K⌋₊ : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast h2
    linarith
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb3
  refine ⟨lamPrime b, by unfold lamPrime; exact div_pos (by norm_num) (mul_pos (by linarith) (by linarith)), ?_⟩
  have hC := (cPrimeLam_at_chord hb3).1
  rw [hC]
  unfold lamPrime
  have h1 : 2 * (b : ℝ) - 1 ≠ 0 := by linarith
  have h2 : 2 * (b : ℝ) + 1 ≠ 0 := by linarith
  have h3 : (b : ℝ) ≠ 0 := by linarith
  have h4 : (b : ℝ) + 1 ≠ 0 := by linarith
  have h5 : K + 1 ≠ 0 := by linarith
  have hden : 0 < 2 * (b : ℝ) * ((b : ℝ) + 1) * (K + 1) := by positivity
  rw [← sub_nonneg]
  have hid : 2 * K / (K + 1) -
      (1 + 1 / ((2 * (b : ℝ) - 1) * (2 * (b : ℝ) + 1)) * K) /
        (2 * (b : ℝ) * ((b : ℝ) + 1) / ((2 * (b : ℝ) - 1) * (2 * (b : ℝ) + 1))) =
      ((K - (2 * (b : ℝ) - 1)) * ((2 * (b : ℝ) + 1) - K)) /
        (2 * (b : ℝ) * ((b : ℝ) + 1) * (K + 1)) := by
    field_simp [h1, h2, h3, h4, h5]
    ring
  rw [hid]
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hden.le

/-- Piecewise stronger envelope `L_strong(K)`: `K` on `(0, 3/2]`, `(30 + K) / 21` on `[3/2, 5]`,
and `2K / (K + 1)` on `[5, infty)`. -/
def strongBound (K : ℝ) : ℝ :=
  if K ≤ 3 / 2 then K
  else if K ≤ 5 then (30 + K) / 21
  else 2 * K / (K + 1)

theorem strongBound_lt_two {K : ℝ} (_hK : 0 < K) : strongBound K < 2 := by
  unfold strongBound
  split_ifs with h1 h2
  · linarith
  · linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

end SmoothAndChordEnvelopes

section AsymptoticConsequences

/-- Constant nonzero polynomials never vanish on `secant (cube d) r`, so `NoEquation (cube d) r 0`. -/
theorem noEquation_zero (d r : ℕ) : NoEquation (cube d) r 0 := by
  intro P ⟨hHom, hvan⟩
  have hzero_mem : (0 : Tensor (cube d)) ∈ secant (cube d) r := by
    intro q hq
    exact hq 0 ⟨0, fun _ _ _ => 0, by ext a; simp [secantMap]⟩
  have h0 := hvan 0 hzero_mem
  have hC : P = MvPolynomial.C (P.coeff 0) := by
    ext m
    rw [MvPolynomial.coeff_C]
    split_ifs with hm
    · subst hm; rfl
    · by_contra hne
      have hdeg := support_degree hHom (MvPolynomial.mem_support_iff.mpr hne)
      have hm0 : m = 0 := by
        ext a
        have hle : m a ≤ ∑ x : BasisIdx (cube d), m x :=
          Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      simp [hm0] at hm
  rw [hC, MvPolynomial.eval_C] at h0
  rw [hC, h0, map_zero]

/-- Least degree `alpha_r(d)` (in `ENat`) of a nonzero homogeneous polynomial vanishing on
`sigma_r` in balanced dimensions `d, d, d`. -/
def alphaDeg (r d : ℕ) : ENat :=
  sInf {p : ENat | ∃ n : ℕ, p = n ∧ 0 < n ∧ ¬ NoEquation (cube d) r n}

theorem le_alphaDeg_of_noEquation {r d M : ℕ}
    (h : ∀ p : ℕ, p ≤ M → NoEquation (cube d) r p) :
    ((M + 1 : ℕ) : ENat) ≤ alphaDeg r d := by
  apply le_sInf
  rintro p ⟨n, rfl, _, hne⟩
  have hgt : M < n := by
    by_contra! hle
    exact hne (h n hle)
  exact_mod_cast (show M + 1 ≤ n by omega)

/-- Uniform price-envelope bound (Eq. 9) for a family of positive constants `C(lam)`. -/
def PriceEnvelope (C : ℝ → ℝ) : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ K : ℝ, 0 < K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ d : ℕ in atTop, ∀ p : ℕ, (p : ℝ) ≤ K * d →
      (W p d : ℝ) ≤ ((1 + lam * K) / C lam + ε) * d

/-- Theorem 1 (Eq. 1): uniform upper bound `min(K, 4K / (2K + 1))` on `W(p, d) / d`. -/
def EndpointEnvelope : Prop :=
  ∀ K : ℝ, 0 < K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ d : ℕ in atTop, ∀ p : ℕ, (p : ℝ) ≤ K * d →
      (W p d : ℝ) ≤ (min K (4 * K / (2 * K + 1)) + ε) * d

/-- Stronger piecewise envelope on `W(p, d) / d` using `C'_lam`. -/
def StrongerEndpointEnvelope : Prop :=
  ∀ K : ℝ, 0 < K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ d : ℕ in atTop, ∀ p : ℕ, (p : ℝ) ≤ K * d →
      (W p d : ℝ) ≤ (strongBound K + ε) * d

/-- Singleton bound `W(p, d) <= p`. -/
theorem W_le_deg (p d : ℕ) : W p d ≤ p := by
  apply W_le
  intro D _ f hf hn
  obtain ⟨L, hL, hc, ne⟩ := (singletons D p).extract (by simp) hf hn
  exact ⟨L, hL, hc.le, ne⟩

/-- Base price envelope implies Eq. (1). -/
theorem endpointEnvelope_of_priceEnvelope (h : PriceEnvelope cLam) : EndpointEnvelope := by
  intro K hK ε hε
  let lam := 1 / (2 * K ^ 2)
  have hlam : 0 < lam := by unfold lam; positivity
  filter_upwards [h lam hlam K hK ε hε] with d hd p hp
  have h1 : (W p d : ℝ) ≤ K * d := (Nat.cast_le.mpr (W_le_deg p d)).trans hp
  have h2 : (W p d : ℝ) ≤ (4 * K / (2 * K + 1) + ε) * d := by
    have hsm := smooth_envelope_bound hK
    have hdp := hd p hp
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  by_cases hm : K ≤ 4 * K / (2 * K + 1)
  · rw [min_eq_left hm]
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  · rw [min_eq_right (le_of_not_ge hm)]
    exact h2

/-- Stronger price envelope implies `StrongerEndpointEnvelope`. -/
theorem strongerEndpointEnvelope_of_priceEnvelope (h : PriceEnvelope cPrimeLam) :
    StrongerEndpointEnvelope := by
  intro K hK ε hε
  unfold strongBound
  split_ifs with h1 h2
  · filter_upwards with d p hp
    have hW : (W p d : ℝ) ≤ K * d := (Nat.cast_le.mpr (W_le_deg p d)).trans hp
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  · filter_upwards [h (1 / 30) (by norm_num) K hK ε hε] with d hd p hp
    have hseg := (cPrimeLam_first_segment.2 K)
    have hdp := hd p hp
    rw [hseg] at hdp
    exact hdp
  · obtain ⟨lam, hlam, hbd⟩ := strong_envelope_ge_five (le_of_not_ge h2)
    filter_upwards [h lam hlam K hK ε hε] with d hd p hp
    have hdp := hd p hp
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith

/-- Endpoint divergence: whenever `liminf r(d) / d >= 2` (including `r(d) = 2d` and `2d - o(d)`),
`alpha_{r(d)}(d) / d -> infty`. -/
theorem endpoint_divergence (h : EndpointEnvelope) (r : ℕ → ℕ)
    (hr : ∀ δ : ℝ, 0 < δ → ∀ᶠ d : ℕ in atTop, (2 - δ) * d ≤ (r d : ℝ)) :
    ∀ K : ℝ, 0 < K → ∀ᶠ d : ℕ in atTop,
      (∀ p : ℕ, (p : ℝ) ≤ K * d → NoEquation (cube d) (r d) p) ∧
      ((⌊K * d⌋₊ + 1 : ℕ) : ENat) ≤ alphaDeg (r d) d := by
  intro K hK
  let L := min K (4 * K / (2 * K + 1))
  have hL : L < 2 := min_smooth_lt_two hK
  let δ := (2 - L) / 2
  have hδ : 0 < δ := by unfold δ; linarith
  filter_upwards [h K hK δ hδ, hr δ hδ] with d hd hrd
  have hno : ∀ p : ℕ, (p : ℝ) ≤ K * d → NoEquation (cube d) (r d) p := by
    intro p hp
    apply W_no_equation (fun _ => le_rfl)
    have hW := hd p hp
    have hle : (W p d : ℝ) ≤ (r d : ℝ) := by
      have h1 : (L + δ) * d ≤ (2 - δ) * d := by
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        unfold δ; nlinarith
      exact hW.trans (h1.trans hrd)
    exact_mod_cast hle
  refine ⟨hno, le_alphaDeg_of_noEquation fun p hp => hno p ?_⟩
  exact (Nat.cast_le.mpr hp).trans (Nat.floor_le (by positivity))

/-- Equation (2) lower bound: for every `0 < c < 2`,
`liminf alpha_{floor(c d)}(d) / d >= max(c, c / (2 (2 - c)))`. -/
theorem linear_degree_lower_bound (h : EndpointEnvelope) {c : ℝ} (_hc0 : 0 < c) (hc2 : c < 2) :
    ∀ K : ℝ, 0 < K → K < max c (c / (2 * (2 - c))) →
      ∀ᶠ d : ℕ in atTop,
        (∀ p : ℕ, (p : ℝ) ≤ K * d → NoEquation (cube d) ⌊c * d⌋₊ p) ∧
        ((⌊K * d⌋₊ + 1 : ℕ) : ENat) ≤ alphaDeg ⌊c * d⌋₊ d := by
  intro K hK hKlt
  have hLlt : min K (4 * K / (2 * K + 1)) < c := by
    rcases lt_max_iff.mp hKlt with hKc | hKfrac
    · exact (min_le_left _ _).trans_lt hKc
    · refine (min_le_right _ _).trans_lt ?_
      have hpos : 0 < 2 * (2 - c) := by linarith
      rw [lt_div_iff₀ hpos] at hKfrac
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
  let ε := (c - min K (4 * K / (2 * K + 1))) / 2
  have hε : 0 < ε := by unfold ε; linarith
  filter_upwards [h K hK ε hε,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 / ε))] with d hd hd1
  change 1 / ε < (d : ℝ) at hd1
  have h1eps : 1 < ε * d := by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hd1
  have hfloor : c * d - 1 < (⌊c * d⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (c * d); linarith
  have hno : ∀ p : ℕ, (p : ℝ) ≤ K * d → NoEquation (cube d) ⌊c * d⌋₊ p := by
    intro p hp
    apply W_no_equation (fun _ => le_rfl)
    have hW := hd p hp
    have hle : (W p d : ℝ) ≤ (⌊c * d⌋₊ : ℝ) := by
      have hmid : (min K (4 * K / (2 * K + 1)) + ε) * d ≤ c * d - 1 := by
        have hdef : min K (4 * K / (2 * K + 1)) + ε = c - ε := by unfold ε; ring
        rw [hdef]
        linarith
      linarith
    exact_mod_cast hle
  refine ⟨hno, le_alphaDeg_of_noEquation fun p hp => hno p ?_⟩
  exact (Nat.cast_le.mpr hp).trans (Nat.floor_le (by positivity))

/-- Stronger linear lower bound on `[3/2, 5/3]`: `liminf alpha_{floor(c d)}(d) / d >= 21 c - 30`. -/
theorem strong_degree_lower_mid (h : StrongerEndpointEnvelope) {c : ℝ}
    (_hc1 : 3 / 2 ≤ c) (hc2 : c ≤ 5 / 3) :
    ∀ K : ℝ, 0 < K → K < 21 * c - 30 →
      ∀ᶠ d : ℕ in atTop,
        (∀ p : ℕ, (p : ℝ) ≤ K * d → NoEquation (cube d) ⌊c * d⌋₊ p) ∧
        ((⌊K * d⌋₊ + 1 : ℕ) : ENat) ≤ alphaDeg ⌊c * d⌋₊ d := by
  intro K hK hKlt
  have hK5 : K < 5 := by linarith
  have hSlt : strongBound K < c := by
    unfold strongBound
    split_ifs with h1 h2
    · linarith
    · linarith
    · linarith
  let ε := (c - strongBound K) / 2
  have hε : 0 < ε := by unfold ε; linarith
  filter_upwards [h K hK ε hε,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 / ε))] with d hd hd1
  change 1 / ε < (d : ℝ) at hd1
  have h1eps : 1 < ε * d := by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hd1
  have hfloor : c * d - 1 < (⌊c * d⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (c * d); linarith
  have hno : ∀ p : ℕ, (p : ℝ) ≤ K * d → NoEquation (cube d) ⌊c * d⌋₊ p := by
    intro p hp
    apply W_no_equation (fun _ => le_rfl)
    have hW := hd p hp
    have hle : (W p d : ℝ) ≤ (⌊c * d⌋₊ : ℝ) := by
      have hmid : (strongBound K + ε) * d ≤ c * d - 1 := by
        have hdef : strongBound K + ε = c - ε := by unfold ε; ring
        rw [hdef]
        linarith
      linarith
    exact_mod_cast hle
  refine ⟨hno, le_alphaDeg_of_noEquation fun p hp => hno p ?_⟩
  exact (Nat.cast_le.mpr hp).trans (Nat.floor_le (by positivity))

/-- Stronger linear lower bound on `(5/3, 2)`: `liminf alpha_{floor(c d)}(d) / d >= c / (2 - c)`. -/
theorem strong_degree_lower_high (h : StrongerEndpointEnvelope) {c : ℝ}
    (hc1 : 5 / 3 < c) (hc2 : c < 2) :
    ∀ K : ℝ, 0 < K → K < c / (2 - c) →
      ∀ᶠ d : ℕ in atTop,
        (∀ p : ℕ, (p : ℝ) ≤ K * d → NoEquation (cube d) ⌊c * d⌋₊ p) ∧
        ((⌊K * d⌋₊ + 1 : ℕ) : ENat) ≤ alphaDeg ⌊c * d⌋₊ d := by
  intro K hK hKlt
  have hSlt : strongBound K < c := by
    unfold strongBound
    split_ifs with h1 h2
    · linarith
    · linarith
    · rw [lt_div_iff₀ (by linarith)] at hKlt
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
  let ε := (c - strongBound K) / 2
  have hε : 0 < ε := by unfold ε; linarith
  filter_upwards [h K hK ε hε,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 / ε))] with d hd hd1
  change 1 / ε < (d : ℝ) at hd1
  have h1eps : 1 < ε * d := by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hd1
  have hfloor : c * d - 1 < (⌊c * d⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (c * d); linarith
  have hno : ∀ p : ℕ, (p : ℝ) ≤ K * d → NoEquation (cube d) ⌊c * d⌋₊ p := by
    intro p hp
    apply W_no_equation (fun _ => le_rfl)
    have hW := hd p hp
    have hle : (W p d : ℝ) ≤ (⌊c * d⌋₊ : ℝ) := by
      have hmid : (strongBound K + ε) * d ≤ c * d - 1 := by
        have hdef : strongBound K + ε = c - ε := by unfold ε; ring
        rw [hdef]
        linarith
      linarith
    exact_mod_cast hle
  refine ⟨hno, le_alphaDeg_of_noEquation fun p hp => hno p ?_⟩
  exact (Nat.cast_le.mpr hp).trans (Nat.floor_le (by positivity))

/-- Combined `Theta_c(d)` scaling for `alpha_{floor(c d)}(d)` for every `0 < c < 2`. -/
theorem theta_linear_degrees (h : EndpointEnvelope) {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    (∀ K : ℝ, 0 < K → K < max c (c / (2 * (2 - c))) →
      ∀ᶠ d : ℕ in atTop, ((⌊K * d⌋₊ + 1 : ℕ) : ENat) ≤ alphaDeg ⌊c * d⌋₊ d) ∧
    (∃ M : ℕ, ∀ᶠ d : ℕ in atTop, alphaDeg ⌊c * d⌋₊ d ≤ ((M * d : ℕ) : ENat)) := by
  refine ⟨fun K hK hKlt => (linear_degree_lower_bound h hc0 hc2 K hK hKlt).mono fun _ hd => hd.2, ?_⟩
  obtain ⟨M, hM⟩ := below_two c hc0 hc2
  refine ⟨M, hM.mono fun d hd => ?_⟩
  obtain ⟨_, p, hp, F, hFne, hFeq⟩ := hd
  have hp_pos : 0 < p := by
    by_contra h0
    have hp0 : p = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
    subst hp0
    exact hFne (noEquation_zero d ⌊c * d⌋₊ F hFeq)
  have hmem : (p : ENat) ∈ {q : ENat | ∃ n : ℕ, q = n ∧ 0 < n ∧ ¬ NoEquation (cube d) ⌊c * d⌋₊ n} :=
    ⟨p, rfl, hp_pos, fun hno => hFne (hno F hFeq)⟩
  exact (sInf_le hmem).trans (by exact_mod_cast hp)

end AsymptoticConsequences

end SecantEndpoint
