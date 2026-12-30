import SecantCubic.YoungDiagram
import SecantCubic.CoxeterPerm
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Young's Orthogonal Form and Diagonalization of Jucys-Murphy Elements

Self-contained construction of the irreducible unitary representation `yUnit μ` of
`Perm (Fin μ.cells.card)` on `SYT μ → ℂ`:
- Standard Young Tableaux `SYT μ`, axial distance, valid adjacent swaps `SYT.swap`
- Explicit real symmetric involutive adjacent-transposition matrices `adjMat μ i hi`
- Verification of the Coxeter type-A relations (`sq`, `comm`, `braid`), yielding the
  unitary group homomorphism `yUnit μ : Perm (Fin N) →* Matrix.unitaryGroup (SYT μ) ℂ`
- Exact diagonalization of Jucys-Murphy elements: `jmMat μ k hk = diagonal (T.content k)`
- Injectivity of the joint content vector across all diagrams of size `N`
- Bubble-sort connectedness of `SYT μ` to the row-major tableau `rowMajorSYT μ`
- Total transposition sum `centralTranspMat μ = contentSum μ • 1`
-/

noncomputable section

namespace SecantCubic

open Finset Equiv Matrix YD CoxeterPerm
open scoped Classical ComplexConjugate

namespace YoungOrth

/-! ## Standard Young Tableaux -/

/-- A Standard Young Tableau of shape `μ`: a bijection `Fin |μ| ≃ μ.cells` strictly
increasing along rows and columns. -/
structure SYT (μ : YoungDiagram) where
  toEquiv : Fin μ.cells.card ≃ ↥μ.cells
  row_mono : ∀ {a b : Fin μ.cells.card},
    (toEquiv a).1.1 = (toEquiv b).1.1 → (toEquiv a).1.2 < (toEquiv b).1.2 → a < b
  col_mono : ∀ {a b : Fin μ.cells.card},
    (toEquiv a).1.2 = (toEquiv b).1.2 → (toEquiv a).1.1 < (toEquiv b).1.1 → a < b

attribute [ext] SYT

instance fintypeSYT (μ : YoungDiagram) : Fintype (SYT μ) := by
  let f : SYT μ → (Fin μ.cells.card ≃ ↥μ.cells) := fun T => T.toEquiv
  have hinj : Function.Injective f := fun a b h => SYT.ext h
  exact @Fintype.ofFinite (SYT μ) (Finite.of_injective f hinj)

namespace SYT

variable {μ : YoungDiagram}

/-- Position `(row, col)` of label `k` in `T`. -/
def pos (T : SYT μ) (k : Fin μ.cells.card) : ℕ × ℕ := (T.toEquiv k).1

theorem pos_row_mono (T : SYT μ) {a b : Fin μ.cells.card}
    (hr : (T.pos a).1 = (T.pos b).1) (hc : (T.pos a).2 < (T.pos b).2) : a < b :=
  T.row_mono hr hc

theorem pos_col_mono (T : SYT μ) {a b : Fin μ.cells.card}
    (hc : (T.pos a).2 = (T.pos b).2) (hr : (T.pos a).1 < (T.pos b).1) : a < b :=
  T.col_mono hc hr

theorem pos_mem (T : SYT μ) (k : Fin μ.cells.card) : T.pos k ∈ μ :=
  (YoungDiagram.mem_cells _).mp (T.toEquiv k).2

theorem pos_injective (T : SYT μ) : Function.Injective T.pos := fun _ _ h =>
  T.toEquiv.injective (Subtype.ext h)

/-- Content `col - row` of the box containing `k` in `T`. -/
def content (T : SYT μ) (k : Fin μ.cells.card) : ℤ := cellContent (T.pos k)

/-- Coordinatewise order respects tableau labels: if `pos a ≤ pos b`, then `a ≤ b`. -/
theorem mono_of_le (T : SYT μ) {a b : Fin μ.cells.card}
    (hr : (T.pos a).1 ≤ (T.pos b).1) (hc : (T.pos a).2 ≤ (T.pos b).2) : a ≤ b := by
  rcases eq_or_lt_of_le hr with hreq | hrlt
  · rcases eq_or_lt_of_le hc with hceq | hclt
    · exact le_of_eq (T.pos_injective (Prod.ext hreq hceq))
    · exact le_of_lt (T.row_mono hreq hclt)
  · rcases eq_or_lt_of_le hc with hceq | hclt
    · exact le_of_lt (T.col_mono hceq hrlt)
    · have hmid : ((T.pos a).1, (T.pos b).2) ∈ μ :=
        μ.up_left_mem (le_of_lt hrlt) le_rfl (T.pos_mem b)
      let m := T.toEquiv.symm ⟨((T.pos a).1, (T.pos b).2), (YoungDiagram.mem_cells _).mpr hmid⟩
      have hm_pos : T.pos m = ((T.pos a).1, (T.pos b).2) := by
        dsimp only [m, pos]; simp
      have h1 : a < m := T.pos_row_mono (by rw [hm_pos]) (by rw [hm_pos]; exact hclt)
      have h2 : m < b := T.pos_col_mono (by rw [hm_pos]) (by rw [hm_pos]; exact hrlt)
      exact le_of_lt (lt_trans h1 h2)

/-- Label `0` is always placed at `(0, 0)` when `μ` is nonempty. -/
theorem pos_zero (T : SYT μ) (hpos : 0 < μ.cells.card) : T.pos ⟨0, hpos⟩ = (0, 0) := by
  have h00 : (0, 0) ∈ μ := μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) (T.pos_mem ⟨0, hpos⟩)
  let k := T.toEquiv.symm ⟨(0, 0), (YoungDiagram.mem_cells _).mpr h00⟩
  have hk_pos : T.pos k = (0, 0) := by unfold pos; simp [k]
  have hle : k ≤ ⟨0, hpos⟩ := T.mono_of_le (by rw [hk_pos]; exact Nat.zero_le _) (by rw [hk_pos]; exact Nat.zero_le _)
  have hk0 : k = ⟨0, hpos⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_iff_val_le_val.mp hle))
  rw [← hk0, hk_pos]

/-- Axial distance `content(i + 1) - content(i)`. -/
def axialDist (T : SYT μ) (i : ℕ) (hi : i + 1 < μ.cells.card) : ℤ :=
  T.content ⟨i + 1, hi⟩ - T.content ⟨i, by omega⟩

/-- The axial distance of adjacent labels in any SYT is nonzero. -/
theorem axialDist_ne_zero (T : SYT μ) (i : ℕ) (hi : i + 1 < μ.cells.card) :
    T.axialDist i hi ≠ 0 := by
  intro h0
  have hceq : T.content ⟨i + 1, hi⟩ = T.content ⟨i, by omega⟩ := sub_eq_zero.mp h0
  unfold content cellContent at hceq
  have hne : T.pos ⟨i, by omega⟩ ≠ T.pos ⟨i + 1, hi⟩ := fun he => by
    have := T.pos_injective he
    have := congrArg Fin.val this; dsimp at this; omega
  rcases lt_trichotomy (T.pos ⟨i, by omega⟩).1 (T.pos ⟨i + 1, hi⟩).1 with hlt | heq | hgt
  · have hclt : (T.pos ⟨i, by omega⟩).2 < (T.pos ⟨i + 1, hi⟩).2 := by omega
    have hmid : ((T.pos ⟨i, by omega⟩).1, (T.pos ⟨i + 1, hi⟩).2) ∈ μ :=
      μ.up_left_mem (le_of_lt hlt) le_rfl (T.pos_mem ⟨i + 1, hi⟩)
    let m := T.toEquiv.symm ⟨((T.pos ⟨i, by omega⟩).1, (T.pos ⟨i + 1, hi⟩).2), (YoungDiagram.mem_cells _).mpr hmid⟩
    have hm : T.pos m = ((T.pos ⟨i, by omega⟩).1, (T.pos ⟨i + 1, hi⟩).2) := by dsimp only [m, pos]; simp
    have h1 : (⟨i, by omega⟩ : Fin μ.cells.card) < m :=
      T.pos_row_mono (by rw [hm]) (by rw [hm]; exact hclt)
    have h2 : m < ⟨i + 1, hi⟩ :=
      T.pos_col_mono (by rw [hm]) (by rw [hm]; exact hlt)
    have := Fin.lt_def.mp h1; have := Fin.lt_def.mp h2; dsimp at *; omega
  · exact hne (Prod.ext heq (by omega))
  · have hclt : (T.pos ⟨i + 1, hi⟩).2 < (T.pos ⟨i, by omega⟩).2 := by omega
    have hle := T.mono_of_le (le_of_lt hgt) (le_of_lt hclt)
    have := Fin.le_iff_val_le_val.mp hle; dsimp at this; omega

/-- Two-step axial distance `content(i + 2) - content(i)` is also nonzero in every SYT! -/
theorem twoStep_content_ne (T : SYT μ) (i : ℕ) (hi : i + 2 < μ.cells.card) :
    T.content ⟨i + 2, hi⟩ ≠ T.content ⟨i, by omega⟩ := by
  intro hceq
  unfold content cellContent at hceq
  have hne : T.pos ⟨i, by omega⟩ ≠ T.pos ⟨i + 2, hi⟩ := fun he => by
    have := T.pos_injective he
    have := congrArg Fin.val this; dsimp at this; omega
  rcases lt_trichotomy (T.pos ⟨i, by omega⟩).1 (T.pos ⟨i + 2, hi⟩).1 with hlt | heq | hgt
  · have hclt : (T.pos ⟨i, by omega⟩).2 < (T.pos ⟨i + 2, hi⟩).2 := by omega
    have hm1 : ((T.pos ⟨i, by omega⟩).1, (T.pos ⟨i + 2, hi⟩).2) ∈ μ :=
      μ.up_left_mem (le_of_lt hlt) le_rfl (T.pos_mem ⟨i + 2, hi⟩)
    have hm2 : ((T.pos ⟨i + 2, hi⟩).1, (T.pos ⟨i, by omega⟩).2) ∈ μ :=
      μ.up_left_mem le_rfl (le_of_lt hclt) (T.pos_mem ⟨i + 2, hi⟩)
    let m1 := T.toEquiv.symm ⟨((T.pos ⟨i, by omega⟩).1, (T.pos ⟨i + 2, hi⟩).2), (YoungDiagram.mem_cells _).mpr hm1⟩
    let m2 := T.toEquiv.symm ⟨((T.pos ⟨i + 2, hi⟩).1, (T.pos ⟨i, by omega⟩).2), (YoungDiagram.mem_cells _).mpr hm2⟩
    have hp1 : T.pos m1 = ((T.pos ⟨i, by omega⟩).1, (T.pos ⟨i + 2, hi⟩).2) := by dsimp only [m1, pos]; simp
    have hp2 : T.pos m2 = ((T.pos ⟨i + 2, hi⟩).1, (T.pos ⟨i, by omega⟩).2) := by dsimp only [m2, pos]; simp
    have ha1 : (⟨i, by omega⟩ : Fin μ.cells.card) < m1 := T.pos_row_mono (by rw [hp1]) (by rw [hp1]; exact hclt)
    have ha2 : m1 < ⟨i + 2, hi⟩ := T.pos_col_mono (by rw [hp1]) (by rw [hp1]; exact hlt)
    have hb1 : (⟨i, by omega⟩ : Fin μ.cells.card) < m2 := T.pos_col_mono (by rw [hp2]) (by rw [hp2]; exact hlt)
    have hb2 : m2 < ⟨i + 2, hi⟩ := T.pos_row_mono (by rw [hp2]) (by rw [hp2]; exact hclt)
    have hval1 : m1.val = i + 1 := by have := Fin.lt_def.mp ha1; have := Fin.lt_def.mp ha2; dsimp at *; omega
    have hval2 : m2.val = i + 1 := by have := Fin.lt_def.mp hb1; have := Fin.lt_def.mp hb2; dsimp at *; omega
    have hm_eq : m1 = m2 := Fin.ext (hval1.trans hval2.symm)
    have hpos_eq : T.pos m1 = T.pos m2 := congrArg T.pos hm_eq
    rw [hp1, hp2] at hpos_eq
    have := congrArg Prod.fst hpos_eq; dsimp at this; omega
  · exact hne (Prod.ext heq (by omega))
  · have hclt : (T.pos ⟨i + 2, hi⟩).2 < (T.pos ⟨i, by omega⟩).2 := by omega
    have hle := T.mono_of_le (le_of_lt hgt) (le_of_lt hclt)
    have := Fin.le_iff_val_le_val.mp hle; dsimp at this; omega

/-- If `|axialDist i| ≥ 2`, then `pos i` and `pos (i + 1)` lie in different rows and columns. -/
theorem ne_row_col_of_abs_axialDist_ge_two (T : SYT μ) {i : ℕ} (hi : i + 1 < μ.cells.card)
    (hge : 2 ≤ |T.axialDist i hi|) :
    (T.pos ⟨i, by omega⟩).1 ≠ (T.pos ⟨i + 1, hi⟩).1 ∧
    (T.pos ⟨i, by omega⟩).2 ≠ (T.pos ⟨i + 1, hi⟩).2 := by
  constructor
  · intro hr
    have hclt : (T.pos ⟨i, by omega⟩).2 < (T.pos ⟨i + 1, hi⟩).2 := by
      rcases lt_trichotomy (T.pos ⟨i, by omega⟩).2 (T.pos ⟨i + 1, hi⟩).2 with h | h | h
      · exact h
      · exact absurd (T.pos_injective (Prod.ext hr h)) (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
      · have := T.row_mono hr.symm h; have := Fin.lt_def.mp this; dsimp at this; omega
    have hc1 : (T.pos ⟨i, by omega⟩).2 + 1 = (T.pos ⟨i + 1, hi⟩).2 := by
      by_contra hne
      have hmid : ((T.pos ⟨i, by omega⟩).1, (T.pos ⟨i, by omega⟩).2 + 1) ∈ μ :=
        μ.up_left_mem (le_of_eq hr) (Nat.succ_le_of_lt hclt) (T.pos_mem ⟨i + 1, hi⟩)
      let m := T.toEquiv.symm ⟨((T.pos ⟨i, by omega⟩).1, (T.pos ⟨i, by omega⟩).2 + 1), (YoungDiagram.mem_cells _).mpr hmid⟩
      have hm : T.pos m = ((T.pos ⟨i, by omega⟩).1, (T.pos ⟨i, by omega⟩).2 + 1) := by dsimp only [m, pos]; simp
      have h1 : (⟨i, by omega⟩ : Fin μ.cells.card) < m := T.pos_row_mono (by rw [hm]) (by rw [hm]; omega)
      have h2 : m < ⟨i + 1, hi⟩ := T.pos_row_mono (by rw [hm, hr]) (by rw [hm]; omega)
      have := Fin.lt_def.mp h1; have := Fin.lt_def.mp h2; dsimp at *; omega
    unfold axialDist content cellContent at hge
    have h1 : ((T.pos ⟨i + 1, hi⟩).1 : ℤ) = (T.pos ⟨i, by omega⟩).1 := by exact_mod_cast hr.symm
    have h2 : ((T.pos ⟨i + 1, hi⟩).2 : ℤ) = (T.pos ⟨i, by omega⟩).2 + 1 := by exact_mod_cast hc1.symm
    rw [h1, h2] at hge
    norm_num at hge
  · intro hc
    have hrlt : (T.pos ⟨i, by omega⟩).1 < (T.pos ⟨i + 1, hi⟩).1 := by
      rcases lt_trichotomy (T.pos ⟨i, by omega⟩).1 (T.pos ⟨i + 1, hi⟩).1 with h | h | h
      · exact h
      · exact absurd (T.pos_injective (Prod.ext h hc)) (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
      · have := T.col_mono hc.symm h; have := Fin.lt_def.mp this; dsimp at this; omega
    have hr1 : (T.pos ⟨i, by omega⟩).1 + 1 = (T.pos ⟨i + 1, hi⟩).1 := by
      by_contra hne
      have hmid : ((T.pos ⟨i, by omega⟩).1 + 1, (T.pos ⟨i, by omega⟩).2) ∈ μ :=
        μ.up_left_mem (Nat.succ_le_of_lt hrlt) (le_of_eq hc) (T.pos_mem ⟨i + 1, hi⟩)
      let m := T.toEquiv.symm ⟨((T.pos ⟨i, by omega⟩).1 + 1, (T.pos ⟨i, by omega⟩).2), (YoungDiagram.mem_cells _).mpr hmid⟩
      have hm : T.pos m = ((T.pos ⟨i, by omega⟩).1 + 1, (T.pos ⟨i, by omega⟩).2) := by dsimp only [m, pos]; simp
      have h1 : (⟨i, by omega⟩ : Fin μ.cells.card) < m := T.pos_col_mono (by rw [hm]) (by rw [hm]; omega)
      have h2 : m < ⟨i + 1, hi⟩ := T.pos_col_mono (by rw [hm, hc]) (by rw [hm]; omega)
      have := Fin.lt_def.mp h1; have := Fin.lt_def.mp h2; dsimp at *; omega
    unfold axialDist content cellContent at hge
    have h1 : ((T.pos ⟨i + 1, hi⟩).2 : ℤ) = (T.pos ⟨i, by omega⟩).2 := by exact_mod_cast hc.symm
    have h2 : ((T.pos ⟨i + 1, hi⟩).1 : ℤ) = (T.pos ⟨i, by omega⟩).1 + 1 := by exact_mod_cast hr1.symm
    rw [h1, h2] at hge
    norm_num at hge

theorem adjSwap_rev_unique {N i : ℕ} (hi : i + 1 < N) {a b : Fin N}
    (hblt : b < a) (hlt : adjSwap i hi a < adjSwap i hi b) :
    adjSwap i hi a = ⟨i, by omega⟩ ∧ adjSwap i hi b = ⟨i + 1, hi⟩ := by
  have hbv := Fin.lt_def.mp hblt
  have hltv := Fin.lt_def.mp hlt
  have hval : ∀ x : Fin N, (adjSwap i hi x).val =
      if x.val = i then i + 1 else if x.val = i + 1 then i else x.val := by
    intro x
    unfold adjSwap
    by_cases hx1 : x = ⟨i, by omega⟩
    · rw [hx1]; simp
    · by_cases hx2 : x = ⟨i + 1, hi⟩
      · rw [hx2]; simp [show i + 1 ≠ i by omega]
      · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
        have h1 : x.val ≠ i := fun h => hx1 (Fin.ext h)
        have h2 : x.val ≠ i + 1 := fun h => hx2 (Fin.ext h)
        simp [h1, h2]
  have ha := hval a
  have hb := hval b
  split_ifs at ha hb <;> first | omega | exact ⟨Fin.ext ha, Fin.ext hb⟩

/-- Swap adjacent labels `i` and `i + 1` in `T` when `|axialDist i| ≥ 2`. -/
def swapAdj (T : SYT μ) (i : ℕ) (hi : i + 1 < μ.cells.card) (hge : 2 ≤ |T.axialDist i hi|) :
    SYT μ where
  toEquiv := (adjSwap i hi).trans T.toEquiv
  row_mono := by
    intro a b hr hc
    have hlt := T.row_mono hr hc
    have hne := ne_row_col_of_abs_axialDist_ge_two T hi hge
    by_contra hnot
    have hba : b ≤ a := not_lt.mp hnot
    rcases eq_or_lt_of_le hba with rfl | hblt
    · exact lt_irrefl _ hlt
    · have h1 := adjSwap_rev_unique hi hblt hlt
      rw [Equiv.trans_apply, Equiv.trans_apply, h1.1, h1.2] at hr
      exact hne.1 hr
  col_mono := by
    intro a b hc hr
    have hlt := T.col_mono hc hr
    have hne := ne_row_col_of_abs_axialDist_ge_two T hi hge
    by_contra hnot
    have hba : b ≤ a := not_lt.mp hnot
    rcases eq_or_lt_of_le hba with rfl | hblt
    · exact lt_irrefl _ hlt
    · have h1 := adjSwap_rev_unique hi hblt hlt
      rw [Equiv.trans_apply, Equiv.trans_apply, h1.1, h1.2] at hc
      exact hne.2 hc

theorem swapAdj_pos (T : SYT μ) {i : ℕ} (hi : i + 1 < μ.cells.card)
    (hge : 2 ≤ |T.axialDist i hi|) (k : Fin μ.cells.card) :
    (T.swapAdj i hi hge).pos k = T.pos (adjSwap i hi k) := rfl

theorem swapAdj_content (T : SYT μ) {i : ℕ} (hi : i + 1 < μ.cells.card)
    (hge : 2 ≤ |T.axialDist i hi|) (k : Fin μ.cells.card) :
    (T.swapAdj i hi hge).content k = T.content (adjSwap i hi k) := rfl

theorem swapAdj_axialDist (T : SYT μ) {i : ℕ} (hi : i + 1 < μ.cells.card)
    (hge : 2 ≤ |T.axialDist i hi|) :
    (T.swapAdj i hi hge).axialDist i hi = -T.axialDist i hi := by
  unfold axialDist
  rw [swapAdj_content, swapAdj_content]
  simp [adjSwap]

theorem swapAdj_ne_self (T : SYT μ) {i : ℕ} (hi : i + 1 < μ.cells.card)
    (hge : 2 ≤ |T.axialDist i hi|) : T.swapAdj i hi hge ≠ T := by
  intro heq
  have h := congrArg (fun S : SYT μ => S.axialDist i hi) heq
  rw [swapAdj_axialDist] at h
  have h0 := T.axialDist_ne_zero i hi
  omega

theorem swapAdj_swapAdj (T : SYT μ) {i : ℕ} (hi : i + 1 < μ.cells.card)
    (hge : 2 ≤ |T.axialDist i hi|)
    (hge' : 2 ≤ |(T.swapAdj i hi hge).axialDist i hi|) :
    (T.swapAdj i hi hge).swapAdj i hi hge' = T := by
  apply SYT.ext
  apply Equiv.ext
  intro k
  change T.toEquiv (adjSwap i hi (adjSwap i hi k)) = T.toEquiv k
  simp [adjSwap]

theorem eq_swapAdj_iff (T U : SYT μ) {i : ℕ} (hi : i + 1 < μ.cells.card) :
    (∃ hge : 2 ≤ |T.axialDist i hi|, U = T.swapAdj i hi hge) ↔
    (∃ hge : 2 ≤ |U.axialDist i hi|, T = U.swapAdj i hi hge) := by
  constructor <;> rintro ⟨hge, rfl⟩
  · have hge' : 2 ≤ |(T.swapAdj i hi hge).axialDist i hi| := by
      rw [swapAdj_axialDist, abs_neg]; exact hge
    exact ⟨hge', (swapAdj_swapAdj T hi hge hge').symm⟩
  · have hge' : 2 ≤ |(U.swapAdj i hi hge).axialDist i hi| := by
      rw [swapAdj_axialDist, abs_neg]; exact hge
    exact ⟨hge', (swapAdj_swapAdj U hi hge hge').symm⟩

theorem swapAdj_iff_equiv (T U : SYT μ) {i : ℕ} (hi : i + 1 < μ.cells.card) :
    (∃ hge : 2 ≤ |T.axialDist i hi|, U = T.swapAdj i hi hge) ↔
    U.toEquiv = (adjSwap i hi).trans T.toEquiv := by
  constructor
  · rintro ⟨_, rfl⟩; rfl
  · intro heq
    have hge : 2 ≤ |T.axialDist i hi| := by
      by_contra hlt
      have hne0 := T.axialDist_ne_zero i hi
      have h1 : T.axialDist i hi = 1 ∨ T.axialDist i hi = -1 := by
        rcases lt_or_gt_of_ne hne0 with hneg | hpos
        · rw [abs_of_neg hneg] at hlt; right; omega
        · rw [abs_of_pos hpos] at hlt; left; omega
      have hposU : ∀ k, U.pos k = T.pos (adjSwap i hi k) := fun k => by
        unfold pos; rw [heq]; rfl
      have hne_pos : T.pos ⟨i, by omega⟩ ≠ T.pos ⟨i + 1, hi⟩ := fun h => by
        have := congrArg Fin.val (T.pos_injective h); dsimp at this; omega
      have hle_either : (T.pos ⟨i, by omega⟩).1 ≤ (T.pos ⟨i + 1, hi⟩).1 ∧
          (T.pos ⟨i, by omega⟩).2 ≤ (T.pos ⟨i + 1, hi⟩).2 := by
        unfold axialDist content cellContent at h1
        rcases h1 with h1 | h1
        · -- `c2 - r2 - (c1 - r1) = 1`
          rcases lt_trichotomy (T.pos ⟨i, by omega⟩).1 (T.pos ⟨i + 1, hi⟩).1 with hr | hr | hr
          · exact ⟨le_of_lt hr, by omega⟩
          · exact ⟨le_of_eq hr, by omega⟩
          · have hcle : (T.pos ⟨i + 1, hi⟩).2 ≤ (T.pos ⟨i, by omega⟩).2 := by omega
            have := T.mono_of_le (le_of_lt hr) hcle
            have := Fin.le_iff_val_le_val.mp this; dsimp at this; omega
        · -- `c2 - r2 - (c1 - r1) = -1`
          rcases lt_trichotomy (T.pos ⟨i, by omega⟩).2 (T.pos ⟨i + 1, hi⟩).2 with hc | hc | hc
          · exact ⟨by omega, le_of_lt hc⟩
          · exact ⟨by omega, le_of_eq hc⟩
          · have hrle : (T.pos ⟨i + 1, hi⟩).1 ≤ (T.pos ⟨i, by omega⟩).1 := by omega
            have := T.mono_of_le hrle (le_of_lt hc)
            have := Fin.le_iff_val_le_val.mp this; dsimp at this; omega
      have hU_le : (U.pos ⟨i + 1, hi⟩).1 ≤ (U.pos ⟨i, by omega⟩).1 ∧
          (U.pos ⟨i + 1, hi⟩).2 ≤ (U.pos ⟨i, by omega⟩).2 := by
        rw [hposU, hposU]; simp [adjSwap]; exact hle_either
      have hU_ord := U.mono_of_le hU_le.1 hU_le.2
      have := Fin.le_iff_val_le_val.mp hU_ord; dsimp at this; omega
    exact ⟨hge, SYT.ext heq⟩

end SYT

/-! ## Adjacent transposition matrices and Coxeter relations -/

/-- Off-diagonal orthogonal amplitude `sqrt(1 - 1 / d^2)` for nonzero integer `d`. -/
def offAmp (d : ℤ) : ℝ := Real.sqrt (1 - 1 / (d : ℝ) ^ 2)

theorem offAmp_neg (d : ℤ) : offAmp (-d) = offAmp d := by
  unfold offAmp; simp

theorem offAmp_sq {d : ℤ} (hd : d ≠ 0) : (offAmp d) ^ 2 = 1 - 1 / (d : ℝ) ^ 2 := by
  unfold offAmp
  refine Real.sq_sqrt ?_
  have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ d ^ 2 := by rcases lt_or_gt_of_ne hd with h | h <;> nlinarith
    exact_mod_cast this
  have hdiv : 1 / (d : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ hd1 (by positivity)
  linarith

theorem offAmp_pos {d : ℤ} (hd : 2 ≤ |d|) : 0 < offAmp d := by
  unfold offAmp
  apply Real.sqrt_pos.mpr
  have hd2 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by
    have : (4 : ℤ) ≤ d ^ 2 := by
      have : d ≤ -2 ∨ 2 ≤ d := by
        rcases le_or_gt 0 d with h | h
        · rw [abs_of_nonneg h] at hd; right; omega
        · rw [abs_of_neg h] at hd; left; omega
      rcases this with h | h <;> nlinarith
    exact_mod_cast this
  have hdiv : 1 / (d : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  linarith

/-- Young's orthogonal matrix for the adjacent transposition `s_i = (i, i + 1)`. -/
def adjMat (μ : YoungDiagram) (i : ℕ) (hi : i + 1 < μ.cells.card) :
    Matrix (SYT μ) (SYT μ) ℂ := fun T U =>
  if U = T then (((1 : ℝ) / (T.axialDist i hi : ℝ)) : ℂ)
  else if U.toEquiv = (adjSwap i hi).trans T.toEquiv then ((offAmp (T.axialDist i hi) : ℝ) : ℂ)
  else 0

theorem adjMat_apply_self (μ : YoungDiagram) (i : ℕ) (hi : i + 1 < μ.cells.card) (T : SYT μ) :
    adjMat μ i hi T T = (((1 : ℝ) / (T.axialDist i hi : ℝ)) : ℂ) := by
  simp [adjMat]

theorem adjMat_apply_swap (μ : YoungDiagram) (i : ℕ) (hi : i + 1 < μ.cells.card) (T : SYT μ)
    (hge : 2 ≤ |T.axialDist i hi|) :
    adjMat μ i hi T (T.swapAdj i hi hge) = ((offAmp (T.axialDist i hi) : ℝ) : ℂ) := by
  have h1 : (T.swapAdj i hi hge).toEquiv = (adjSwap i hi).trans T.toEquiv := rfl
  unfold adjMat
  rw [if_neg (T.swapAdj_ne_self hi hge), if_pos h1]

theorem adjMat_apply_swap_symm (μ : YoungDiagram) (i : ℕ) (hi : i + 1 < μ.cells.card) (T : SYT μ)
    (hge : 2 ≤ |T.axialDist i hi|) :
    adjMat μ i hi (T.swapAdj i hi hge) T = ((offAmp (T.axialDist i hi) : ℝ) : ℂ) := by
  have hge' : 2 ≤ |(T.swapAdj i hi hge).axialDist i hi| := by
    rw [SYT.swapAdj_axialDist, abs_neg]; exact hge
  have h := adjMat_apply_swap μ i hi (T.swapAdj i hi hge) hge'
  rwa [T.swapAdj_swapAdj hi hge hge', SYT.swapAdj_axialDist, offAmp_neg] at h

theorem adjMat_apply_other (μ : YoungDiagram) (i : ℕ) (hi : i + 1 < μ.cells.card) (T U : SYT μ)
    (hne1 : U ≠ T) (hne2 : U.toEquiv ≠ (adjSwap i hi).trans T.toEquiv) :
    adjMat μ i hi T U = 0 := by
  simp [adjMat, hne1, hne2]

theorem adjMat_conjTranspose (μ : YoungDiagram) (i : ℕ) (hi : i + 1 < μ.cells.card) :
    (adjMat μ i hi)ᴴ = adjMat μ i hi := by
  ext T U
  simp only [conjTranspose_apply]
  by_cases hTU : T = U
  · subst hTU; simp [adjMat]
  · have hUT : U ≠ T := Ne.symm hTU
    by_cases hsw : U.toEquiv = (adjSwap i hi).trans T.toEquiv
    · obtain ⟨hge, rfl⟩ := (SYT.swapAdj_iff_equiv T U hi).mpr hsw
      rw [adjMat_apply_swap_symm μ i hi T hge, adjMat_apply_swap μ i hi T hge]
      simp
    · have hsw' : T.toEquiv ≠ (adjSwap i hi).trans U.toEquiv := by
        intro h
        apply hsw
        rw [h, ← Equiv.trans_assoc]
        have h1 : (adjSwap i hi).trans (adjSwap i hi) = Equiv.refl _ := by
          ext k; simp [adjSwap]
        rw [h1, Equiv.refl_trans]
      rw [adjMat_apply_other μ i hi U T hTU hsw', adjMat_apply_other μ i hi T U hUT hsw, star_zero]

/-- Every row of `adjMat μ i hi` has at most 2 nonzero entries (`T` and `T.swapAdj`). -/
theorem adjMat_row_sum {α : Type*} [AddCommMonoid α] [Module ℂ α]
    (μ : YoungDiagram) (i : ℕ) (hi : i + 1 < μ.cells.card) (T : SYT μ) (g : SYT μ → α) :
    ∑ V : SYT μ, adjMat μ i hi T V • g V =
      (((1 : ℝ) / (T.axialDist i hi : ℝ)) : ℂ) • g T +
      if h : 2 ≤ |T.axialDist i hi| then
        ((offAmp (T.axialDist i hi) : ℝ) : ℂ) • g (T.swapAdj i hi h)
      else 0 := by
  by_cases h : 2 ≤ |T.axialDist i hi|
  · rw [dif_pos h]
    let S := T.swapAdj i hi h
    have hST : S ≠ T := T.swapAdj_ne_self hi h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ T),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hST, Finset.mem_univ S⟩)]
    have hrest : ∑ V ∈ (Finset.univ.erase T).erase S, adjMat μ i hi T V • g V = 0 := by
      refine Finset.sum_eq_zero fun V hV => ?_
      obtain ⟨hVS, hVT⟩ := Finset.mem_erase.mp hV
      have hVT' := (Finset.mem_erase.mp hVT).1
      have hnot : V.toEquiv ≠ (adjSwap i hi).trans T.toEquiv := fun he =>
        hVS (SYT.ext he)
      rw [adjMat_apply_other μ i hi T V hVT' hnot, zero_smul]
    rw [hrest, add_zero, adjMat_apply_self, adjMat_apply_swap μ i hi T h]
  · rw [dif_neg h, add_zero]
    rw [Finset.sum_eq_single T]
    · rw [adjMat_apply_self]
    · intro V _ hVT
      have hnot : V.toEquiv ≠ (adjSwap i hi).trans T.toEquiv := fun he => by
        obtain ⟨hge, _⟩ := (SYT.swapAdj_iff_equiv T V hi).mpr he
        exact h hge
      rw [adjMat_apply_other μ i hi T V hVT hnot, zero_smul]
    · intro hn; exact (hn (Finset.mem_univ T)).elim

/-- Helper for matrix multiplication by `adjMat` on the left. -/
theorem adjMat_mul_apply (μ : YoungDiagram) (i : ℕ) (hi : i + 1 < μ.cells.card)
    (M : Matrix (SYT μ) (SYT μ) ℂ) (T U : SYT μ) :
    (adjMat μ i hi * M) T U =
      (((1 : ℝ) / (T.axialDist i hi : ℝ)) : ℂ) * M T U +
      if h : 2 ≤ |T.axialDist i hi| then
        ((offAmp (T.axialDist i hi) : ℝ) : ℂ) * M (T.swapAdj i hi h) U
      else 0 := by
  rw [Matrix.mul_apply]
  simpa only [smul_eq_mul] using adjMat_row_sum μ i hi T (fun V => M V U)

/-- Coxeter relation 1: `(adjMat μ i hi)^2 = 1`. -/
theorem adjMat_sq (μ : YoungDiagram) (i : ℕ) (hi : i + 1 < μ.cells.card) :
    adjMat μ i hi * adjMat μ i hi = 1 := by
  ext T U
  rw [adjMat_mul_apply]
  have hd0 : (T.axialDist i hi : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (T.axialDist_ne_zero i hi)
  by_cases h : 2 ≤ |T.axialDist i hi|
  · rw [dif_pos h]
    let S := T.swapAdj i hi h
    have hST : S ≠ T := T.swapAdj_ne_self hi h
    have hSge : 2 ≤ |S.axialDist i hi| := by rw [SYT.swapAdj_axialDist, abs_neg]; exact h
    by_cases hUT : U = T
    · subst U
      rw [adjMat_apply_self, Matrix.one_apply_eq, adjMat_apply_swap_symm μ i hi T h]
      have hR : (1 : ℝ) / (T.axialDist i hi : ℝ) * (1 / (T.axialDist i hi : ℝ)) +
          offAmp (T.axialDist i hi) * offAmp (T.axialDist i hi) = 1 := by
        have hsq := offAmp_sq (T.axialDist_ne_zero i hi)
        rw [← sq, ← sq, hsq]; field_simp [hd0]; ring
      have hC : ((((1 : ℝ) / (T.axialDist i hi : ℝ) * (1 / (T.axialDist i hi : ℝ)) +
          offAmp (T.axialDist i hi) * offAmp (T.axialDist i hi)) : ℝ) : ℂ) = 1 := by exact_mod_cast hR
      simpa using hC
    · by_cases hUS : U = S
      · subst U
        rw [Matrix.one_apply_ne (Ne.symm hST), adjMat_apply_swap μ i hi T h, adjMat_apply_self,
          SYT.swapAdj_axialDist]
        push_cast
        ring
      · have hnot1 : U.toEquiv ≠ (adjSwap i hi).trans T.toEquiv := fun he => hUS (SYT.ext he)
        have hnot2 : U.toEquiv ≠ (adjSwap i hi).trans S.toEquiv := fun he => by
          apply hUT
          apply SYT.ext
          rw [he]
          change ((adjSwap i hi).trans ((adjSwap i hi).trans T.toEquiv)) = T.toEquiv
          rw [← Equiv.trans_assoc]
          have h1 : (adjSwap i hi).trans (adjSwap i hi) = Equiv.refl _ := by ext k; simp [adjSwap]
          rw [h1, Equiv.refl_trans]
        rw [Matrix.one_apply_ne (Ne.symm hUT), adjMat_apply_other μ i hi T U hUT hnot1,
          adjMat_apply_other μ i hi S U hUS hnot2]
        simp
  · rw [dif_neg h, add_zero]
    have hne0 := T.axialDist_ne_zero i hi
    have hd_sq : (T.axialDist i hi : ℝ) ^ 2 = 1 := by
      have : T.axialDist i hi = 1 ∨ T.axialDist i hi = -1 := by
        rcases lt_or_gt_of_ne hne0 with hneg | hpos
        · rw [abs_of_neg hneg] at h; right; omega
        · rw [abs_of_pos hpos] at h; left; omega
      rcases this with h1 | h1 <;> simp [h1]
    by_cases hUT : U = T
    · subst U
      rw [adjMat_apply_self, Matrix.one_apply_eq]
      have hR : (1 : ℝ) / (T.axialDist i hi : ℝ) * (1 / (T.axialDist i hi : ℝ)) = 1 := by
        field_simp [hd0]; rw [← hd_sq]
      have hC : ((((1 : ℝ) / (T.axialDist i hi : ℝ) * (1 / (T.axialDist i hi : ℝ))) : ℝ) : ℂ) = 1 := by
        exact_mod_cast hR
      simpa using hC
    · have hnot : U.toEquiv ≠ (adjSwap i hi).trans T.toEquiv := fun he => by
        obtain ⟨hge, _⟩ := (SYT.swapAdj_iff_equiv T U hi).mpr he
        exact h hge
      rw [Matrix.one_apply_ne (Ne.symm hUT), adjMat_apply_other μ i hi T U hUT hnot, mul_zero]

/-- Coxeter relation 2: `adjMat i * adjMat j = adjMat j * adjMat i` for `i + 2 ≤ j`. -/
theorem adjMat_comm (μ : YoungDiagram) {i j : ℕ} (hi : i + 1 < μ.cells.card)
    (hj : j + 1 < μ.cells.card) (hij : i + 2 ≤ j) :
    adjMat μ i hi * adjMat μ j hj = adjMat μ j hj * adjMat μ i hi := by
  have hdisj : adjSwap i hi * adjSwap j hj = adjSwap j hj * adjSwap i hi := by
    apply Perm.Disjoint.commute
    intro x
    by_cases hx : x = ⟨i, by omega⟩ ∨ x = ⟨i + 1, hi⟩
    · right
      rcases hx with rfl | rfl <;>
        exact swap_apply_of_ne_of_ne (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
          (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
    · left; push Not at hx; exact swap_apply_of_ne_of_ne hx.1 hx.2
  have hdist_i : ∀ (T : SYT μ) (h : 2 ≤ |T.axialDist j hj|),
      (T.swapAdj j hj h).axialDist i hi = T.axialDist i hi := by
    intro T h
    unfold SYT.axialDist
    rw [SYT.swapAdj_content, SYT.swapAdj_content]
    have h1 : adjSwap j hj ⟨i + 1, hi⟩ = ⟨i + 1, hi⟩ :=
      swap_apply_of_ne_of_ne (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
        (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
    have h2 : adjSwap j hj ⟨i, by omega⟩ = ⟨i, by omega⟩ :=
      swap_apply_of_ne_of_ne (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
        (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
    rw [h1, h2]
  have hdist_j : ∀ (T : SYT μ) (h : 2 ≤ |T.axialDist i hi|),
      (T.swapAdj i hi h).axialDist j hj = T.axialDist j hj := by
    intro T h
    unfold SYT.axialDist
    rw [SYT.swapAdj_content, SYT.swapAdj_content]
    have h1 : adjSwap i hi ⟨j + 1, hj⟩ = ⟨j + 1, hj⟩ :=
      swap_apply_of_ne_of_ne (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
        (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
    have h2 : adjSwap i hi ⟨j, by omega⟩ = ⟨j, by omega⟩ :=
      swap_apply_of_ne_of_ne (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
        (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
    rw [h1, h2]
  ext T U
  rw [adjMat_mul_apply, adjMat_mul_apply]
  -- Expand both sides in terms of `T`, `s_i T`, `s_j T`, `s_i s_j T`!
  -- Notice `adjMat` only has nonzero entries at `T`, `s_i T`, `s_j T`, `s_i s_j T`.
  by_cases hi2 : 2 ≤ |T.axialDist i hi| <;> by_cases hj2 : 2 ≤ |T.axialDist j hj|
  · rw [dif_pos hi2, dif_pos hj2]
    let Ti := T.swapAdj i hi hi2
    let Tj := T.swapAdj j hj hj2
    have hTi_j : 2 ≤ |Ti.axialDist j hj| := by rwa [hdist_j T hi2]
    have hTj_i : 2 ≤ |Tj.axialDist i hi| := by rwa [hdist_i T hj2]
    let Tij := Ti.swapAdj j hj hTi_j
    have hTij_eq : Tj.swapAdj i hi hTj_i = Tij := by
      apply SYT.ext
      apply Equiv.ext
      intro k
      change T.toEquiv ((adjSwap j hj * adjSwap i hi) k) = T.toEquiv ((adjSwap i hi * adjSwap j hj) k)
      rw [hdisj]
    have hne_Ti : Ti ≠ T := T.swapAdj_ne_self hi hi2
    have hne_Tj : Tj ≠ T := T.swapAdj_ne_self hj hj2
    have hne_Ti_Tj : Ti ≠ Tj := by
      intro heq
      have h1 := congrArg (fun S : SYT μ => S.pos ⟨i, by omega⟩) heq
      rw [SYT.swapAdj_pos, SYT.swapAdj_pos] at h1
      have ha : adjSwap i hi ⟨i, by omega⟩ = ⟨i + 1, hi⟩ := by simp [adjSwap]
      have hb : adjSwap j hj ⟨i, by omega⟩ = ⟨i, by omega⟩ :=
        swap_apply_of_ne_of_ne (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
          (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
      rw [ha, hb] at h1
      have := congrArg Fin.val (T.pos_injective h1); dsimp at this; omega
    have hne_Tij_T : Tij ≠ T := by
      intro heq
      have h1 := congrArg (fun S : SYT μ => S.pos ⟨i, by omega⟩) heq
      rw [SYT.swapAdj_pos, SYT.swapAdj_pos] at h1
      have ha : adjSwap j hj ⟨i, by omega⟩ = ⟨i, by omega⟩ :=
        swap_apply_of_ne_of_ne (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
          (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
      have hb : adjSwap i hi ⟨i, by omega⟩ = ⟨i + 1, hi⟩ := by simp [adjSwap]
      rw [ha, hb] at h1
      have := congrArg Fin.val (T.pos_injective h1); dsimp at this; omega
    have hne_Tij_Ti : Tij ≠ Ti := Ti.swapAdj_ne_self hj hTi_j
    have hne_Tij_Tj : Tij ≠ Tj := by rw [← hTij_eq]; exact Tj.swapAdj_ne_self hi hTj_i
    by_cases hU1 : U = T
    · subst U
      rw [adjMat_apply_self, adjMat_apply_self,
        adjMat_apply_other μ j hj Ti T hne_Ti.symm (fun he => hne_Ti_Tj (SYT.ext (by
          have := (SYT.swapAdj_iff_equiv Ti T hj).mpr he
          obtain ⟨h', hTeq⟩ := this
          have h1 := congrArg (fun S : SYT μ => S.toEquiv) hTeq
          exact (by
            have h2 := congrArg (Equiv.trans (adjSwap j hj)) h1
            dsimp [SYT.swapAdj] at h2
            rw [← Equiv.trans_assoc] at h2
            have hsq : (adjSwap j hj).trans (adjSwap j hj) = Equiv.refl _ := by ext k; simp [adjSwap]
            rw [hsq, Equiv.refl_trans] at h2
            exact h2.symm)))),
        adjMat_apply_other μ i hi Tj T hne_Tj.symm (fun he => hne_Ti_Tj.symm (SYT.ext (by
          have h2 := congrArg (Equiv.trans (adjSwap i hi)) he
          rw [← Equiv.trans_assoc] at h2
          have hsq : (adjSwap i hi).trans (adjSwap i hi) = Equiv.refl _ := by ext k; simp [adjSwap]
          rw [hsq, Equiv.refl_trans] at h2
          exact h2.symm)))]
      ring
    · by_cases hU2 : U = Ti
      · subst U
        rw [adjMat_apply_other μ j hj T Ti hne_Ti (fun he => hne_Ti_Tj (SYT.ext he)),
          adjMat_apply_self, adjMat_apply_swap μ i hi T hi2,
          adjMat_apply_other μ i hi Tj Ti hne_Ti_Tj (fun he => by
            have h2 : Ti = Tj.swapAdj i hi hTj_i := SYT.ext he
            rw [hTij_eq] at h2; exact hne_Tij_Ti h2.symm),
          hdist_j T hi2]
        ring
      · by_cases hU3 : U = Tj
        · subst U
          rw [adjMat_apply_swap μ j hj T hj2,
            adjMat_apply_other μ j hj Ti Tj hne_Ti_Tj.symm (fun he => hne_Tij_Tj (SYT.ext he.symm)),
            adjMat_apply_other μ i hi T Tj hne_Tj (fun he => hne_Ti_Tj (SYT.ext he.symm)),
            adjMat_apply_self, hdist_i T hj2]
          ring
        · by_cases hU4 : U = Tij
          · subst U
            rw [adjMat_apply_other μ j hj T Tij hne_Tij_T (fun he => hne_Tij_Tj (SYT.ext he)),
              adjMat_apply_swap μ j hj Ti hTi_j,
              adjMat_apply_other μ i hi T Tij hne_Tij_T (fun he => hne_Tij_Ti (SYT.ext he)),
              ← hTij_eq, adjMat_apply_swap μ i hi Tj hTj_i, hdist_j T hi2, hdist_i T hj2]
            ring
          · have hn1 : U.toEquiv ≠ (adjSwap j hj).trans T.toEquiv := fun he => hU3 (SYT.ext he)
            have hn2 : U.toEquiv ≠ (adjSwap j hj).trans Ti.toEquiv := fun he => hU4 (SYT.ext he)
            have hn3 : U.toEquiv ≠ (adjSwap i hi).trans T.toEquiv := fun he => hU2 (SYT.ext he)
            have hn4 : U.toEquiv ≠ (adjSwap i hi).trans Tj.toEquiv := fun he => hU4 (by rw [← hTij_eq]; exact SYT.ext he)
            rw [adjMat_apply_other μ j hj T U hU1 hn1, adjMat_apply_other μ j hj Ti U hU2 hn2,
              adjMat_apply_other μ i hi T U hU1 hn3, adjMat_apply_other μ i hi Tj U hU3 hn4]
            simp
  · rw [dif_pos hi2, dif_neg hj2, add_zero]
    let Ti := T.swapAdj i hi hi2
    have hTi_j : ¬ 2 ≤ |Ti.axialDist j hj| := by rwa [hdist_j T hi2]
    have hne_Ti : Ti ≠ T := T.swapAdj_ne_self hi hi2
    by_cases hU1 : U = T
    · subst U
      rw [adjMat_apply_self, adjMat_apply_self,
        adjMat_apply_other μ j hj Ti T hne_Ti.symm (fun he => hTi_j (SYT.swapAdj_iff_equiv Ti T hj |>.mpr he).1)]
      ring
    · by_cases hU2 : U = Ti
      · subst U
        rw [adjMat_apply_other μ j hj T Ti hne_Ti (fun he => hj2 (SYT.swapAdj_iff_equiv T Ti hj |>.mpr he).1),
          adjMat_apply_self, adjMat_apply_swap μ i hi T hi2, hdist_j T hi2]
        ring
      · rw [adjMat_apply_other μ j hj T U hU1 (fun he => hj2 (SYT.swapAdj_iff_equiv T U hj |>.mpr he).1),
          adjMat_apply_other μ j hj Ti U hU2 (fun he => hTi_j (SYT.swapAdj_iff_equiv Ti U hj |>.mpr he).1),
          adjMat_apply_other μ i hi T U hU1 (fun he => hU2 (SYT.ext he))]
        simp
  · rw [dif_neg hi2, dif_pos hj2, add_zero]
    let Tj := T.swapAdj j hj hj2
    have hTj_i : ¬ 2 ≤ |Tj.axialDist i hi| := by rwa [hdist_i T hj2]
    have hne_Tj : Tj ≠ T := T.swapAdj_ne_self hj hj2
    by_cases hU1 : U = T
    · subst U
      rw [adjMat_apply_self, adjMat_apply_self,
        adjMat_apply_other μ i hi Tj T hne_Tj.symm (fun he => hTj_i (SYT.swapAdj_iff_equiv Tj T hi |>.mpr he).1)]
      ring
    · by_cases hU3 : U = Tj
      · subst U
        rw [adjMat_apply_swap μ j hj T hj2,
          adjMat_apply_other μ i hi T Tj hne_Tj (fun he => hi2 (SYT.swapAdj_iff_equiv T Tj hi |>.mpr he).1),
          adjMat_apply_self, hdist_i T hj2]
        ring
      · rw [adjMat_apply_other μ j hj T U hU1 (fun he => hU3 (SYT.ext he)),
          adjMat_apply_other μ i hi T U hU1 (fun he => hi2 (SYT.swapAdj_iff_equiv T U hi |>.mpr he).1),
          adjMat_apply_other μ i hi Tj U hU3 (fun he => hTj_i (SYT.swapAdj_iff_equiv Tj U hi |>.mpr he).1)]
        simp
  · rw [dif_neg hi2, dif_neg hj2, add_zero, add_zero]
    by_cases hU1 : U = T
    · subst U; rw [adjMat_apply_self, adjMat_apply_self]; ring
    · rw [adjMat_apply_other μ j hj T U hU1 (fun he => hj2 (SYT.swapAdj_iff_equiv T U hj |>.mpr he).1),
        adjMat_apply_other μ i hi T U hU1 (fun he => hi2 (SYT.swapAdj_iff_equiv T U hi |>.mpr he).1)]
      simp

/-- Helper: `adjMat` entry between `T` and `U` vanishes unless `U.toEquiv = T.toEquiv` or
`U.toEquiv = (adjSwap i hi).trans T.toEquiv`. -/
private theorem adjMat_eq_zero_of_perm {μ : YoungDiagram} {i : ℕ} {hi : i + 1 < μ.cells.card}
    {T U : SYT μ} (h1 : U.toEquiv ≠ T.toEquiv)
    (h2 : U.toEquiv ≠ (adjSwap i hi).trans T.toEquiv) :
    adjMat μ i hi T U = 0 :=
  adjMat_apply_other μ i hi T U (fun h => h1 (congrArg SYT.toEquiv h)) h2

/-- A 6-element local coordinate check for the Coxeter braid relation on `{i, i + 1, i + 2}`.
Because `d₁ = c₁ - c₀ ≠ 0`, `d₂ = c₂ - c₁ ≠ 0`, and `d₃ = d₁ + d₂ = c₂ - c₀ ≠ 0` in every
SYT, every entry `(T, U)` of `adjMat i * adjMat (i+1) * adjMat i` equals the corresponding
entry of `adjMat (i+1) * adjMat i * adjMat (i+1)`. -/
theorem adjMat_braid (μ : YoungDiagram) {i : ℕ} (hi : i + 2 < μ.cells.card) :
    adjMat μ i (by omega) * adjMat μ (i + 1) hi * adjMat μ i (by omega) =
    adjMat μ (i + 1) hi * adjMat μ i (by omega) * adjMat μ (i + 1) hi := by
  let hi1 : i + 1 < μ.cells.card := by omega
  let s1 : Perm (Fin μ.cells.card) := adjSwap i hi1
  let s2 : Perm (Fin μ.cells.card) := adjSwap (i + 1) hi
  have hs12_ne : s1 ≠ s2 := by
    intro h
    have hv := congrArg (fun π : Perm (Fin μ.cells.card) => (π ⟨i, by omega⟩).val) h
    have hne : (⟨i, by omega⟩ : Fin μ.cells.card) ≠ ⟨i + 1, hi1⟩ := by
      intro e; have := congrArg Fin.val e; dsimp at this; omega
    have hne2 : (⟨i, by omega⟩ : Fin μ.cells.card) ≠ ⟨i + 2, hi⟩ := by
      intro e; have := congrArg Fin.val e; dsimp at this; omega
    simp [s1, s2, adjSwap, swap_apply_of_ne_of_ne hne hne2] at hv
  -- For any `T`, let `p : Perm (Fin μ.cells.card) → Option (SYT μ)` be `some U` if `U.toEquiv = π.trans T.toEquiv`.
  -- Actually, direct expansion via `adjMat_mul_apply` twice is super fast and explicit!
  ext T U
  -- Compute `(A * B * C) T U = (A * (B * C)) T U` via `Matrix.mul_assoc` and `adjMat_mul_apply`!
  rw [Matrix.mul_assoc, Matrix.mul_assoc, adjMat_mul_apply, adjMat_mul_apply,
    adjMat_mul_apply, adjMat_mul_apply]
  -- Define the three nonzero integers `d1, d2, d3 = d1 + d2`.
  let d1 : ℤ := T.axialDist i hi1
  let d2 : ℤ := T.axialDist (i + 1) hi
  let d3 : ℤ := d1 + d2
  have hd1 : d1 ≠ 0 := T.axialDist_ne_zero i hi1
  have hd2 : d2 ≠ 0 := T.axialDist_ne_zero (i + 1) hi
  have hd3 : d3 ≠ 0 := by
    have heq : d3 = T.content ⟨i + 2, hi⟩ - T.content ⟨i, by omega⟩ := by
      dsimp only [d3, d1, d2, SYT.axialDist]
      have hidx : (⟨i + 1 + 1, hi⟩ : Fin μ.cells.card) = ⟨i + 2, hi⟩ := rfl
      rw [hidx]; ring
    rw [heq]
    exact sub_ne_zero.mpr (T.twoStep_content_ne i hi)
  have hd1R : (d1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd1
  have hd2R : (d2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd2
  have hd3R : (d3 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd3
  have hd3_eq : (d3 : ℝ) = (d1 : ℝ) + (d2 : ℝ) := by push_cast [d3]; rfl
  -- Note: for `T`, `π = U.toEquiv.trans T.toEquiv.symm` determines which of the 6 elements of `S_3`
  -- relates `U` to `T`! Let's case-split on the 6 distinct permutations in `S_3 = ⟨s1, s2⟩`!
  let π : Perm (Fin μ.cells.card) := U.toEquiv.trans T.toEquiv.symm
  have hU_eq : ∀ ρ : Perm (Fin μ.cells.card), U.toEquiv = ρ.trans T.toEquiv ↔ π = ρ := by
    intro ρ
    constructor
    · intro h; apply Equiv.ext; intro k; simp [π, h]
    · intro h; apply Equiv.ext; intro k; simpa [π] using congrArg (fun x => T.toEquiv (x k)) h
  -- Basic S3 multiplication table for `s1, s2`!
  have hs1_sq : s1 * s1 = 1 := swap_mul_self _ _
  have hs2_sq : s2 * s2 = 1 := swap_mul_self _ _
  have hbr : s1 * s2 * s1 = s2 * s1 * s2 := by
    ext x
    by_cases h0 : x = ⟨i, by omega⟩
    · subst h0
      have h12 : (⟨i, by omega⟩ : Fin μ.cells.card) ≠ ⟨i + 1, hi1⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
      have h13 : (⟨i, by omega⟩ : Fin μ.cells.card) ≠ ⟨i + 2, hi⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
      have h23 : (⟨i + 1, hi1⟩ : Fin μ.cells.card) ≠ ⟨i + 2, hi⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
      simp [s1, s2, adjSwap, swap_apply_of_ne_of_ne h12 h13, swap_apply_of_ne_of_ne h13.symm h23.symm]
    · by_cases h1 : x = ⟨i + 1, hi1⟩
      · subst h1
        have h12 : (⟨i, by omega⟩ : Fin μ.cells.card) ≠ ⟨i + 1, hi1⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
        have h13 : (⟨i, by omega⟩ : Fin μ.cells.card) ≠ ⟨i + 2, hi⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
        have h23 : (⟨i + 1, hi1⟩ : Fin μ.cells.card) ≠ ⟨i + 2, hi⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
        simp [s1, s2, adjSwap, swap_apply_of_ne_of_ne h12 h13, swap_apply_of_ne_of_ne h13.symm h23.symm]
      · by_cases h2 : x = ⟨i + 2, hi⟩
        · subst h2
          have h12 : (⟨i, by omega⟩ : Fin μ.cells.card) ≠ ⟨i + 1, hi1⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
          have h13 : (⟨i, by omega⟩ : Fin μ.cells.card) ≠ ⟨i + 2, hi⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
          have h23 : (⟨i + 1, hi1⟩ : Fin μ.cells.card) ≠ ⟨i + 2, hi⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
          simp [s1, s2, adjSwap, swap_apply_of_ne_of_ne h12 h13, swap_apply_of_ne_of_ne h13.symm h23.symm]
        · simp [s1, s2, adjSwap, swap_apply_of_ne_of_ne h0 h1, swap_apply_of_ne_of_ne h1 h2]
  -- Evaluate `(1, s1, s2, s1*s2, s2*s1, s1*s2*s1)` images of `i, i+1, i+2` so all 6 are distinct!
  have hS3_dist : ∀ {a b : Perm (Fin μ.cells.card)},
      a ∈ ({1, s1, s2, s1 * s2, s2 * s1, s1 * s2 * s1} : Finset _) →
      b ∈ ({1, s1, s2, s1 * s2, s2 * s1, s1 * s2 * s1} : Finset _) →
      (a ⟨i, by omega⟩ = b ⟨i, by omega⟩ ∧ a ⟨i + 1, hi1⟩ = b ⟨i + 1, hi1⟩ ∧ a ⟨i + 2, hi⟩ = b ⟨i + 2, hi⟩) →
      a = b := by
    intro a b ha hb heq
    have hfix : ∀ p ∈ ({1, s1, s2, s1 * s2, s2 * s1, s1 * s2 * s1} : Finset (Perm (Fin μ.cells.card))),
        ∀ x : Fin μ.cells.card, x ≠ ⟨i, by omega⟩ → x ≠ ⟨i + 1, hi1⟩ → x ≠ ⟨i + 2, hi⟩ → p x = x := by
      intro p hp x hx0 hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [s1, s2, adjSwap, swap_apply_of_ne_of_ne hx0 hx1, swap_apply_of_ne_of_ne hx1 hx2]
    apply Equiv.ext
    intro x
    by_cases hx0 : x = ⟨i, by omega⟩
    · subst hx0; exact heq.1
    · by_cases hx1 : x = ⟨i + 1, hi1⟩
      · subst hx1; exact heq.2.1
      · by_cases hx2 : x = ⟨i + 2, hi⟩
        · subst hx2; exact heq.2.2
        · rw [hfix a ha x hx0 hx1 hx2, hfix b hb x hx0 hx1 hx2]
  -- Evaluate the 6 permutations on `(i, i+1, i+2)`!
  have h12 : (⟨i, by omega⟩ : Fin μ.cells.card) ≠ ⟨i + 1, hi1⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
  have h13 : (⟨i, by omega⟩ : Fin μ.cells.card) ≠ ⟨i + 2, hi⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
  have h23 : (⟨i + 1, hi1⟩ : Fin μ.cells.card) ≠ ⟨i + 2, hi⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
  have hs1_val : s1 ⟨i, by omega⟩ = ⟨i + 1, hi1⟩ ∧ s1 ⟨i + 1, hi1⟩ = ⟨i, by omega⟩ ∧ s1 ⟨i + 2, hi⟩ = ⟨i + 2, hi⟩ :=
    ⟨by simp [s1, adjSwap], by simp [s1, adjSwap], swap_apply_of_ne_of_ne h13.symm h23.symm⟩
  have hs2_val : s2 ⟨i, by omega⟩ = ⟨i, by omega⟩ ∧ s2 ⟨i + 1, hi1⟩ = ⟨i + 2, hi⟩ ∧ s2 ⟨i + 2, hi⟩ = ⟨i + 1, hi1⟩ :=
    ⟨swap_apply_of_ne_of_ne h12 h13, by simp [s2, adjSwap], by simp [s2, adjSwap]⟩
  -- For any valid `S1 = T.swapAdj i`, its `(i+1)` axial distance is `d3`!
  have hd_S1_2 : ∀ h1 : 2 ≤ |d1|, (T.swapAdj i hi1 h1).axialDist (i + 1) hi = d3 := by
    intro h1
    dsimp only [SYT.axialDist, d3, d1, d2]
    rw [SYT.swapAdj_content, SYT.swapAdj_content]
    change T.content (s1 ⟨i + 2, hi⟩) - T.content (s1 ⟨i + 1, hi1⟩) = _
    rw [hs1_val.2.2, hs1_val.2.1]; ring
  -- For any valid `S2 = T.swapAdj (i+1)`, its `i` axial distance is `d3`!
  have hd_S2_1 : ∀ h2 : 2 ≤ |d2|, (T.swapAdj (i + 1) hi h2).axialDist i hi1 = d3 := by
    intro h2
    dsimp only [SYT.axialDist, d3, d1, d2]
    rw [SYT.swapAdj_content, SYT.swapAdj_content]
    change T.content (s2 ⟨i + 1, hi1⟩) - T.content (s2 ⟨i, by omega⟩) = _
    rw [hs2_val.2.1, hs2_val.1]; ring
  -- Notice: if `h1` holds, `(S1.swapAdj (i+1))` has `i` axial dist `d2`!
  have hd_S12_1 : ∀ (h1 : 2 ≤ |d1|) (h3 : 2 ≤ |(T.swapAdj i hi1 h1).axialDist (i + 1) hi|),
      ((T.swapAdj i hi1 h1).swapAdj (i + 1) hi h3).axialDist i hi1 = d2 := by
    intro h1 h3
    dsimp only [SYT.axialDist, d2]
    rw [SYT.swapAdj_content, SYT.swapAdj_content, SYT.swapAdj_content, SYT.swapAdj_content]
    change T.content (s1 (s2 ⟨i + 1, hi1⟩)) - T.content (s1 (s2 ⟨i, by omega⟩)) = _
    rw [hs2_val.2.1, hs2_val.1, hs1_val.2.2, hs1_val.1]
  have hd_S21_2 : ∀ (h2 : 2 ≤ |d2|) (h3 : 2 ≤ |(T.swapAdj (i + 1) hi h2).axialDist i hi1|),
      ((T.swapAdj (i + 1) hi h2).swapAdj i hi1 h3).axialDist (i + 1) hi = d1 := by
    intro h2 h3
    dsimp only [SYT.axialDist, d1]
    rw [SYT.swapAdj_content, SYT.swapAdj_content, SYT.swapAdj_content, SYT.swapAdj_content]
    change T.content (s2 (s1 ⟨i + 2, hi⟩)) - T.content (s2 (s1 ⟨i + 1, hi1⟩)) = _
    rw [hs1_val.2.2, hs1_val.2.1, hs2_val.2.2, hs2_val.1]
  -- Helper: compute `adjMat k (S) U` when `S.toEquiv = ρ.trans T.toEquiv`!
  -- Actually let's evaluate all `dite` branches cleanly by using a small lemma for `adjMat` entry
  -- indexed by `π = U.toEquiv.trans T.toEquiv.symm`!
  -- Notice: if `π ∉ {1, s1, s2, s1*s2, s2*s1, s1*s2*s1}`, EVERY term on both sides is 0!
  -- Let's simplify by expanding the remaining two `dite`s inside `adjMat_mul_apply`!
  have expand_S : ∀ (S : SYT μ) (a : ℕ) (ha : a + 1 < μ.cells.card)
      (b : ℕ) (hb : b + 1 < μ.cells.card),
      (adjMat μ a ha * adjMat μ b hb) S U =
        (((1 : ℝ) / (S.axialDist a ha : ℝ)) : ℂ) * adjMat μ b hb S U +
        if h : 2 ≤ |S.axialDist a ha| then
          ((offAmp (S.axialDist a ha) : ℝ) : ℂ) * adjMat μ b hb (S.swapAdj a ha h) U
        else 0 := fun S a ha b hb => adjMat_mul_apply μ a ha (adjMat μ b hb) S U
  -- Now simplify both sides by rewriting all `adjMat * adjMat` using `expand_S`!
  have hne_s1_1 : s1 ≠ 1 := fun h => h12 (by simpa [h] using hs1_val.1.symm)
  have hne_s2_1 : s2 ≠ 1 := fun h => h23 (by simpa [h] using hs2_val.2.1.symm)
  have hne_s12_1 : s1 * s2 ≠ 1 := fun h => by
    have := congrArg (fun p : Perm (Fin μ.cells.card) => p ⟨i + 2, hi⟩) h
    simp [Perm.mul_apply, hs2_val.2.2, hs1_val.2.1, h13] at this
  have hne_s21_1 : s2 * s1 ≠ 1 := fun h => by
    have := congrArg (fun p : Perm (Fin μ.cells.card) => p ⟨i, by omega⟩) h
    simp [Perm.mul_apply, hs1_val.1, hs2_val.2.1, h13] at this
  have hne_s121_1 : s1 * s2 * s1 ≠ 1 := fun h => by
    have := congrArg (fun p : Perm (Fin μ.cells.card) => p ⟨i, by omega⟩) h
    simp [Perm.mul_apply, hs1_val.1, hs2_val.2.1, hs1_val.2.2, h13] at this
  have hne_s12_s1 : s1 * s2 ≠ s1 := fun h => hne_s2_1 (by simpa using h)
  have hne_s12_s2 : s1 * s2 ≠ s2 := fun h => hne_s1_1 (by simpa using h)
  have hne_s21_s1 : s2 * s1 ≠ s1 := fun h => hne_s2_1 (by simpa using h)
  have hne_s21_s2 : s2 * s1 ≠ s2 := fun h => hne_s1_1 (by simpa using h)
  have hne_s12_s21 : s1 * s2 ≠ s2 * s1 := fun h => by
    have := congrArg (fun p : Perm (Fin μ.cells.card) => p ⟨i, by omega⟩) h
    simp [Perm.mul_apply, hs1_val.1, hs2_val.1, hs2_val.2.1, h23] at this
  have hne_s121_s1 : s1 * s2 * s1 ≠ s1 := fun h => hne_s12_1 (by simpa using h)
  have hne_s121_s2 : s1 * s2 * s1 ≠ s2 := fun h => by
    rw [hbr] at h; exact hne_s21_1 (by simpa using h)
  have hne_s121_s12 : s1 * s2 * s1 ≠ s1 * s2 := fun h => hne_s1_1 (by
    have h' : s1 * s2 * s1 = s1 * s2 * 1 := by simpa using h
    exact mul_left_cancel h')
  have hne_s121_s21 : s1 * s2 * s1 ≠ s2 * s1 := fun h => by
    rw [hbr] at h
    have h' : s2 * s1 * s2 = s2 * s1 * 1 := by simpa using h
    exact hne_s2_1 (mul_left_cancel h')
  -- Helper: evaluate `adjMat` on `T'` where `T'.toEquiv = ρ.trans T.toEquiv` against `U`!
  -- Note: `Equiv.trans a b = b * a` in `Equiv.Perm`!
  have eval_mat : ∀ (S : SYT μ) (a : ℕ) (ha : a + 1 < μ.cells.card) (ρ : Perm (Fin μ.cells.card)),
      S.toEquiv = ρ.trans T.toEquiv →
      adjMat μ a ha S U =
        if π = ρ then (((1 : ℝ) / (S.axialDist a ha : ℝ)) : ℂ)
        else if π = ρ * adjSwap a ha then ((offAmp (S.axialDist a ha) : ℝ) : ℂ)
        else 0 := by
    intro S a ha ρ hS
    unfold adjMat
    have h1 : U = S ↔ π = ρ := by
      rw [SYT.ext_iff, hS, hU_eq]
    have h2 : U.toEquiv = (adjSwap a ha).trans S.toEquiv ↔ π = ρ * adjSwap a ha := by
      rw [hS, ← Equiv.trans_assoc, hU_eq]
      rfl
    by_cases hp1 : π = ρ
    · rw [if_pos (h1.mpr hp1), if_pos hp1]
    · rw [if_neg (mt h1.mp hp1), if_neg hp1]
      by_cases hp2 : π = ρ * adjSwap a ha
      · rw [if_pos (h2.mpr hp2), if_pos hp2]
      · rw [if_neg (mt h2.mp hp2), if_neg hp2]
  have offAmp_of_abs_lt_two : ∀ {d : ℤ}, d ≠ 0 → ¬ 2 ≤ |d| → offAmp d = 0 := by
    intro d hd hlt
    have h1 : d = 1 ∨ d = -1 := by
      rcases lt_or_gt_of_ne hd with hneg | hpos
      · rw [abs_of_neg hneg] at hlt; right; omega
      · rw [abs_of_pos hpos] at hlt; left; omega
    rcases h1 with rfl | rfl <;> simp [offAmp]
  have hS12_eq : ∀ (h1 : 2 ≤ |d1|) (h3 : 2 ≤ |(T.swapAdj i hi1 h1).axialDist (i + 1) hi|),
      ((T.swapAdj i hi1 h1).swapAdj (i + 1) hi h3).toEquiv = (s1 * s2).trans T.toEquiv := by
    intro h1 h3
    change (adjSwap (i + 1) hi).trans ((adjSwap i hi1).trans T.toEquiv) = (s1 * s2).trans T.toEquiv
    rw [← Equiv.trans_assoc]; rfl
  have hS21_eq : ∀ (h2 : 2 ≤ |d2|) (h3 : 2 ≤ |(T.swapAdj (i + 1) hi h2).axialDist i hi1|),
      ((T.swapAdj (i + 1) hi h2).swapAdj i hi1 h3).toEquiv = (s2 * s1).trans T.toEquiv := by
    intro h2 h3
    change (adjSwap i hi1).trans ((adjSwap (i + 1) hi).trans T.toEquiv) = (s2 * s1).trans T.toEquiv
    rw [← Equiv.trans_assoc]; rfl
  by_cases hp0 : π = 1
  · have hLHS : (((1 : ℝ) / (T.axialDist i hi1 : ℝ)) : ℂ) *
        ((((1 : ℝ) / (T.axialDist (i + 1) hi : ℝ)) : ℂ) * adjMat μ i hi1 T U +
          if h2 : 2 ≤ |T.axialDist (i + 1) hi| then
            ((offAmp (T.axialDist (i + 1) hi) : ℝ) : ℂ) * adjMat μ i hi1 (T.swapAdj (i + 1) hi h2) U
          else 0) +
        (if h1 : 2 ≤ |T.axialDist i hi1| then
          ((offAmp (T.axialDist i hi1) : ℝ) : ℂ) * (adjMat μ (i + 1) hi * adjMat μ i hi1) (T.swapAdj i hi1 h1) U
        else 0) =
        (((1 : ℝ) / (d1 : ℝ) * (1 / (d2 : ℝ)) * (1 / (d1 : ℝ)) +
          (offAmp d1) ^ 2 * (1 / (d3 : ℝ)) : ℝ) : ℂ) := by
      have hTU : adjMat μ i hi1 T U = ((1 / (d1 : ℝ) : ℝ) : ℂ) := by
        rw [eval_mat T i hi1 1 (Equiv.refl_trans _).symm, if_pos hp0]; push_cast; rfl
      have hS2U : ∀ h2 : 2 ≤ |T.axialDist (i + 1) hi|, adjMat μ i hi1 (T.swapAdj (i + 1) hi h2) U = 0 := by
        intro h2
        rw [eval_mat (T.swapAdj (i + 1) hi h2) i hi1 s2 rfl, if_neg (by rw [hp0]; exact hne_s2_1.symm),
          if_neg (by rw [hp0]; exact hne_s21_1.symm)]
      have hS1U : ∀ h1 : 2 ≤ |T.axialDist i hi1|,
          (adjMat μ (i + 1) hi * adjMat μ i hi1) (T.swapAdj i hi1 h1) U =
          (((1 / (d3 : ℝ)) * offAmp d1 : ℝ) : ℂ) := by
        intro h1
        rw [expand_S]
        have hA : adjMat μ i hi1 (T.swapAdj i hi1 h1) U = ((offAmp d1 : ℝ) : ℂ) := by
          rw [eval_mat (T.swapAdj i hi1 h1) i hi1 s1 rfl, if_neg (by rw [hp0]; exact hne_s1_1.symm),
            if_pos (by change π = s1 * s1; rw [hs1_sq, hp0]), SYT.swapAdj_axialDist, offAmp_neg]
        have hB : ∀ h3 : 2 ≤ |(T.swapAdj i hi1 h1).axialDist (i + 1) hi|,
            adjMat μ i hi1 ((T.swapAdj i hi1 h1).swapAdj (i + 1) hi h3) U = 0 := by
          intro h3
          rw [eval_mat _ i hi1 (s1 * s2) (hS12_eq h1 h3),
            if_neg (by rw [hp0]; exact hne_s12_1.symm),
            if_neg (by change π ≠ s1 * s2 * s1; rw [hp0]; exact hne_s121_1.symm)]
        have hC : (if h3 : 2 ≤ |(T.swapAdj i hi1 h1).axialDist (i + 1) hi| then
            ((offAmp ((T.swapAdj i hi1 h1).axialDist (i + 1) hi) : ℝ) : ℂ) *
              adjMat μ i hi1 ((T.swapAdj i hi1 h1).swapAdj (i + 1) hi h3) U else 0) = 0 := by
          split_ifs with h3 <;> [rw [hB h3, mul_zero]; rfl]
        rw [hA, hC, add_zero, hd_S1_2 h1]; push_cast; ring
      rw [hTU]
      have hz2 : (if h2 : 2 ≤ |T.axialDist (i + 1) hi| then
          ((offAmp (T.axialDist (i + 1) hi) : ℝ) : ℂ) * adjMat μ i hi1 (T.swapAdj (i + 1) hi h2) U else 0) = 0 := by
        split_ifs with h2
        · rw [hS2U h2, mul_zero]
        · rfl
      rw [hz2, add_zero]
      by_cases h1 : 2 ≤ |d1|
      · rw [dif_pos h1, hS1U h1]; push_cast; ring
      · rw [dif_neg h1, add_zero, offAmp_of_abs_lt_two hd1 h1]; push_cast; ring
    have hRHS : (((1 : ℝ) / (T.axialDist (i + 1) hi : ℝ)) : ℂ) *
        ((((1 : ℝ) / (T.axialDist i hi1 : ℝ)) : ℂ) * adjMat μ (i + 1) hi T U +
          if h1 : 2 ≤ |T.axialDist i hi1| then
            ((offAmp (T.axialDist i hi1) : ℝ) : ℂ) * adjMat μ (i + 1) hi (T.swapAdj i hi1 h1) U
          else 0) +
        (if h2 : 2 ≤ |T.axialDist (i + 1) hi| then
          ((offAmp (T.axialDist (i + 1) hi) : ℝ) : ℂ) * (adjMat μ i hi1 * adjMat μ (i + 1) hi) (T.swapAdj (i + 1) hi h2) U
        else 0) =
        (((1 : ℝ) / (d2 : ℝ) * (1 / (d1 : ℝ)) * (1 / (d2 : ℝ)) +
          (offAmp d2) ^ 2 * (1 / (d3 : ℝ)) : ℝ) : ℂ) := by
      have hTU : adjMat μ (i + 1) hi T U = ((1 / (d2 : ℝ) : ℝ) : ℂ) := by
        rw [eval_mat T (i + 1) hi 1 (Equiv.refl_trans _).symm, if_pos hp0]; push_cast; rfl
      have hS1U : ∀ h1 : 2 ≤ |T.axialDist i hi1|, adjMat μ (i + 1) hi (T.swapAdj i hi1 h1) U = 0 := by
        intro h1
        rw [eval_mat (T.swapAdj i hi1 h1) (i + 1) hi s1 rfl, if_neg (by rw [hp0]; exact hne_s1_1.symm),
          if_neg (by rw [hp0]; exact hne_s12_1.symm)]
      have hS2U : ∀ h2 : 2 ≤ |T.axialDist (i + 1) hi|,
          (adjMat μ i hi1 * adjMat μ (i + 1) hi) (T.swapAdj (i + 1) hi h2) U =
          (((1 / (d3 : ℝ)) * offAmp d2 : ℝ) : ℂ) := by
        intro h2
        rw [expand_S]
        have hA : adjMat μ (i + 1) hi (T.swapAdj (i + 1) hi h2) U = ((offAmp d2 : ℝ) : ℂ) := by
          rw [eval_mat (T.swapAdj (i + 1) hi h2) (i + 1) hi s2 rfl, if_neg (by rw [hp0]; exact hne_s2_1.symm),
            if_pos (by change π = s2 * s2; rw [hs2_sq, hp0]), SYT.swapAdj_axialDist, offAmp_neg]
        have hB : ∀ h3 : 2 ≤ |(T.swapAdj (i + 1) hi h2).axialDist i hi1|,
            adjMat μ (i + 1) hi ((T.swapAdj (i + 1) hi h2).swapAdj i hi1 h3) U = 0 := by
          intro h3
          rw [eval_mat _ (i + 1) hi (s2 * s1) (hS21_eq h2 h3),
            if_neg (by rw [hp0]; exact hne_s21_1.symm),
            if_neg (by change π ≠ s2 * s1 * s2; rw [← hbr, hp0]; exact hne_s121_1.symm)]
        have hC : (if h3 : 2 ≤ |(T.swapAdj (i + 1) hi h2).axialDist i hi1| then
            ((offAmp ((T.swapAdj (i + 1) hi h2).axialDist i hi1) : ℝ) : ℂ) *
              adjMat μ (i + 1) hi ((T.swapAdj (i + 1) hi h2).swapAdj i hi1 h3) U else 0) = 0 := by
          split_ifs with h3 <;> [rw [hB h3, mul_zero]; rfl]
        rw [hA, hC, add_zero, hd_S2_1 h2]; push_cast; ring
      rw [hTU]
      have hz1 : (if h1 : 2 ≤ |T.axialDist i hi1| then
          ((offAmp (T.axialDist i hi1) : ℝ) : ℂ) * adjMat μ (i + 1) hi (T.swapAdj i hi1 h1) U else 0) = 0 := by
        split_ifs with h1
        · rw [hS1U h1, mul_zero]
        · rfl
      rw [hz1, add_zero]
      by_cases h2 : 2 ≤ |d2|
      · rw [dif_pos h2, hS2U h2]; push_cast; ring
      · rw [dif_neg h2, add_zero, offAmp_of_abs_lt_two hd2 h2]; push_cast; ring
    rw [hLHS, hRHS]
    congr 1
    rw [offAmp_sq hd1, offAmp_sq hd2]
    field_simp [hd1R, hd2R, hd3R]
    rw [hd3_eq]; ring
  · by_cases hp1 : π = s1
    · have h1 : 2 ≤ |d1| := ((SYT.swapAdj_iff_equiv T U hi1).mpr ((hU_eq s1).mpr hp1)).1
      have hTU1 : adjMat μ i hi1 T U = ((offAmp d1 : ℝ) : ℂ) := by
        rw [eval_mat T i hi1 1 (Equiv.refl_trans _).symm, if_neg hp0, if_pos (by simpa [s1] using hp1)]
      have hTU2 : adjMat μ (i + 1) hi T U = 0 := by
        rw [eval_mat T (i + 1) hi 1 (Equiv.refl_trans _).symm, if_neg hp0,
          if_neg (by change π ≠ 1 * s2; rw [one_mul, hp1]; exact hs12_ne)]
      have hS2_1 : ∀ h2 : 2 ≤ |d2|, adjMat μ i hi1 (T.swapAdj (i + 1) hi h2) U = 0 := by
        intro h2
        rw [eval_mat _ i hi1 s2 rfl, if_neg (by rw [hp1]; exact hs12_ne),
          if_neg (by rw [hp1]; exact hne_s21_s1.symm)]
      have hS1_2 : adjMat μ (i + 1) hi (T.swapAdj i hi1 h1) U = ((1 / (d3 : ℝ) : ℝ) : ℂ) := by
        rw [eval_mat _ (i + 1) hi s1 rfl, if_pos hp1, hd_S1_2 h1]; push_cast; rfl
      have hS1_21 : (adjMat μ (i + 1) hi * adjMat μ i hi1) (T.swapAdj i hi1 h1) U =
          (((1 / (d3 : ℝ)) * (-(1 / (d1 : ℝ))) : ℝ) : ℂ) := by
        rw [expand_S]
        have hA : adjMat μ i hi1 (T.swapAdj i hi1 h1) U = ((-(1 / (d1 : ℝ)) : ℝ) : ℂ) := by
          rw [eval_mat _ i hi1 s1 rfl, if_pos hp1, SYT.swapAdj_axialDist]; push_cast; ring
        have hB : ∀ h3 : 2 ≤ |(T.swapAdj i hi1 h1).axialDist (i + 1) hi|,
            adjMat μ i hi1 ((T.swapAdj i hi1 h1).swapAdj (i + 1) hi h3) U = 0 := by
          intro h3
          rw [eval_mat _ i hi1 (s1 * s2) (hS12_eq h1 h3),
            if_neg (by rw [hp1]; exact hne_s12_s1.symm),
            if_neg (by change π ≠ s1 * s2 * s1; rw [hp1]; exact hne_s121_s1.symm)]
        have hC : (if h3 : 2 ≤ |(T.swapAdj i hi1 h1).axialDist (i + 1) hi| then
            ((offAmp ((T.swapAdj i hi1 h1).axialDist (i + 1) hi) : ℝ) : ℂ) *
              adjMat μ i hi1 ((T.swapAdj i hi1 h1).swapAdj (i + 1) hi h3) U else 0) = 0 := by
          split_ifs with h3 <;> [rw [hB h3, mul_zero]; rfl]
        rw [hA, hC, add_zero, hd_S1_2 h1]; push_cast; ring
      have hS2_12 : ∀ h2 : 2 ≤ |d2|,
          (adjMat μ i hi1 * adjMat μ (i + 1) hi) (T.swapAdj (i + 1) hi h2) U = 0 := by
        intro h2
        rw [expand_S]
        have hA : adjMat μ (i + 1) hi (T.swapAdj (i + 1) hi h2) U = 0 := by
          rw [eval_mat _ (i + 1) hi s2 rfl, if_neg (by rw [hp1]; exact hs12_ne),
            if_neg (by change π ≠ s2 * s2; rw [hs2_sq]; exact hp0)]
        have hB : ∀ h3 : 2 ≤ |(T.swapAdj (i + 1) hi h2).axialDist i hi1|,
            adjMat μ (i + 1) hi ((T.swapAdj (i + 1) hi h2).swapAdj i hi1 h3) U = 0 := by
          intro h3
          rw [eval_mat _ (i + 1) hi (s2 * s1) (hS21_eq h2 h3),
            if_neg (by rw [hp1]; exact hne_s21_s1.symm),
            if_neg (by change π ≠ s2 * s1 * s2; rw [← hbr, hp1]; exact hne_s121_s1.symm)]
        rw [hA, mul_zero, zero_add]
        split_ifs with h3 <;> [rw [hB h3, mul_zero]; rfl]
      rw [hTU1, hTU2, dif_pos h1, dif_pos h1, hS1_21, hS1_2]
      have hz2 : (if h2 : 2 ≤ |T.axialDist (i + 1) hi| then
          ((offAmp (T.axialDist (i + 1) hi) : ℝ) : ℂ) * adjMat μ i hi1 (T.swapAdj (i + 1) hi h2) U else 0) = 0 := by
        split_ifs with h2 <;> [rw [hS2_1 h2, mul_zero]; rfl]
      have hz2' : (if h2 : 2 ≤ |T.axialDist (i + 1) hi| then
          ((offAmp (T.axialDist (i + 1) hi) : ℝ) : ℂ) *
            (adjMat μ i hi1 * adjMat μ (i + 1) hi) (T.swapAdj (i + 1) hi h2) U else 0) = 0 := by
        split_ifs with h2 <;> [rw [hS2_12 h2, mul_zero]; rfl]
      rw [hz2, hz2', mul_zero, add_zero, zero_add, add_zero]
      change (((1 : ℝ) / (d1 : ℝ)) : ℂ) * ((((1 : ℝ) / (d2 : ℝ)) : ℂ) * (offAmp d1 : ℂ)) +
          (offAmp d1 : ℂ) * (((1 / (d3 : ℝ)) * -(1 / (d1 : ℝ)) : ℝ) : ℂ) =
        (((1 : ℝ) / (d2 : ℝ)) : ℂ) * ((offAmp d1 : ℂ) * ((1 / (d3 : ℝ) : ℝ) : ℂ))
      have hR : (1 : ℝ) / (d1 : ℝ) * ((1 / (d2 : ℝ)) * offAmp d1) +
          offAmp d1 * ((1 / (d3 : ℝ)) * -(1 / (d1 : ℝ))) =
          (1 / (d2 : ℝ)) * (offAmp d1 * (1 / (d3 : ℝ))) := by
        field_simp [hd1R, hd2R, hd3R]; rw [hd3_eq]; ring
      have hC : (((1 : ℝ) / (d1 : ℝ) * ((1 / (d2 : ℝ)) * offAmp d1) +
          offAmp d1 * ((1 / (d3 : ℝ)) * -(1 / (d1 : ℝ))) : ℝ) : ℂ) =
          (((1 / (d2 : ℝ)) * (offAmp d1 * (1 / (d3 : ℝ))) : ℝ) : ℂ) := by exact_mod_cast hR
      simpa using hC
    · by_cases hp2 : π = s2
      · have h2 : 2 ≤ |d2| := ((SYT.swapAdj_iff_equiv T U hi).mpr ((hU_eq s2).mpr hp2)).1
        have hTU2 : adjMat μ (i + 1) hi T U = ((offAmp d2 : ℝ) : ℂ) := by
          rw [eval_mat T (i + 1) hi 1 (Equiv.refl_trans _).symm, if_neg hp0, if_pos (by simpa [s2] using hp2)]
        have hTU1 : adjMat μ i hi1 T U = 0 := by
          rw [eval_mat T i hi1 1 (Equiv.refl_trans _).symm, if_neg hp0,
            if_neg (by change π ≠ 1 * s1; rw [one_mul, hp2]; exact hs12_ne.symm)]
        have hS1_2 : ∀ h1 : 2 ≤ |d1|, adjMat μ (i + 1) hi (T.swapAdj i hi1 h1) U = 0 := by
          intro h1
          rw [eval_mat _ (i + 1) hi s1 rfl, if_neg (by rw [hp2]; exact hs12_ne.symm),
            if_neg (by rw [hp2]; exact hne_s12_s2.symm)]
        have hS2_1 : adjMat μ i hi1 (T.swapAdj (i + 1) hi h2) U = ((1 / (d3 : ℝ) : ℝ) : ℂ) := by
          rw [eval_mat _ i hi1 s2 rfl, if_pos hp2, hd_S2_1 h2]; push_cast; rfl
        have hS2_12 : (adjMat μ i hi1 * adjMat μ (i + 1) hi) (T.swapAdj (i + 1) hi h2) U =
            (((1 / (d3 : ℝ)) * (-(1 / (d2 : ℝ))) : ℝ) : ℂ) := by
          rw [expand_S]
          have hA : adjMat μ (i + 1) hi (T.swapAdj (i + 1) hi h2) U = ((-(1 / (d2 : ℝ)) : ℝ) : ℂ) := by
            rw [eval_mat _ (i + 1) hi s2 rfl, if_pos hp2, SYT.swapAdj_axialDist]; push_cast; ring
          have hB : ∀ h3 : 2 ≤ |(T.swapAdj (i + 1) hi h2).axialDist i hi1|,
              adjMat μ (i + 1) hi ((T.swapAdj (i + 1) hi h2).swapAdj i hi1 h3) U = 0 := by
            intro h3
            rw [eval_mat _ (i + 1) hi (s2 * s1) (hS21_eq h2 h3),
              if_neg (by rw [hp2]; exact hne_s21_s2.symm),
              if_neg (by change π ≠ s2 * s1 * s2; rw [← hbr, hp2]; exact hne_s121_s2.symm)]
          have hC : (if h3 : 2 ≤ |(T.swapAdj (i + 1) hi h2).axialDist i hi1| then
              ((offAmp ((T.swapAdj (i + 1) hi h2).axialDist i hi1) : ℝ) : ℂ) *
                adjMat μ (i + 1) hi ((T.swapAdj (i + 1) hi h2).swapAdj i hi1 h3) U else 0) = 0 := by
            split_ifs with h3 <;> [rw [hB h3, mul_zero]; rfl]
          rw [hA, hC, add_zero, hd_S2_1 h2]; push_cast; ring
        have hS1_21 : ∀ h1 : 2 ≤ |d1|,
            (adjMat μ (i + 1) hi * adjMat μ i hi1) (T.swapAdj i hi1 h1) U = 0 := by
          intro h1
          rw [expand_S]
          have hA : adjMat μ i hi1 (T.swapAdj i hi1 h1) U = 0 := by
            rw [eval_mat _ i hi1 s1 rfl, if_neg (by rw [hp2]; exact hs12_ne.symm),
              if_neg (by change π ≠ s1 * s1; rw [hs1_sq]; exact hp0)]
          have hB : ∀ h3 : 2 ≤ |(T.swapAdj i hi1 h1).axialDist (i + 1) hi|,
              adjMat μ i hi1 ((T.swapAdj i hi1 h1).swapAdj (i + 1) hi h3) U = 0 := by
            intro h3
            rw [eval_mat _ i hi1 (s1 * s2) (hS12_eq h1 h3),
              if_neg (by rw [hp2]; exact hne_s12_s2.symm),
              if_neg (by change π ≠ s1 * s2 * s1; rw [hp2]; exact hne_s121_s2.symm)]
          rw [hA, mul_zero, zero_add]
          split_ifs with h3 <;> [rw [hB h3, mul_zero]; rfl]
        rw [hTU1, hTU2, dif_pos h2, dif_pos h2, hS2_12, hS2_1]
        have hz1 : (if h1 : 2 ≤ |T.axialDist i hi1| then
            ((offAmp (T.axialDist i hi1) : ℝ) : ℂ) * adjMat μ (i + 1) hi (T.swapAdj i hi1 h1) U else 0) = 0 := by
          split_ifs with h1 <;> [rw [hS1_2 h1, mul_zero]; rfl]
        have hz1' : (if h1 : 2 ≤ |T.axialDist i hi1| then
            ((offAmp (T.axialDist i hi1) : ℝ) : ℂ) *
              (adjMat μ (i + 1) hi * adjMat μ i hi1) (T.swapAdj i hi1 h1) U else 0) = 0 := by
          split_ifs with h1 <;> [rw [hS1_21 h1, mul_zero]; rfl]
        rw [hz1, hz1', mul_zero, zero_add, add_zero, add_zero]
        change (((1 : ℝ) / (d1 : ℝ)) : ℂ) * ((offAmp d2 : ℂ) * ((1 / (d3 : ℝ) : ℝ) : ℂ)) =
          (((1 : ℝ) / (d2 : ℝ)) : ℂ) * ((((1 : ℝ) / (d1 : ℝ)) : ℂ) * (offAmp d2 : ℂ)) +
          (offAmp d2 : ℂ) * (((1 / (d3 : ℝ)) * -(1 / (d2 : ℝ)) : ℝ) : ℂ)
        have hR : (1 : ℝ) / (d1 : ℝ) * (offAmp d2 * (1 / (d3 : ℝ))) =
            (1 / (d2 : ℝ)) * ((1 / (d1 : ℝ)) * offAmp d2) +
            offAmp d2 * ((1 / (d3 : ℝ)) * -(1 / (d2 : ℝ))) := by
          field_simp [hd1R, hd2R, hd3R]; rw [hd3_eq]; ring
        have hC : (((1 : ℝ) / (d1 : ℝ) * (offAmp d2 * (1 / (d3 : ℝ))) : ℝ) : ℂ) =
            (((1 / (d2 : ℝ)) * ((1 / (d1 : ℝ)) * offAmp d2) +
              offAmp d2 * ((1 / (d3 : ℝ)) * -(1 / (d2 : ℝ))) : ℝ) : ℂ) := by exact_mod_cast hR
        simpa using hC
      · by_cases hp12 : π = s1 * s2
        · -- Case `π = s1 * s2`: reached via `T →[s1] S1 →[s2] S12` (`(1/d2) * offAmp(d1) * offAmp(d3)` on BOTH sides)!
          have hTU1 : adjMat μ i hi1 T U = 0 := by
            rw [eval_mat T i hi1 1 (Equiv.refl_trans _).symm, if_neg hp0,
              if_neg (by change π ≠ 1 * s1; rw [one_mul]; exact hp1)]
          have hTU2 : adjMat μ (i + 1) hi T U = 0 := by
            rw [eval_mat T (i + 1) hi 1 (Equiv.refl_trans _).symm, if_neg hp0,
              if_neg (by change π ≠ 1 * s2; rw [one_mul]; exact hp2)]
          have hS2_1 : ∀ h2 : 2 ≤ |d2|, adjMat μ i hi1 (T.swapAdj (i + 1) hi h2) U = 0 := by
            intro h2
            rw [eval_mat _ i hi1 s2 rfl, if_neg hp2, if_neg (by rw [hp12]; exact hne_s12_s21)]
          have hS2_12 : ∀ h2 : 2 ≤ |d2|,
              (adjMat μ i hi1 * adjMat μ (i + 1) hi) (T.swapAdj (i + 1) hi h2) U = 0 := by
            intro h2
            rw [expand_S]
            have hA : adjMat μ (i + 1) hi (T.swapAdj (i + 1) hi h2) U = 0 := by
              rw [eval_mat _ (i + 1) hi s2 rfl, if_neg hp2,
                if_neg (by change π ≠ s2 * s2; rw [hs2_sq]; exact hp0)]
            have hB : ∀ h3 : 2 ≤ |(T.swapAdj (i + 1) hi h2).axialDist i hi1|,
                adjMat μ (i + 1) hi ((T.swapAdj (i + 1) hi h2).swapAdj i hi1 h3) U = 0 := by
              intro h3
              rw [eval_mat _ (i + 1) hi (s2 * s1) (hS21_eq h2 h3),
                if_neg (by rw [hp12]; exact hne_s12_s21),
                if_neg (by change π ≠ s2 * s1 * s2; rw [← hbr, hp12]; exact hne_s121_s12.symm)]
            rw [hA, mul_zero, zero_add]
            split_ifs with h3 <;> [rw [hB h3, mul_zero]; rfl]
          rw [hTU1, hTU2, mul_zero, mul_zero, zero_add, zero_add]
          have hz2 : (if h2 : 2 ≤ |T.axialDist (i + 1) hi| then
              ((offAmp (T.axialDist (i + 1) hi) : ℝ) : ℂ) * adjMat μ i hi1 (T.swapAdj (i + 1) hi h2) U else 0) = 0 := by
            split_ifs with h2 <;> [rw [hS2_1 h2, mul_zero]; rfl]
          have hz2' : (if h2 : 2 ≤ |T.axialDist (i + 1) hi| then
              ((offAmp (T.axialDist (i + 1) hi) : ℝ) : ℂ) *
                (adjMat μ i hi1 * adjMat μ (i + 1) hi) (T.swapAdj (i + 1) hi h2) U else 0) = 0 := by
            split_ifs with h2 <;> [rw [hS2_12 h2, mul_zero]; rfl]
          rw [hz2, hz2', mul_zero, zero_add, add_zero]
          by_cases h1 : 2 ≤ |d1|
          · rw [dif_pos h1, dif_pos h1, expand_S]
            have hA : adjMat μ (i + 1) hi (T.swapAdj i hi1 h1) U = ((offAmp d3 : ℝ) : ℂ) := by
              rw [eval_mat _ (i + 1) hi s1 rfl, if_neg hp1, if_pos hp12, hd_S1_2 h1]
            have hB : adjMat μ i hi1 (T.swapAdj i hi1 h1) U = 0 := by
              rw [eval_mat _ i hi1 s1 rfl, if_neg hp1,
                if_neg (by change π ≠ s1 * s1; rw [hs1_sq]; exact hp0)]
            rw [hA, hB, mul_zero, zero_add]
            by_cases h3 : 2 ≤ |(T.swapAdj i hi1 h1).axialDist (i + 1) hi|
            · rw [dif_pos h3]
              have hC : adjMat μ i hi1 ((T.swapAdj i hi1 h1).swapAdj (i + 1) hi h3) U =
                  (((1 : ℝ) / (d2 : ℝ)) : ℂ) := by
                rw [eval_mat _ i hi1 (s1 * s2) (hS12_eq h1 h3), if_pos hp12, hd_S12_1 h1 h3]
              rw [hC, hd_S1_2 h1]; ring
            · rw [dif_neg h3, mul_zero]
              have h3' : ¬ 2 ≤ |d3| := by rwa [← hd_S1_2 h1]
              rw [offAmp_of_abs_lt_two hd3 h3']; simp
          · rw [dif_neg h1, dif_neg h1]; simp
        · by_cases hp21 : π = s2 * s1
          · -- Case `π = s2 * s1`: reached via `T →[s2] S2 →[s1] S21` (`(1/d1) * offAmp(d2) * offAmp(d3)` on BOTH sides)!
            have hTU1 : adjMat μ i hi1 T U = 0 := by
              rw [eval_mat T i hi1 1 (Equiv.refl_trans _).symm, if_neg hp0,
                if_neg (by change π ≠ 1 * s1; rw [one_mul]; exact hp1)]
            have hTU2 : adjMat μ (i + 1) hi T U = 0 := by
              rw [eval_mat T (i + 1) hi 1 (Equiv.refl_trans _).symm, if_neg hp0,
                if_neg (by change π ≠ 1 * s2; rw [one_mul]; exact hp2)]
            have hS1_2 : ∀ h1 : 2 ≤ |d1|, adjMat μ (i + 1) hi (T.swapAdj i hi1 h1) U = 0 := by
              intro h1
              rw [eval_mat _ (i + 1) hi s1 rfl, if_neg hp1, if_neg (by rw [hp21]; exact hne_s12_s21.symm)]
            have hS1_21 : ∀ h1 : 2 ≤ |d1|,
                (adjMat μ (i + 1) hi * adjMat μ i hi1) (T.swapAdj i hi1 h1) U = 0 := by
              intro h1
              rw [expand_S]
              have hA : adjMat μ i hi1 (T.swapAdj i hi1 h1) U = 0 := by
                rw [eval_mat _ i hi1 s1 rfl, if_neg hp1,
                  if_neg (by change π ≠ s1 * s1; rw [hs1_sq]; exact hp0)]
              have hB : ∀ h3 : 2 ≤ |(T.swapAdj i hi1 h1).axialDist (i + 1) hi|,
                  adjMat μ i hi1 ((T.swapAdj i hi1 h1).swapAdj (i + 1) hi h3) U = 0 := by
                intro h3
                rw [eval_mat _ i hi1 (s1 * s2) (hS12_eq h1 h3),
                  if_neg (by rw [hp21]; exact hne_s12_s21.symm),
                  if_neg (by change π ≠ s1 * s2 * s1; rw [hp21]; exact hne_s121_s21.symm)]
              rw [hA, mul_zero, zero_add]
              split_ifs with h3 <;> [rw [hB h3, mul_zero]; rfl]
            rw [hTU1, hTU2, mul_zero, mul_zero, zero_add, zero_add]
            have hz1 : (if h1 : 2 ≤ |T.axialDist i hi1| then
                ((offAmp (T.axialDist i hi1) : ℝ) : ℂ) * adjMat μ (i + 1) hi (T.swapAdj i hi1 h1) U else 0) = 0 := by
              split_ifs with h1 <;> [rw [hS1_2 h1, mul_zero]; rfl]
            have hz1' : (if h1 : 2 ≤ |T.axialDist i hi1| then
                ((offAmp (T.axialDist i hi1) : ℝ) : ℂ) *
                  (adjMat μ (i + 1) hi * adjMat μ i hi1) (T.swapAdj i hi1 h1) U else 0) = 0 := by
              split_ifs with h1 <;> [rw [hS1_21 h1, mul_zero]; rfl]
            rw [hz1, hz1', mul_zero, add_zero, zero_add]
            by_cases h2 : 2 ≤ |d2|
            · rw [dif_pos h2, dif_pos h2, expand_S]
              have hA : adjMat μ i hi1 (T.swapAdj (i + 1) hi h2) U = ((offAmp d3 : ℝ) : ℂ) := by
                rw [eval_mat _ i hi1 s2 rfl, if_neg hp2, if_pos hp21, hd_S2_1 h2]
              have hB : adjMat μ (i + 1) hi (T.swapAdj (i + 1) hi h2) U = 0 := by
                rw [eval_mat _ (i + 1) hi s2 rfl, if_neg hp2,
                  if_neg (by change π ≠ s2 * s2; rw [hs2_sq]; exact hp0)]
              rw [hA, hB, mul_zero, zero_add]
              by_cases h3 : 2 ≤ |(T.swapAdj (i + 1) hi h2).axialDist i hi1|
              · rw [dif_pos h3]
                have hC : adjMat μ (i + 1) hi ((T.swapAdj (i + 1) hi h2).swapAdj i hi1 h3) U =
                    (((1 : ℝ) / (d1 : ℝ)) : ℂ) := by
                  rw [eval_mat _ (i + 1) hi (s2 * s1) (hS21_eq h2 h3), if_pos hp21, hd_S21_2 h2 h3]
                rw [hC, hd_S2_1 h2]; ring
              · rw [dif_neg h3, mul_zero]
                have h3' : ¬ 2 ≤ |d3| := by rwa [← hd_S2_1 h2]
                rw [offAmp_of_abs_lt_two hd3 h3']; simp
            · rw [dif_neg h2, dif_neg h2]; simp
          · by_cases hp121 : π = s1 * s2 * s1
            · have hposU : ∀ k, U.pos k = T.pos ((s1 * s2 * s1) k) := fun k => by
                dsimp only [SYT.pos]; rw [(hU_eq _).mpr hp121]; rfl
              have hp121_0 : (s1 * s2 * s1) ⟨i, by omega⟩ = ⟨i + 2, hi⟩ := by
                simp [Perm.mul_apply, hs1_val.1, hs2_val.2.1, hs1_val.2.2]
              have hp121_1 : (s1 * s2 * s1) ⟨i + 1, hi1⟩ = ⟨i + 1, hi1⟩ := by
                simp [Perm.mul_apply, hs1_val.2.1, hs2_val.1, hs1_val.1]
              have hp121_2 : (s1 * s2 * s1) ⟨i + 2, hi⟩ = ⟨i, by omega⟩ := by
                simp [Perm.mul_apply, hs1_val.2.2, hs2_val.2.2, hs1_val.2.1]
              have h_incomp_abs : ∀ {x y : ℕ × ℕ},
                  ¬ (x.1 ≤ y.1 ∧ x.2 ≤ y.2) → ¬ (y.1 ≤ x.1 ∧ y.2 ≤ x.2) →
                  2 ≤ |cellContent y - cellContent x| := by
                intro x y h1 h2
                unfold cellContent
                have hcases : (x.1 < y.1 ∧ y.2 < x.2) ∨ (y.1 < x.1 ∧ x.2 < y.2) := by omega
                rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · rw [abs_of_neg (by omega)]; omega
                · rw [abs_of_pos (by omega)]; omega
              have h1 : 2 ≤ |d1| := by
                refine h_incomp_abs ?_ ?_
                · rintro ⟨hr, hc⟩
                  have hle := U.mono_of_le (a := ⟨i + 2, hi⟩) (b := ⟨i + 1, hi1⟩)
                    (by rw [hposU, hposU, hp121_2, hp121_1]; exact hr)
                    (by rw [hposU, hposU, hp121_2, hp121_1]; exact hc)
                  have := Fin.le_iff_val_le_val.mp hle; dsimp at this; omega
                · rintro ⟨hr, hc⟩
                  have hle := T.mono_of_le hr hc
                  have := Fin.le_iff_val_le_val.mp hle; dsimp at this; omega
              have h2 : 2 ≤ |d2| := by
                refine h_incomp_abs ?_ ?_
                · rintro ⟨hr, hc⟩
                  have hle := U.mono_of_le (a := ⟨i + 1, hi1⟩) (b := ⟨i, by omega⟩)
                    (by rw [hposU, hposU, hp121_1, hp121_0]; exact hr)
                    (by rw [hposU, hposU, hp121_1, hp121_0]; exact hc)
                  have := Fin.le_iff_val_le_val.mp hle; dsimp at this; omega
                · rintro ⟨hr, hc⟩
                  have hle := T.mono_of_le hr hc
                  have := Fin.le_iff_val_le_val.mp hle; dsimp at this; omega
              have h3 : 2 ≤ |d3| := by
                have heq : d3 = cellContent (T.pos ⟨i + 2, hi⟩) - cellContent (T.pos ⟨i, by omega⟩) := by
                  dsimp only [d3, d1, d2, SYT.axialDist, SYT.content]
                  have hidx : (⟨i + 1 + 1, hi⟩ : Fin μ.cells.card) = ⟨i + 2, hi⟩ := rfl
                  rw [hidx]; ring
                rw [heq]
                refine h_incomp_abs ?_ ?_
                · rintro ⟨hr, hc⟩
                  have hle := U.mono_of_le (a := ⟨i + 2, hi⟩) (b := ⟨i, by omega⟩)
                    (by rw [hposU, hposU, hp121_2, hp121_0]; exact hr)
                    (by rw [hposU, hposU, hp121_2, hp121_0]; exact hc)
                  have := Fin.le_iff_val_le_val.mp hle; dsimp at this; omega
                · rintro ⟨hr, hc⟩
                  have hle := T.mono_of_le hr hc
                  have := Fin.le_iff_val_le_val.mp hle; dsimp at this; omega
              have hTU1 : adjMat μ i hi1 T U = 0 := by
                rw [eval_mat T i hi1 1 (Equiv.refl_trans _).symm, if_neg hp0,
                  if_neg (by change π ≠ 1 * s1; rw [one_mul]; exact hp1)]
              have hTU2 : adjMat μ (i + 1) hi T U = 0 := by
                rw [eval_mat T (i + 1) hi 1 (Equiv.refl_trans _).symm, if_neg hp0,
                  if_neg (by change π ≠ 1 * s2; rw [one_mul]; exact hp2)]
              have hS1_2 : adjMat μ (i + 1) hi (T.swapAdj i hi1 h1) U = 0 := by
                rw [eval_mat _ (i + 1) hi s1 rfl, if_neg hp1, if_neg hp12]
              have hS2_1 : adjMat μ i hi1 (T.swapAdj (i + 1) hi h2) U = 0 := by
                rw [eval_mat _ i hi1 s2 rfl, if_neg hp2, if_neg hp21]
              rw [hTU1, hTU2, dif_pos h1, dif_pos h1, dif_pos h2, dif_pos h2, hS1_2, hS2_1]
              simp only [mul_zero, add_zero, zero_add]
              rw [expand_S, expand_S]
              have hA1 : adjMat μ i hi1 (T.swapAdj i hi1 h1) U = 0 := by
                rw [eval_mat _ i hi1 s1 rfl, if_neg hp1,
                  if_neg (by change π ≠ s1 * s1; rw [hs1_sq]; exact hp0)]
              have hA2 : adjMat μ (i + 1) hi (T.swapAdj (i + 1) hi h2) U = 0 := by
                rw [eval_mat _ (i + 1) hi s2 rfl, if_neg hp2,
                  if_neg (by change π ≠ s2 * s2; rw [hs2_sq]; exact hp0)]
              have h3_1 : 2 ≤ |(T.swapAdj i hi1 h1).axialDist (i + 1) hi| := by rwa [hd_S1_2 h1]
              have h3_2 : 2 ≤ |(T.swapAdj (i + 1) hi h2).axialDist i hi1| := by rwa [hd_S2_1 h2]
              rw [hA1, hA2, mul_zero, mul_zero, zero_add, zero_add, dif_pos h3_1, dif_pos h3_2]
              have hC1 : adjMat μ i hi1 ((T.swapAdj i hi1 h1).swapAdj (i + 1) hi h3_1) U =
                  ((offAmp d2 : ℝ) : ℂ) := by
                rw [eval_mat _ i hi1 (s1 * s2) (hS12_eq h1 h3_1),
                  if_neg hp12, if_pos hp121, hd_S12_1 h1 h3_1]
              have hC2 : adjMat μ (i + 1) hi ((T.swapAdj (i + 1) hi h2).swapAdj i hi1 h3_2) U =
                  ((offAmp d1 : ℝ) : ℂ) := by
                rw [eval_mat _ (i + 1) hi (s2 * s1) (hS21_eq h2 h3_2),
                  if_neg hp21, if_pos (by change π = s2 * s1 * s2; rw [← hbr]; exact hp121),
                  hd_S21_2 h2 h3_2]
              rw [hC1, hC2, hd_S1_2 h1, hd_S2_1 h2]; ring
            · have hTU1 : adjMat μ i hi1 T U = 0 := by
                rw [eval_mat T i hi1 1 (Equiv.refl_trans _).symm, if_neg hp0,
                  if_neg (by change π ≠ 1 * s1; rw [one_mul]; exact hp1)]
              have hTU2 : adjMat μ (i + 1) hi T U = 0 := by
                rw [eval_mat T (i + 1) hi 1 (Equiv.refl_trans _).symm, if_neg hp0,
                  if_neg (by change π ≠ 1 * s2; rw [one_mul]; exact hp2)]
              have hS1_2 : ∀ h1 : 2 ≤ |d1|, adjMat μ (i + 1) hi (T.swapAdj i hi1 h1) U = 0 := fun h1 => by
                rw [eval_mat _ (i + 1) hi s1 rfl, if_neg hp1, if_neg hp12]
              have hS2_1 : ∀ h2 : 2 ≤ |d2|, adjMat μ i hi1 (T.swapAdj (i + 1) hi h2) U = 0 := fun h2 => by
                rw [eval_mat _ i hi1 s2 rfl, if_neg hp2, if_neg hp21]
              have hS1_21 : ∀ h1 : 2 ≤ |d1|,
                  (adjMat μ (i + 1) hi * adjMat μ i hi1) (T.swapAdj i hi1 h1) U = 0 := fun h1 => by
                rw [expand_S]
                have hA : adjMat μ i hi1 (T.swapAdj i hi1 h1) U = 0 := by
                  rw [eval_mat _ i hi1 s1 rfl, if_neg hp1,
                    if_neg (by change π ≠ s1 * s1; rw [hs1_sq]; exact hp0)]
                have hB : ∀ h3 : 2 ≤ |(T.swapAdj i hi1 h1).axialDist (i + 1) hi|,
                    adjMat μ i hi1 ((T.swapAdj i hi1 h1).swapAdj (i + 1) hi h3) U = 0 := fun h3 => by
                  rw [eval_mat _ i hi1 (s1 * s2) (hS12_eq h1 h3),
                    if_neg hp12, if_neg hp121]
                rw [hA, mul_zero, zero_add]
                split_ifs with h3 <;> [rw [hB h3, mul_zero]; rfl]
              have hS2_12 : ∀ h2 : 2 ≤ |d2|,
                  (adjMat μ i hi1 * adjMat μ (i + 1) hi) (T.swapAdj (i + 1) hi h2) U = 0 := fun h2 => by
                rw [expand_S]
                have hA : adjMat μ (i + 1) hi (T.swapAdj (i + 1) hi h2) U = 0 := by
                  rw [eval_mat _ (i + 1) hi s2 rfl, if_neg hp2,
                    if_neg (by change π ≠ s2 * s2; rw [hs2_sq]; exact hp0)]
                have hB : ∀ h3 : 2 ≤ |(T.swapAdj (i + 1) hi h2).axialDist i hi1|,
                    adjMat μ (i + 1) hi ((T.swapAdj (i + 1) hi h2).swapAdj i hi1 h3) U = 0 := fun h3 => by
                  rw [eval_mat _ (i + 1) hi (s2 * s1) (hS21_eq h2 h3),
                    if_neg hp21, if_neg (by change π ≠ s2 * s1 * s2; rw [← hbr]; exact hp121)]
                rw [hA, mul_zero, zero_add]
                split_ifs with h3 <;> [rw [hB h3, mul_zero]; rfl]
              rw [hTU1, hTU2, mul_zero, mul_zero, zero_add, zero_add]
              split_ifs with h2 h1 h1' h2' <;> simp [hS1_2, hS2_1, hS1_21, hS2_12]

/-! ## Unitary representation `yUnit μ` and Jucys-Murphy diagonalization -/

/-- Unitary generator `adjMat μ i hi` as an element of `Matrix.unitaryGroup (SYT μ) ℂ`. -/
def adjUnit (μ : YoungDiagram) (i : ℕ) (hi : i + 1 < μ.cells.card) :
    Matrix.unitaryGroup (SYT μ) ℂ :=
  ⟨adjMat μ i hi, by
    rw [Matrix.mem_unitaryGroup_iff']
    change (adjMat μ i hi)ᴴ * adjMat μ i hi = 1
    rw [adjMat_conjTranspose, adjMat_sq]⟩

/-- Young's orthogonal unitary representation of `Perm (Fin |μ|)` on `SYT μ → ℂ`. -/
def yUnit (μ : YoungDiagram) : Perm (Fin μ.cells.card) →* Matrix.unitaryGroup (SYT μ) ℂ :=
  CoxeterPerm.extend μ.cells.card (adjUnit μ)
    ⟨fun i hi => Subtype.ext (adjMat_sq μ i hi),
     fun i j hi hj hij => Subtype.ext (adjMat_comm μ hi hj hij),
     fun i hi => Subtype.ext (adjMat_braid μ hi)⟩

/-- Matrix representation `yMat μ σ : Matrix (SYT μ) (SYT μ) ℂ`. -/
def yMat (μ : YoungDiagram) (σ : Perm (Fin μ.cells.card)) : Matrix (SYT μ) (SYT μ) ℂ :=
  (yUnit μ σ).val

theorem yMat_one (μ : YoungDiagram) : yMat μ 1 = 1 := by
  unfold yMat; rw [map_one]; rfl

theorem yMat_mul (μ : YoungDiagram) (σ τ : Perm (Fin μ.cells.card)) :
    yMat μ (σ * τ) = yMat μ σ * yMat μ τ := by
  unfold yMat; rw [map_mul]; rfl

theorem yMat_inv (μ : YoungDiagram) (σ : Perm (Fin μ.cells.card)) :
    yMat μ σ⁻¹ = (yMat μ σ)ᴴ := by
  unfold yMat
  have h1 := (yUnit μ σ).2
  rw [Matrix.mem_unitaryGroup_iff'] at h1
  have h2 : yMat μ σ⁻¹ * yMat μ σ = 1 := by
    rw [← yMat_mul, inv_mul_cancel, yMat_one]
  calc
    yMat μ σ⁻¹ = yMat μ σ⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = yMat μ σ⁻¹ * (yMat μ σ * (yMat μ σ)ᴴ) := by
        rw [show (yMat μ σ) * (yMat μ σ)ᴴ = 1 from (Matrix.mem_unitaryGroup_iff.mp (yUnit μ σ).2)]
    _ = (yMat μ σ⁻¹ * yMat μ σ) * (yMat μ σ)ᴴ := (Matrix.mul_assoc ..).symm
    _ = (yMat μ σ)ᴴ := by rw [h2, Matrix.one_mul]

theorem yMat_adjSwap (μ : YoungDiagram) (i : ℕ) (hi : i + 1 < μ.cells.card) :
    yMat μ (adjSwap i hi) = adjMat μ i hi :=
  congrArg Subtype.val (CoxeterPerm.extend_adjSwap _ i hi)

theorem yMat_swap_conjTranspose (μ : YoungDiagram) (a b : Fin μ.cells.card) :
    (yMat μ (Equiv.swap a b))ᴴ = yMat μ (Equiv.swap a b) := by
  rw [← yMat_inv, Equiv.swap_inv]

/-- `k`-th Jucys-Murphy element `L_k = ∑_{j < k} (j, k)` in Young's orthogonal form. -/
def jmMat (μ : YoungDiagram) (k : ℕ) (hk : k < μ.cells.card) : Matrix (SYT μ) (SYT μ) ℂ :=
  ∑ j : Fin k, yMat μ (Equiv.swap ⟨j.val, by omega⟩ ⟨k, hk⟩)

/-- **Diagonalization of Jucys-Murphy elements**: in the `SYT μ` basis, `L_k` is literally
the diagonal matrix of contents `T.content k`. -/
theorem jmMat_eq_diagonal (μ : YoungDiagram) (k : ℕ) (hk : k < μ.cells.card) :
    jmMat μ k hk = Matrix.diagonal (fun T : SYT μ => (T.content ⟨k, hk⟩ : ℂ)) := by
  induction k with
  | zero =>
    ext T U
    simp only [jmMat, Finset.univ_eq_empty, Finset.sum_empty, Matrix.zero_apply, Matrix.diagonal_apply]
    by_cases hTU : T = U
    · subst hTU
      rw [if_pos rfl]
      unfold SYT.content
      rw [T.pos_zero hk]
      simp [cellContent]
    · rw [if_neg hTU]
  | succ k ih =>
    have hk' : k < μ.cells.card := by omega
    -- Use `L_{k+1} = s_k L_k s_k + s_k`!
    have hrec : jmMat μ (k + 1) hk =
        adjMat μ k hk * jmMat μ k hk' * adjMat μ k hk + adjMat μ k hk := by
      unfold jmMat
      rw [Fin.sum_univ_castSucc, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [← yMat_adjSwap μ k hk, ← yMat_mul, ← yMat_mul]
        congr 1
        apply Equiv.ext; intro x
        have hjk : (⟨j.val, by omega⟩ : Fin μ.cells.card) ≠ ⟨k, hk'⟩ := by
          intro e; have := congrArg Fin.val e; dsimp at this; omega
        have hjk1 : (⟨j.val, by omega⟩ : Fin μ.cells.card) ≠ ⟨k + 1, hk⟩ := by
          intro e; have := congrArg Fin.val e; dsimp at this; omega
        have hkk1 : (⟨k, hk'⟩ : Fin μ.cells.card) ≠ ⟨k + 1, hk⟩ := by
          intro e; have := congrArg Fin.val e; dsimp at this; omega
        simp only [adjSwap, Perm.mul_apply, Fin.coe_castSucc]
        by_cases hx1 : x = ⟨j.val, by omega⟩
        · rw [hx1, Equiv.swap_apply_of_ne_of_ne hjk hjk1, Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left]
        · by_cases hx2 : x = ⟨k, hk'⟩
          · rw [hx2, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hjk1.symm hkk1.symm,
              Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hjk.symm hkk1]
          · by_cases hx3 : x = ⟨k + 1, hk⟩
            · rw [hx3, Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne hjk hjk1]
            · rw [Equiv.swap_apply_of_ne_of_ne hx2 hx3, Equiv.swap_apply_of_ne_of_ne hx1 hx2,
                Equiv.swap_apply_of_ne_of_ne hx2 hx3, Equiv.swap_apply_of_ne_of_ne hx1 hx3]
      · exact yMat_adjSwap μ k hk
    rw [hrec, ih hk', Matrix.mul_assoc]
    ext T U
    rw [Matrix.add_apply, adjMat_mul_apply]
    simp only [Matrix.diagonal_mul]
    have hd0 : (T.axialDist k hk : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (T.axialDist_ne_zero k hk)
    by_cases h : 2 ≤ |T.axialDist k hk|
    · rw [dif_pos h]
      let S := T.swapAdj k hk h
      have hST : S ≠ T := T.swapAdj_ne_self hk h
      have hSc : S.content ⟨k, hk'⟩ = T.content ⟨k + 1, hk⟩ := by
        rw [SYT.swapAdj_content]; simp [adjSwap]
      by_cases hUT : U = T
      · subst U
        rw [Matrix.diagonal_apply_eq, adjMat_apply_self, adjMat_apply_swap_symm μ k hk T h, hSc]
        have hR : (1 : ℝ) / (T.axialDist k hk : ℝ) * ((T.content ⟨k, hk'⟩ : ℝ) * (1 / (T.axialDist k hk : ℝ))) +
            offAmp (T.axialDist k hk) * ((T.content ⟨k + 1, hk⟩ : ℝ) * offAmp (T.axialDist k hk)) +
            1 / (T.axialDist k hk : ℝ) = T.content ⟨k + 1, hk⟩ := by
          have hsq := offAmp_sq (T.axialDist_ne_zero k hk)
          have hd_def : (T.axialDist k hk : ℝ) = (T.content ⟨k + 1, hk⟩ : ℝ) - (T.content ⟨k, hk'⟩ : ℝ) := by
            unfold SYT.axialDist; push_cast; rfl
          have hmul : offAmp (T.axialDist k hk) * ((T.content ⟨k + 1, hk⟩ : ℝ) * offAmp (T.axialDist k hk)) =
              (offAmp (T.axialDist k hk)) ^ 2 * (T.content ⟨k + 1, hk⟩ : ℝ) := by ring
          rw [hmul, hsq]
          field_simp [hd0]
          rw [hd_def]; ring
        have hC : (((1 : ℝ) / (T.axialDist k hk : ℝ) * ((T.content ⟨k, hk'⟩ : ℝ) * (1 / (T.axialDist k hk : ℝ))) +
            offAmp (T.axialDist k hk) * ((T.content ⟨k + 1, hk⟩ : ℝ) * offAmp (T.axialDist k hk)) +
            1 / (T.axialDist k hk : ℝ) : ℝ) : ℂ) = ((T.content ⟨k + 1, hk⟩ : ℝ) : ℂ) := by exact_mod_cast hR
        simpa using hC
      · by_cases hUS : U = S
        · subst U
          rw [Matrix.diagonal_apply_ne (fun T : SYT μ => (T.content ⟨k + 1, hk⟩ : ℂ)) (Ne.symm hST),
            adjMat_apply_swap μ k hk T h, adjMat_apply_self, SYT.swapAdj_axialDist, hSc]
          have hR : (1 : ℝ) / (T.axialDist k hk : ℝ) * ((T.content ⟨k, hk'⟩ : ℝ) * offAmp (T.axialDist k hk)) +
              offAmp (T.axialDist k hk) * ((T.content ⟨k + 1, hk⟩ : ℝ) * (1 / ((-T.axialDist k hk : ℤ) : ℝ))) +
              offAmp (T.axialDist k hk) = 0 := by
            have hd_def : (T.axialDist k hk : ℝ) = (T.content ⟨k + 1, hk⟩ : ℝ) - (T.content ⟨k, hk'⟩ : ℝ) := by
              unfold SYT.axialDist; push_cast; rfl
            push_cast
            field_simp [hd0]
            rw [hd_def]; ring
          have hC : (((1 : ℝ) / (T.axialDist k hk : ℝ) * ((T.content ⟨k, hk'⟩ : ℝ) * offAmp (T.axialDist k hk)) +
              offAmp (T.axialDist k hk) * ((T.content ⟨k + 1, hk⟩ : ℝ) * (1 / ((-T.axialDist k hk : ℤ) : ℝ))) +
              offAmp (T.axialDist k hk) : ℝ) : ℂ) = 0 := by exact_mod_cast hR
          simpa using hC
        · have hnot1 : U.toEquiv ≠ (adjSwap k hk).trans T.toEquiv := fun he => hUS (SYT.ext he)
          have hnot2 : U.toEquiv ≠ (adjSwap k hk).trans S.toEquiv := fun he => by
            apply hUT; apply SYT.ext
            rw [he]; change ((adjSwap k hk).trans ((adjSwap k hk).trans T.toEquiv)) = T.toEquiv
            rw [← Equiv.trans_assoc]
            have h1 : (adjSwap k hk).trans (adjSwap k hk) = Equiv.refl _ := by ext x; simp [adjSwap]
            rw [h1, Equiv.refl_trans]
          rw [Matrix.diagonal_apply_ne (fun T : SYT μ => (T.content ⟨k + 1, hk⟩ : ℂ)) (Ne.symm hUT),
            adjMat_apply_other μ k hk T U hUT hnot1,
            adjMat_apply_other μ k hk S U hUS hnot2]
          simp
    · rw [dif_neg h, add_zero]
      have hne0 := T.axialDist_ne_zero k hk
      have h1 : T.axialDist k hk = 1 ∨ T.axialDist k hk = -1 := by
        rcases lt_or_gt_of_ne hne0 with hneg | hpos
        · rw [abs_of_neg hneg] at h; right; omega
        · rw [abs_of_pos hpos] at h; left; omega
      have hd_def : (T.axialDist k hk : ℝ) = (T.content ⟨k + 1, hk⟩ : ℝ) - (T.content ⟨k, hk'⟩ : ℝ) := by
        unfold SYT.axialDist; push_cast; rfl
      by_cases hUT : U = T
      · subst U
        rw [Matrix.diagonal_apply_eq, adjMat_apply_self]
        rcases h1 with h1 | h1
        · rw [h1] at hd_def ⊢
          have hr : (1 : ℝ) / 1 * ((T.content ⟨k, hk'⟩ : ℝ) * (1 / 1)) + 1 / 1 = T.content ⟨k + 1, hk⟩ := by
            norm_num at hd_def ⊢; linarith
          have hrC : (((1 : ℝ) / 1 * ((T.content ⟨k, hk'⟩ : ℝ) * (1 / 1)) + 1 / 1 : ℝ) : ℂ) =
              ((T.content ⟨k + 1, hk⟩ : ℝ) : ℂ) := by exact_mod_cast hr
          simpa using hrC
        · rw [h1] at hd_def ⊢
          have hr : (1 : ℝ) / (-1 : ℝ) * ((T.content ⟨k, hk'⟩ : ℝ) * (1 / (-1 : ℝ))) + 1 / (-1 : ℝ) =
              T.content ⟨k + 1, hk⟩ := by
            norm_num at hd_def ⊢; linarith
          have hrC : (((1 : ℝ) / (-1 : ℝ) * ((T.content ⟨k, hk'⟩ : ℝ) * (1 / (-1 : ℝ))) + 1 / (-1 : ℝ) : ℝ) : ℂ) =
              ((T.content ⟨k + 1, hk⟩ : ℝ) : ℂ) := by exact_mod_cast hr
          simpa using hrC
      · have hnot : U.toEquiv ≠ (adjSwap k hk).trans T.toEquiv := fun he =>
          h ((SYT.swapAdj_iff_equiv T U hk).mpr he).1
        rw [Matrix.diagonal_apply_ne (fun T : SYT μ => (T.content ⟨k + 1, hk⟩ : ℂ)) (Ne.symm hUT),
          adjMat_apply_other μ k hk T U hUT hnot]
        simp

/-- Total transposition sum `∑_{a < b} yMat μ (swap a b)` acts as scalar `contentSum μ • 1`. -/
theorem totalTransp_eq_contentSum (μ : YoungDiagram) :
    (∑ k : Fin μ.cells.card, jmMat μ k.val k.isLt) = (contentSum μ : ℂ) • (1 : Matrix (SYT μ) (SYT μ) ℂ) := by
  simp_rw [jmMat_eq_diagonal]
  ext T U
  have hsum : (∑ k : Fin μ.cells.card, Matrix.diagonal (fun T : SYT μ => (T.content ⟨k.val, k.isLt⟩ : ℂ))) T U =
      ∑ k : Fin μ.cells.card, Matrix.diagonal (fun T : SYT μ => (T.content ⟨k.val, k.isLt⟩ : ℂ)) T U := by
    simp [Matrix.sum_apply]
  rw [hsum, Matrix.smul_apply, smul_eq_mul]
  by_cases hTU : T = U
  · subst hTU
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_one]
    unfold contentSum
    rw [Int.cast_sum]
    have heq : ∑ k : Fin μ.cells.card, (T.content k : ℂ) =
        ∑ x : ↥μ.cells, (cellContent x.1 : ℂ) :=
      Fintype.sum_equiv T.toEquiv (fun k => (T.content k : ℂ)) (fun x => (cellContent x.1 : ℂ))
        fun k => rfl
    exact heq.trans (Finset.sum_attach μ.cells fun x => (cellContent x : ℂ))
  · simp [hTU]

/-! ## Distinct joint content vectors and bubble-sort connectedness of `SYT μ` -/

/-- Partial diagram formed by labels `< m` of `T : SYT μ`. -/
def SYT.prefixDiag {μ : YoungDiagram} (T : SYT μ) (m : ℕ) : YoungDiagram where
  cells := (Finset.univ.filter fun k : Fin μ.cells.card => k.val < m).image T.pos
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    obtain ⟨k, hkm, rfl⟩ := ha
    have hb_mem : b ∈ μ := μ.up_left_mem hba.1 hba.2 (T.pos_mem k)
    let j := T.toEquiv.symm ⟨b, (YoungDiagram.mem_cells _).mpr hb_mem⟩
    have hj_pos : T.pos j = b := by unfold SYT.pos; simp [j]
    have hjk : j ≤ k := T.mono_of_le (by rw [hj_pos]; exact hba.1) (by rw [hj_pos]; exact hba.2)
    exact ⟨j, lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hjk) hkm, hj_pos⟩

theorem SYT.mem_prefixDiag {μ : YoungDiagram} {T : SYT μ} {m : ℕ} {x : ℕ × ℕ} :
    x ∈ T.prefixDiag m ↔ ∃ k : Fin μ.cells.card, k.val < m ∧ T.pos k = x := by
  change x ∈ ((Finset.univ.filter fun k : Fin μ.cells.card => k.val < m).image T.pos) ↔ _
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

theorem SYT.prefixDiag_full {μ : YoungDiagram} (T : SYT μ) :
    T.prefixDiag μ.cells.card = μ := by
  ext x
  rw [YoungDiagram.mem_cells, SYT.mem_prefixDiag]
  constructor
  · rintro ⟨k, _, rfl⟩; exact T.pos_mem k
  · intro hx
    exact ⟨T.toEquiv.symm ⟨x, (YoungDiagram.mem_cells _).mpr hx⟩,
      (T.toEquiv.symm ⟨x, (YoungDiagram.mem_cells _).mpr hx⟩).isLt, by unfold SYT.pos; simp⟩

theorem SYT.pos_isAddable_prefixDiag {μ : YoungDiagram} (T : SYT μ) (k : Fin μ.cells.card) :
    IsAddable (T.prefixDiag k.val) (T.pos k) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [SYT.mem_prefixDiag]
    rintro ⟨j, hjk, hpos⟩
    have := congrArg Fin.val (T.pos_injective hpos); omega
  · rcases Nat.eq_zero_or_pos (T.pos k).1 with h0 | hpos
    · exact Or.inl h0
    · right
      rw [SYT.mem_prefixDiag]
      have hup : ((T.pos k).1 - 1, (T.pos k).2) ∈ μ :=
        μ.up_left_mem (Nat.sub_le _ _) le_rfl (T.pos_mem k)
      let j := T.toEquiv.symm ⟨((T.pos k).1 - 1, (T.pos k).2), (YoungDiagram.mem_cells _).mpr hup⟩
      have hj : T.pos j = ((T.pos k).1 - 1, (T.pos k).2) := by dsimp only [j, SYT.pos]; simp
      have hjk : j < k := T.pos_col_mono (by rw [hj]) (by rw [hj]; dsimp; omega)
      exact ⟨j, Fin.lt_def.mp hjk, hj⟩
  · rcases Nat.eq_zero_or_pos (T.pos k).2 with h0 | hpos
    · exact Or.inl h0
    · right
      rw [SYT.mem_prefixDiag]
      have hleft : ((T.pos k).1, (T.pos k).2 - 1) ∈ μ :=
        μ.up_left_mem le_rfl (Nat.sub_le _ _) (T.pos_mem k)
      let j := T.toEquiv.symm ⟨((T.pos k).1, (T.pos k).2 - 1), (YoungDiagram.mem_cells _).mpr hleft⟩
      have hj : T.pos j = ((T.pos k).1, (T.pos k).2 - 1) := by dsimp only [j, SYT.pos]; simp
      have hjk : j < k := T.pos_row_mono (by rw [hj]) (by rw [hj]; dsimp; omega)
      exact ⟨j, Fin.lt_def.mp hjk, hj⟩

/-- **Injectivity of joint Jucys-Murphy content vectors** across ALL diagrams of size `N`:
if two tableaux `T₁ : SYT μ₁` and `T₂ : SYT μ₂` (`|μ₁| = |μ₂| = N`) have identical content
sequences, then `μ₁ = μ₂` and `T₁.pos = T₂.pos`! -/
theorem content_vector_injective {N : ℕ} {μ₁ μ₂ : YDiag N}
    (T₁ : SYT μ₁.1) (T₂ : SYT μ₂.1)
    (h : ∀ k : Fin N, T₁.content (finCongr μ₁.2.symm k) = T₂.content (finCongr μ₂.2.symm k)) :
    μ₁ = μ₂ ∧ ∀ k : Fin N, T₁.pos (finCongr μ₁.2.symm k) = T₂.pos (finCongr μ₂.2.symm k) := by
  have hstep : ∀ m ≤ N,
      T₁.prefixDiag m = T₂.prefixDiag m ∧
      ∀ k : Fin N, k.val < m → T₁.pos (finCongr μ₁.2.symm k) = T₂.pos (finCongr μ₂.2.symm k) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨YoungDiagram.ext ?_, fun k hk => by omega⟩
      ext x
      simp [SYT.prefixDiag]
    | succ m ih =>
      obtain ⟨hpref, hpos⟩ := ih (by omega)
      let km : Fin N := ⟨m, hm⟩
      let k1 : Fin μ₁.1.cells.card := finCongr μ₁.2.symm km
      let k2 : Fin μ₂.1.cells.card := finCongr μ₂.2.symm km
      have ha1 : IsAddable (T₁.prefixDiag m) (T₁.pos k1) := T₁.pos_isAddable_prefixDiag k1
      have ha2 : IsAddable (T₁.prefixDiag m) (T₂.pos k2) := by
        rw [hpref]; exact T₂.pos_isAddable_prefixDiag k2
      have hpeq : T₁.pos k1 = T₂.pos k2 := addable_content_inj ha1 ha2 (h km)
      refine ⟨YoungDiagram.ext ?_, fun k hk => ?_⟩
      · ext x
        rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, SYT.mem_prefixDiag, SYT.mem_prefixDiag]
        constructor
        · rintro ⟨j, hjm, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hjm with hlt | heq
          · have h1 : T₁.pos j ∈ T₁.prefixDiag m := SYT.mem_prefixDiag.mpr ⟨j, hlt, rfl⟩
            rw [hpref, SYT.mem_prefixDiag] at h1
            obtain ⟨j', hj'm, hj'p⟩ := h1
            exact ⟨j', by omega, hj'p⟩
          · have hj1 : j = k1 := Fin.ext heq
            exact ⟨k2, by simp [k2, km], by rw [hj1, hpeq]⟩
        · rintro ⟨j, hjm, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hjm with hlt | heq
          · have h1 : T₂.pos j ∈ T₂.prefixDiag m := SYT.mem_prefixDiag.mpr ⟨j, hlt, rfl⟩
            rw [← hpref, SYT.mem_prefixDiag] at h1
            obtain ⟨j', hj'm, hj'p⟩ := h1
            exact ⟨j', by omega, hj'p⟩
          · have hj2 : j = k2 := Fin.ext heq
            exact ⟨k1, by simp [k1, km], by rw [hj2, ← hpeq]⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · exact hpos k hlt
        · have hkm : k = km := Fin.ext heq
          rw [hkm]; exact hpeq
  obtain ⟨hpref, hpos⟩ := hstep N le_rfl
  refine ⟨Subtype.ext ?_, fun k => hpos k k.isLt⟩
  rw [← T₁.prefixDiag_full, ← T₂.prefixDiag_full, μ₁.2, μ₂.2]
  exact hpref

/-- Row-major lexicographic order on `ℕ × ℕ`. -/
def lexLe (a b : ℕ × ℕ) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

instance : IsTrans (ℕ × ℕ) lexLe :=
  ⟨fun _ _ _ h1 h2 => by unfold lexLe at *; omega⟩

instance : Std.Antisymm lexLe :=
  ⟨fun _ _ h1 h2 => by unfold lexLe at *; exact Prod.ext (by omega) (by omega)⟩

instance : Std.Total lexLe :=
  ⟨fun _ _ => by unfold lexLe; omega⟩

/-- Row-major Standard Young Tableau of shape `μ`: cells sorted lexicographically by `(row, col)`. -/
def rowMajorSYT (μ : YoungDiagram) : SYT μ := by
  let L := μ.cells.sort lexLe
  have hlen : L.length = μ.cells.card := Finset.length_sort lexLe
  have hnodup : L.Nodup := Finset.sort_nodup μ.cells lexLe
  have hmem : ∀ x, x ∈ L ↔ x ∈ μ.cells := fun x => Finset.mem_sort lexLe
  have hpair : L.Pairwise lexLe := Finset.pairwise_sort μ.cells lexLe
  let e : Fin μ.cells.card ≃ ↥μ.cells :=
    Equiv.ofBijective
      (fun k => ⟨L[k.val]'(by omega), (hmem _).mp (List.getElem_mem _)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
        intro a b hab
        have h1 : L[a.val]'(by omega) = L[b.val]'(by omega) := congrArg Subtype.val hab
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h1),
        by simp⟩)
  have hmono : ∀ a b : Fin μ.cells.card, a < b →
      (e a).1.1 < (e b).1.1 ∨ ((e a).1.1 = (e b).1.1 ∧ (e a).1.2 < (e b).1.2) := by
    intro a b hab
    have hlt := List.pairwise_iff_getElem.mp hpair a.val b.val (by omega) (by omega) (Fin.lt_def.mp hab)
    have hne : L[a.val]'(by omega) ≠ L[b.val]'(by omega) :=
      fun h => (ne_of_lt (Fin.lt_def.mp hab)) ((List.Nodup.getElem_inj_iff hnodup).mp h)
    rcases hlt with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · right
      refine ⟨h1, lt_of_le_of_ne h2 fun hc => hne (Prod.ext h1 hc)⟩
  exact
    { toEquiv := e
      row_mono := fun hr hc => by
        by_contra hnot
        rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hba
        · exact lt_irrefl _ hc
        · rcases hmono _ _ hba with h1 | ⟨_, h2⟩ <;> omega
      col_mono := fun hc hr => by
        by_contra hnot
        rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hba
        · exact lt_irrefl _ hr
        · rcases hmono _ _ hba with h1 | ⟨h1, _⟩ <;> omega }

/-- Lexicographic strict comparison on `ℕ × ℕ`. -/
def lexLt (a b : ℕ × ℕ) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- Lexicographic inversion count of `T : SYT μ`. -/
def lexInv {μ : YoungDiagram} (T : SYT μ) : ℕ :=
  (Finset.univ.filter fun p : Fin μ.cells.card × Fin μ.cells.card =>
    p.1 < p.2 ∧ lexLt (T.pos p.2) (T.pos p.1)).card

theorem eq_rowMajor_of_lexInv_zero {μ : YoungDiagram} {T : SYT μ} (h0 : lexInv T = 0) :
    T = rowMajorSYT μ := by
  have hinc : ∀ a b : Fin μ.cells.card, a < b → lexLt (T.pos a) (T.pos b) := by
    intro a b hab
    have hnot : ¬ lexLt (T.pos b) (T.pos a) := by
      intro hlt
      have hpos : 0 < lexInv T :=
        Finset.card_pos.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hlt⟩⟩
      omega
    have hne : T.pos a ≠ T.pos b := fun h => ne_of_lt hab (T.pos_injective h)
    unfold lexLt at hnot ⊢
    rcases lt_trichotomy (T.pos a).1 (T.pos b).1 with h1 | h1 | h1
    · exact Or.inl h1
    · right
      refine ⟨h1, ?_⟩
      rcases lt_trichotomy (T.pos a).2 (T.pos b).2 with h2 | h2 | h2
      · exact h2
      · exact absurd (Prod.ext h1 h2) hne
      · exact absurd (Or.inr ⟨h1.symm, h2⟩) hnot
    · exact absurd (Or.inl h1) hnot
  -- Two lex-increasing bijections `Fin N ≃ μ.cells` must be equal!
  have hincR : ∀ a b : Fin μ.cells.card, a < b → lexLt ((rowMajorSYT μ).pos a) ((rowMajorSYT μ).pos b) := by
    intro a b hab
    by_contra hnot
    have hne : (rowMajorSYT μ).pos a ≠ (rowMajorSYT μ).pos b :=
      fun h => ne_of_lt hab ((rowMajorSYT μ).pos_injective h)
    unfold rowMajorSYT SYT.pos at hnot hne
    dsimp only at hnot hne
    have hpair := Finset.pairwise_sort μ.cells lexLe
    have hlt := List.pairwise_iff_getElem.mp hpair a.val b.val
      (by rw [Finset.length_sort]; exact a.isLt) (by rw [Finset.length_sort]; exact b.isLt)
      (Fin.lt_def.mp hab)
    apply hnot
    rcases hlt with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, lt_of_le_of_ne h2 fun hc => hne (Prod.ext h1 hc)⟩
  -- Compare `T.pos k` and `(rowMajorSYT μ).pos k` by strong induction on `k`!
  apply SYT.ext
  apply Equiv.ext
  intro k
  have hpos_eq : ∀ n (hn : n < μ.cells.card), T.pos ⟨n, hn⟩ = (rowMajorSYT μ).pos ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      let a : Fin μ.cells.card := ⟨n, hn⟩
      by_contra hne
      let b1 := (rowMajorSYT μ).toEquiv.symm (T.toEquiv a)
      let b2 := T.toEquiv.symm ((rowMajorSYT μ).toEquiv a)
      have hb1_ge : n < b1.val := by
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
        · exact hne (by
            have hba : b1 = a := Fin.ext heq
            have := congrArg (fun x => (rowMajorSYT μ).pos x) hba
            simpa [b1, SYT.pos] using this)
        · have hprev := ih b1.val hlt b1.isLt
          have heq' : T.pos ⟨b1.val, b1.isLt⟩ = T.pos a := by
            rw [hprev]; unfold SYT.pos; simp [b1]
          have := congrArg Fin.val (T.pos_injective heq'); dsimp [a] at this; omega
      have hb2_ge : n < b2.val := by
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
        · exact hne (by
            have hba : b2 = a := Fin.ext heq
            have := congrArg (fun x => T.pos x) hba
            simpa [b2, SYT.pos] using this.symm)
        · have hprev := ih b2.val hlt b2.isLt
          have heq' : (rowMajorSYT μ).pos ⟨b2.val, b2.isLt⟩ = (rowMajorSYT μ).pos a := by
            rw [← hprev]; unfold SYT.pos; simp [b2]
          have := congrArg Fin.val ((rowMajorSYT μ).pos_injective heq'); dsimp [a] at this; omega
      have hlt1 : lexLt ((rowMajorSYT μ).pos a) (T.pos a) := by
        have := hincR a b1 hb1_ge
        simpa [b1, SYT.pos] using this
      have hlt2 : lexLt (T.pos a) ((rowMajorSYT μ).pos a) := by
        have := hinc a b2 hb2_ge
        simpa [b2, SYT.pos] using this
      unfold lexLt at hlt1 hlt2; omega
  exact Subtype.ext (hpos_eq k.val k.isLt)

/-- **Bubble-sort step**: every `T ≠ rowMajorSYT μ` admits an adjacent swap `s_i` with
`2 ≤ |T.axialDist i|` that strictly decreases `lexInv`. -/
theorem exists_swap_dec_lexInv {μ : YoungDiagram} {T : SYT μ} (hne : T ≠ rowMajorSYT μ) :
    ∃ (i : ℕ) (hi : i + 1 < μ.cells.card) (hge : 2 ≤ |T.axialDist i hi|),
      lexInv (T.swapAdj i hi hge) < lexInv T := by
  have hpos : 0 < lexInv T := by
    by_contra h0
    exact hne (eq_rowMajor_of_lexInv_zero (by omega))
  -- There must exist an adjacent `i` with `lexLt (T.pos (i+1)) (T.pos i)`.
  have hex : ∃ (i : ℕ) (hi : i + 1 < μ.cells.card), lexLt (T.pos ⟨i + 1, hi⟩) (T.pos ⟨i, by omega⟩) := by
    by_contra hall
    push Not at hall
    -- Then `T.pos` is lex-increasing at every adjacent step, hence globally!
    have hstep : ∀ (i : ℕ) (hi : i + 1 < μ.cells.card),
        lexLt (T.pos ⟨i, by omega⟩) (T.pos ⟨i + 1, hi⟩) := by
      intro i hi
      have hnot := hall i hi
      have hne' : T.pos ⟨i, by omega⟩ ≠ T.pos ⟨i + 1, hi⟩ := fun h => by
        have := congrArg Fin.val (T.pos_injective h); dsimp at this; omega
      unfold lexLt at hnot ⊢
      rcases lt_trichotomy (T.pos ⟨i, by omega⟩).1 (T.pos ⟨i + 1, hi⟩).1 with h | h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, lt_of_le_of_ne (by omega) fun hc => hne' (Prod.ext h hc)⟩
      · exact absurd (Or.inl h) hnot
    have htrans : ∀ a b c : ℕ × ℕ, lexLt a b → lexLt b c → lexLt a c := by
      intro a b c hab hbc; unfold lexLt at *; omega
    have hinc : ∀ a b : Fin μ.cells.card, a < b → lexLt (T.pos a) (T.pos b) := by
      intro a b hab
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hab)
      induction d generalizing b with
      | zero =>
        have hbe : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by omega)
        rw [hbe]; exact hstep a.val (by omega)
      | succ d ih =>
        let mid : Fin μ.cells.card := ⟨a.val + d + 1, by omega⟩
        have h1 := ih mid (by rw [Fin.lt_def]; dsimp [mid]; omega) (by dsimp [mid])
        have h2 : lexLt (T.pos mid) (T.pos b) := by
          have hbe : b = ⟨mid.val + 1, by dsimp [mid]; omega⟩ := Fin.ext (by dsimp [mid]; omega)
          rw [hbe]; exact hstep mid.val (by dsimp [mid]; omega)
        exact htrans _ _ _ h1 h2
    obtain ⟨⟨a, b⟩, hmem⟩ := Finset.card_pos.mp hpos
    obtain ⟨hab, hba⟩ := (Finset.mem_filter.mp hmem).2
    dsimp only at hab hba
    have h1 := hinc a b hab
    unfold lexLt at h1 hba; omega
  obtain ⟨i, hi, hlt⟩ := hex
  -- Show `2 ≤ |T.axialDist i hi|`: since `T.pos (i+1) <_{lex} T.pos i`, we must have `r_{i+1} < r_i` and `c_{i+1} > c_i`!
  have hge : 2 ≤ |T.axialDist i hi| := by
    have hrow_lt : (T.pos ⟨i + 1, hi⟩).1 < (T.pos ⟨i, by omega⟩).1 := by
      rcases hlt with h1 | ⟨h1, h2⟩
      · exact h1
      · have := T.pos_row_mono h1 h2; have := Fin.lt_def.mp this; dsimp at this; omega
    have hcol_gt : (T.pos ⟨i, by omega⟩).2 < (T.pos ⟨i + 1, hi⟩).2 := by
      by_contra hle
      have := T.mono_of_le (le_of_lt hrow_lt) (not_lt.mp hle)
      have := Fin.le_iff_val_le_val.mp this; dsimp at this; omega
    unfold SYT.axialDist SYT.content cellContent
    rw [abs_of_pos (by omega)]
    omega
  refine ⟨i, hi, hge, ?_⟩
  -- Map inversions of `T.swapAdj i hi hge` injectively into inversions of `T`, missing `(i, i+1)`!
  let s := adjSwap i hi
  let invSet (S : SYT μ) := Finset.univ.filter fun p : Fin μ.cells.card × Fin μ.cells.card =>
    p.1 < p.2 ∧ lexLt (S.pos p.2) (S.pos p.1)
  have hmiss : (⟨i, by omega⟩, ⟨i + 1, hi⟩) ∈ invSet T :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.lt_def], hlt⟩
  have hcard : (invSet (T.swapAdj i hi hge)).card ≤ ((invSet T).erase (⟨i, by omega⟩, ⟨i + 1, hi⟩)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (s p.1, s p.2)) ?_ ?_
    · intro ⟨a, b⟩ hab
      obtain ⟨hplt, hlex⟩ := (Finset.mem_filter.mp hab).2
      rw [SYT.swapAdj_pos, SYT.swapAdj_pos] at hlex
      have hne_pair : ¬ (a = ⟨i, by omega⟩ ∧ b = ⟨i + 1, hi⟩) := by
        rintro ⟨ha, hb⟩
        rw [ha, hb] at hlex
        simp only [s, adjSwap, swap_apply_left, swap_apply_right] at hlex
        unfold lexLt at hlt hlex; omega
      have hsp_lt : s a < s b := by
        by_contra hnot
        have hba : s b ≤ s a := not_lt.mp hnot
        rcases eq_or_lt_of_le hba with heq | hblt
        · exact ne_of_lt hplt (s.injective heq.symm)
        · have hrev := SYT.adjSwap_rev_unique hi hblt (by
            have hss : ∀ x, adjSwap i hi (s x) = x := fun x => by simp [s, adjSwap]
            simpa [hss] using hplt)
          have ha : a = ⟨i, by omega⟩ := by
            have := hrev.1; simp [s, adjSwap] at this; exact this
          have hb : b = ⟨i + 1, hi⟩ := by
            have := hrev.2; simp [s, adjSwap] at this; exact this
          exact hne_pair ⟨ha, hb⟩
      have hne_img : (s a, s b) ≠ (⟨i, by omega⟩, ⟨i + 1, hi⟩) := by
        rintro heq
        have h1 : s a = ⟨i, by omega⟩ := congrArg Prod.fst heq
        have h2 : s b = ⟨i + 1, hi⟩ := congrArg Prod.snd heq
        have ha : a = ⟨i + 1, hi⟩ := s.injective (by rw [h1]; simp [s, adjSwap])
        have hb : b = ⟨i, by omega⟩ := s.injective (by rw [h2]; simp [s, adjSwap])
        have := Fin.lt_def.mp hplt; rw [ha, hb] at this; dsimp at this; omega
      exact Finset.mem_erase.mpr ⟨hne_img, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp_lt, hlex⟩⟩
    · intro p _ q _ heq
      exact Prod.ext (s.injective (congrArg Prod.fst heq)) (s.injective (congrArg Prod.snd heq))
  change (invSet (T.swapAdj i hi hge)).card < (invSet T).card
  have := Finset.card_erase_lt_of_mem hmiss
  omega

end YoungOrth
end SecantCubic
