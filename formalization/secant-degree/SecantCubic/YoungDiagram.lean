import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Young Diagrams, Strips, Corners, and Content Identities

Basic combinatorial infrastructure on Mathlib's `YoungDiagram` for Young's orthogonal form
and the signed model of Sections 3-8:
- Diagrams of fixed size `YDiag N` with `Fintype` instance
- Cell content `c(r, c) = c - r`, total content sum, squared content sum
- Horizontal and vertical strips, column-length characterization
- First-column peeling (`peelCol`) and first-row peeling (`peelRow`) with exact shifted
  content identities
- Addable and removable corners, distinctness of addable contents, the exact identity
  `addable.card = removable.card + 1`, and the diamond lemma in Young's lattice
- Vertical and horizontal Pieri content inequalities
-/

noncomputable section

namespace SecantCubic

open Finset
open scoped Classical

namespace YD

/-- Diagrams of exact size `N`. -/
abbrev YDiag (N : ℕ) := { μ : YoungDiagram // μ.cells.card = N }

/-- Content of a box `(r, c)`: column minus row. -/
def cellContent (x : ℕ × ℕ) : ℤ := (x.2 : ℤ) - (x.1 : ℤ)

/-- Height (number of nonempty rows, i.e., first column length). -/
def height (μ : YoungDiagram) : ℕ := μ.colLen 0

/-- Width (number of nonempty columns, i.e., first row length). -/
def width (μ : YoungDiagram) : ℕ := μ.rowLen 0

/-- Sum of contents of all boxes in `μ`. -/
def contentSum (μ : YoungDiagram) : ℤ := ∑ x ∈ μ.cells, cellContent x

/-- Sum of squared contents of all boxes in `μ`. -/
def contentSqSum (μ : YoungDiagram) : ℤ := ∑ x ∈ μ.cells, (cellContent x) ^ 2

theorem cellContent_swap (x : ℕ × ℕ) : cellContent x.swap = -cellContent x := by
  simp [cellContent]

theorem height_transpose (μ : YoungDiagram) : height μ.transpose = width μ :=
  μ.colLen_transpose 0

theorem width_transpose (μ : YoungDiagram) : width μ.transpose = height μ :=
  μ.rowLen_transpose 0

theorem cells_card_transpose (μ : YoungDiagram) : μ.transpose.cells.card = μ.cells.card := by
  refine Finset.card_bij (fun x _ => x.swap) ?_ ?_ ?_
  · intro x hx; exact (YoungDiagram.mem_transpose.mp hx)
  · intro x _ y _ h; exact Prod.swap_injective h
  · intro y hy; exact ⟨y.swap, YoungDiagram.mem_transpose.mpr (by simpa using hy), Prod.swap_swap y⟩

theorem contentSum_transpose (μ : YoungDiagram) : contentSum μ.transpose = -contentSum μ := by
  unfold contentSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun x _ => x.swap) ?_ ?_ ?_ ?_
  · intro x hx; exact YoungDiagram.mem_transpose.mp hx
  · intro x _ y _ h; exact Prod.swap_injective h
  · intro y hy; exact ⟨y.swap, YoungDiagram.mem_transpose.mpr (by simpa using hy), Prod.swap_swap y⟩
  · intro x _; simp [cellContent]

theorem contentSqSum_transpose (μ : YoungDiagram) : contentSqSum μ.transpose = contentSqSum μ := by
  unfold contentSqSum
  refine Finset.sum_bij (fun x _ => x.swap) ?_ ?_ ?_ ?_
  · intro x hx; exact YoungDiagram.mem_transpose.mp hx
  · intro x _ y _ h; exact Prod.swap_injective h
  · intro y hy; exact ⟨y.swap, YoungDiagram.mem_transpose.mpr (by simpa using hy), Prod.swap_swap y⟩
  · intro x _; simp [cellContent]; ring

theorem height_le_card (μ : YoungDiagram) : height μ ≤ μ.cells.card := by
  rw [height, μ.colLen_eq_card]
  exact Finset.card_le_card fun x hx => (YoungDiagram.mem_col_iff.mp hx).1

theorem width_le_card (μ : YoungDiagram) : width μ ≤ μ.cells.card := by
  rw [width, μ.rowLen_eq_card]
  exact Finset.card_le_card fun x hx => (YoungDiagram.mem_row_iff.mp hx).1

theorem mem_row_lt_card {μ : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ μ) : x.1 < μ.cells.card :=
  lt_of_lt_of_le (μ.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le x.2) hx)) (height_le_card μ)

theorem mem_col_lt_card {μ : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ μ) : x.2 < μ.cells.card :=
  lt_of_lt_of_le (μ.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le x.1) le_rfl hx)) (width_le_card μ)

theorem cells_subset_square (μ : YoungDiagram) :
    μ.cells ⊆ Finset.range μ.cells.card ×ˢ Finset.range μ.cells.card := fun x hx =>
  Finset.mem_product.mpr ⟨Finset.mem_range.mpr (mem_row_lt_card hx),
    Finset.mem_range.mpr (mem_col_lt_card hx)⟩

/-- `YDiag N` is finite (hence carries a `Fintype` instance). -/
instance fintypeYDiag (N : ℕ) : Fintype (YDiag N) := by
  let f : YDiag N → Finset (ℕ × ℕ) := fun μ => μ.1.cells
  have hinj : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (YoungDiagram.ext hab)
  have hsub : Set.range f ⊆ (Finset.powerset (Finset.range N ×ˢ Finset.range N) : Set (Finset (ℕ × ℕ))) := by
    rintro _ ⟨μ, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_powerset]
    simpa [μ.2] using cells_subset_square μ.1
  have hfin : Finite (YDiag N) :=
    @Finite.of_injective_finite_range _ _ f hinj
      (Set.Finite.subset (Finset.finite_toSet _) hsub)
  exact Fintype.ofFinite (YDiag N)

theorem cellContent_abs_le {μ : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ μ) :
    |cellContent x| ≤ max (height μ : ℤ) (width μ : ℤ) := by
  have hr : x.1 < height μ :=
    μ.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le x.2) hx)
  have hc : x.2 < width μ :=
    μ.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le x.1) le_rfl hx)
  unfold cellContent
  rw [abs_le]
  constructor <;> omega

theorem cells_card_eq_sum_colLen (μ : YoungDiagram) {M : ℕ} (hM : width μ ≤ M) :
    μ.cells.card = ∑ j ∈ Finset.range M, μ.colLen j := by
  have hpart : μ.cells = (Finset.range M).biUnion (fun j => μ.col j) := by
    ext ⟨r, c⟩
    simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range, YoungDiagram.mem_col_iff]
    constructor
    · intro h
      have hc : c < width μ := μ.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le r) le_rfl h)
      exact ⟨c, lt_of_lt_of_le hc hM, h, rfl⟩
    · rintro ⟨_, _, h, _⟩; exact h
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => (μ.colLen_eq_card).symm
  · intro i _ j _ hij
    change Disjoint (μ.col i) (μ.col j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact hij ((YoungDiagram.mem_col_iff.mp hxi).2.symm.trans (YoungDiagram.mem_col_iff.mp hxj).2)

theorem cells_card_eq_sum_rowLen (μ : YoungDiagram) {M : ℕ} (hM : height μ ≤ M) :
    μ.cells.card = ∑ i ∈ Finset.range M, μ.rowLen i := by
  simpa [cells_card_transpose, width_transpose, YoungDiagram.colLen_transpose] using
    cells_card_eq_sum_colLen μ.transpose (by simpa [width_transpose] using hM)

/-! ## Horizontal and vertical strips -/

/-- `μ / ν` is a horizontal strip: `ν ≤ μ` and at most one box per column. -/
def IsHorizStrip (ν μ : YoungDiagram) : Prop :=
  ν ≤ μ ∧ ∀ x ∈ μ.cells \ ν.cells, ∀ y ∈ μ.cells \ ν.cells, x.2 = y.2 → x = y

/-- `μ / ν` is a vertical strip: `ν ≤ μ` and at most one box per row. -/
def IsVertStrip (ν μ : YoungDiagram) : Prop :=
  ν ≤ μ ∧ ∀ x ∈ μ.cells \ ν.cells, ∀ y ∈ μ.cells \ ν.cells, x.1 = y.1 → x = y

theorem isVertStrip_iff_transpose {ν μ : YoungDiagram} :
    IsVertStrip ν μ ↔ IsHorizStrip ν.transpose μ.transpose := by
  constructor
  · rintro ⟨hle, hrow⟩
    refine ⟨YoungDiagram.transpose_mono hle, fun x hx y hy hcol => ?_⟩
    have hx' : x.swap ∈ μ.cells \ ν.cells := by
      simp only [Finset.mem_sdiff, YoungDiagram.mem_cells] at hx ⊢
      exact ⟨YoungDiagram.mem_transpose.mp hx.1, fun h => hx.2 (YoungDiagram.mem_transpose.mpr h)⟩
    have hy' : y.swap ∈ μ.cells \ ν.cells := by
      simp only [Finset.mem_sdiff, YoungDiagram.mem_cells] at hy ⊢
      exact ⟨YoungDiagram.mem_transpose.mp hy.1, fun h => hy.2 (YoungDiagram.mem_transpose.mpr h)⟩
    exact Prod.swap_injective (hrow x.swap hx' y.swap hy' hcol)
  · rintro ⟨hle, hcol⟩
    refine ⟨YoungDiagram.transpose_le_iff.mp hle, fun x hx y hy hrow => ?_⟩
    have hx' : x.swap ∈ μ.transpose.cells \ ν.transpose.cells := by
      simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_swap] at hx ⊢
      exact hx
    have hy' : y.swap ∈ μ.transpose.cells \ ν.transpose.cells := by
      simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_swap] at hy ⊢
      exact hy
    exact Prod.swap_injective (hcol x.swap hx' y.swap hy' hrow)

theorem isHorizStrip_iff_colLen {ν μ : YoungDiagram} :
    IsHorizStrip ν μ ↔ ∀ j, ν.colLen j ≤ μ.colLen j ∧ μ.colLen j ≤ ν.colLen j + 1 := by
  constructor
  · rintro ⟨hle, hstrip⟩ j
    have h1 : ν.colLen j ≤ μ.colLen j := by
      by_contra hlt
      push Not at hlt
      have hm : (μ.colLen j, j) ∈ ν := ν.mem_iff_lt_colLen.mpr hlt
      have h2 : (μ.colLen j, j) ∈ μ := hle hm
      exact lt_irrefl _ (μ.mem_iff_lt_colLen.mp h2)
    refine ⟨h1, ?_⟩
    by_contra hgt
    push Not at hgt
    have ha : (ν.colLen j, j) ∈ μ.cells \ ν.cells := by
      simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen]
      omega
    have hb : (ν.colLen j + 1, j) ∈ μ.cells \ ν.cells := by
      simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen]
      omega
    have heq := hstrip _ ha _ hb rfl
    simp at heq
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← YoungDiagram.cells_subset_iff]
      intro ⟨r, c⟩ hr
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen] at hr ⊢
      exact lt_of_lt_of_le hr (h c).1
    · intro ⟨r₁, c₁⟩ h₁ ⟨r₂, c₂⟩ h₂ hceq
      dsimp only at hceq
      subst hceq
      simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen] at h₁ h₂
      have hle := (h c₁).2
      have hr1 : r₁ = ν.colLen c₁ := by omega
      have hr2 : r₂ = ν.colLen c₁ := by omega
      exact Prod.ext (hr1.trans hr2.symm) rfl

theorem isVertStrip_iff_rowLen {ν μ : YoungDiagram} :
    IsVertStrip ν μ ↔ ∀ i, ν.rowLen i ≤ μ.rowLen i ∧ μ.rowLen i ≤ ν.rowLen i + 1 := by
  rw [isVertStrip_iff_transpose, isHorizStrip_iff_colLen]
  simp only [YoungDiagram.colLen_transpose]

/-! ## First-column and first-row peeling -/

/-- Delete column 0 of `μ` and shift remaining boxes left by 1. -/
def peelCol (μ : YoungDiagram) : YoungDiagram where
  cells := (μ.cells.filter fun x => 0 < x.2).image fun x => (x.1, x.2 - 1)
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, YoungDiagram.mem_cells] at ha ⊢
    obtain ⟨⟨r, c⟩, ⟨hmem, hc⟩, rfl⟩ := ha
    have h1 : b.1 ≤ r := hba.1
    have h2 : b.2 ≤ c - 1 := hba.2
    refine ⟨(b.1, b.2 + 1), ⟨?_, by omega⟩, by simp⟩
    exact μ.up_left_mem h1 (by omega) hmem

theorem mem_peelCol {μ : YoungDiagram} {x : ℕ × ℕ} :
    x ∈ peelCol μ ↔ (x.1, x.2 + 1) ∈ μ := by
  change x ∈ (μ.cells.filter fun y => 0 < y.2).image (fun y => (y.1, y.2 - 1)) ↔ _
  simp only [Finset.mem_image, Finset.mem_filter, YoungDiagram.mem_cells]
  constructor
  · rintro ⟨⟨r, c⟩, ⟨hmem, hc⟩, heq⟩
    have h1 : r = x.1 := congrArg Prod.fst heq
    have h2 : c - 1 = x.2 := congrArg Prod.snd heq
    have hc' : c = x.2 + 1 := by omega
    subst h1; subst hc'; exact hmem
  · intro hmem
    exact ⟨(x.1, x.2 + 1), ⟨hmem, by omega⟩, by simp⟩

theorem peelCol_le (μ : YoungDiagram) : peelCol μ ≤ μ := by
  intro x hx
  exact μ.up_left_mem le_rfl (Nat.le_succ x.2) (mem_peelCol.mp hx)

theorem peelCol_colLen (μ : YoungDiagram) (j : ℕ) : (peelCol μ).colLen j = μ.colLen (j + 1) := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have h1 : (μ.colLen (j + 1), j) ∈ peelCol μ := (peelCol μ).mem_iff_lt_colLen.mpr hgt
    exact lt_irrefl _ (μ.mem_iff_lt_colLen.mp (mem_peelCol.mp h1))
  · by_contra hgt
    push Not at hgt
    have h1 : ((peelCol μ).colLen j, j + 1) ∈ μ := μ.mem_iff_lt_colLen.mpr hgt
    exact lt_irrefl _ ((peelCol μ).mem_iff_lt_colLen.mp (mem_peelCol.mpr h1))

theorem peelCol_rowLen (μ : YoungDiagram) (i : ℕ) : (peelCol μ).rowLen i = μ.rowLen i - 1 := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have h1 : (i, μ.rowLen i - 1) ∈ peelCol μ := (peelCol μ).mem_iff_lt_rowLen.mpr hgt
    have h2 : (i, μ.rowLen i - 1 + 1) ∈ μ := mem_peelCol.mp h1
    have h3 := μ.mem_iff_lt_rowLen.mp h2
    omega
  · by_contra hgt
    push Not at hgt
    have h1 : (i, (peelCol μ).rowLen i + 1) ∈ μ := μ.mem_iff_lt_rowLen.mpr (by omega)
    exact lt_irrefl _ ((peelCol μ).mem_iff_lt_rowLen.mp (mem_peelCol.mpr h1))

theorem peelCol_isVertStrip (μ : YoungDiagram) : IsVertStrip (peelCol μ) μ := by
  rw [isVertStrip_iff_rowLen]
  intro i
  rw [peelCol_rowLen]
  omega

theorem peelCol_card (μ : YoungDiagram) :
    (peelCol μ).cells.card + μ.colLen 0 = μ.cells.card := by
  have hdisj : Disjoint (μ.col 0) (μ.cells.filter fun x => 0 < x.2) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have hc0 := (YoungDiagram.mem_col_iff.mp h1).2
    have hcpos := (Finset.mem_filter.mp h2).2
    omega
  have hunion : μ.cells = μ.col 0 ∪ (μ.cells.filter fun x => 0 < x.2) := by
    ext x
    simp only [Finset.mem_union, YoungDiagram.mem_col_iff, Finset.mem_filter, YoungDiagram.mem_cells]
    constructor
    · intro h
      by_cases hc : x.2 = 0
      · exact Or.inl ⟨h, hc⟩
      · exact Or.inr ⟨h, by omega⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hcard_img : (peelCol μ).cells.card = (μ.cells.filter fun x => 0 < x.2).card := by
    refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have h1 : x.1 = y.1 := (Prod.mk.inj hxy).1
    have h2 : x.2 - 1 = y.2 - 1 := (Prod.mk.inj hxy).2
    exact Prod.ext h1 (by omega)
  rw [hcard_img, μ.colLen_eq_card, add_comm, ← Finset.card_union_of_disjoint hdisj, ← hunion]

private theorem sum_range_nat_eq_choose_two (n : ℕ) :
    ∑ i ∈ Finset.range n, i = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

theorem peelCol_contentSum (μ : YoungDiagram) :
    contentSum μ - contentSum (peelCol μ) =
      ((peelCol μ).cells.card : ℤ) - ((μ.colLen 0).choose 2 : ℤ) := by
  have hdisj : Disjoint (μ.col 0) (μ.cells.filter fun x => 0 < x.2) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have hc0 := (YoungDiagram.mem_col_iff.mp h1).2
    have hcpos := (Finset.mem_filter.mp h2).2
    omega
  have hunion : μ.cells = μ.col 0 ∪ (μ.cells.filter fun x => 0 < x.2) := by
    ext x
    simp only [Finset.mem_union, YoungDiagram.mem_col_iff, Finset.mem_filter, YoungDiagram.mem_cells]
    constructor
    · intro h
      by_cases hc : x.2 = 0
      · exact Or.inl ⟨h, hc⟩
      · exact Or.inr ⟨h, by omega⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hcol0 : ∑ x ∈ μ.col 0, cellContent x = -((μ.colLen 0).choose 2 : ℤ) := by
    rw [μ.col_eq_prod, Finset.sum_product]
    simp only [Finset.sum_singleton, cellContent, Nat.cast_zero, zero_sub, Finset.sum_neg_distrib]
    rw [← Nat.cast_sum, sum_range_nat_eq_choose_two]
  have hrest : ∑ x ∈ μ.cells.filter (fun x => 0 < x.2), cellContent x =
      contentSum (peelCol μ) + ((peelCol μ).cells.card : ℤ) := by
    unfold contentSum
    have hbij : ∑ x ∈ μ.cells.filter (fun x => 0 < x.2), cellContent x =
        ∑ y ∈ (peelCol μ).cells, (cellContent y + 1) := by
      refine Finset.sum_bij (fun x _ => (x.1, x.2 - 1)) ?_ ?_ ?_ ?_
      · intro x hx
        exact (YoungDiagram.mem_cells _).mpr (mem_peelCol.mpr (by
          have h := Finset.mem_filter.mp hx
          have : x.2 - 1 + 1 = x.2 := by omega
          simpa [this] using h.1))
      · intro x hx y hy hxy
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        have h1 : x.1 = y.1 := (Prod.mk.inj hxy).1
        have h2 : x.2 - 1 = y.2 - 1 := (Prod.mk.inj hxy).2
        exact Prod.ext h1 (by omega)
      · intro y hy
        exact ⟨(y.1, y.2 + 1), Finset.mem_filter.mpr
          ⟨mem_peelCol.mp ((YoungDiagram.mem_cells _).mp hy), by omega⟩, by simp⟩
      · intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        unfold cellContent
        dsimp only
        omega
    rw [hbij, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  conv_lhs => arg 1; unfold contentSum
  rw [hunion, Finset.sum_union hdisj, hcol0, hrest]
  ring

/-- Delete row 0 of `μ` and shift remaining boxes up by 1. -/
def peelRow (μ : YoungDiagram) : YoungDiagram := (peelCol μ.transpose).transpose

theorem mem_peelRow {μ : YoungDiagram} {x : ℕ × ℕ} :
    x ∈ peelRow μ ↔ (x.1 + 1, x.2) ∈ μ := by
  unfold peelRow
  rw [YoungDiagram.mem_transpose, mem_peelCol, YoungDiagram.mem_transpose]
  rfl

theorem peelRow_le (μ : YoungDiagram) : peelRow μ ≤ μ := by
  intro x hx
  exact μ.up_left_mem (Nat.le_succ x.1) le_rfl (mem_peelRow.mp hx)

theorem peelRow_rowLen (μ : YoungDiagram) (i : ℕ) : (peelRow μ).rowLen i = μ.rowLen (i + 1) := by
  unfold peelRow
  rw [YoungDiagram.rowLen_transpose, peelCol_colLen, YoungDiagram.colLen_transpose]

theorem peelRow_colLen (μ : YoungDiagram) (j : ℕ) : (peelRow μ).colLen j = μ.colLen j - 1 := by
  unfold peelRow
  rw [YoungDiagram.colLen_transpose, peelCol_rowLen, YoungDiagram.rowLen_transpose]

theorem peelRow_isHorizStrip (μ : YoungDiagram) : IsHorizStrip (peelRow μ) μ := by
  rw [isHorizStrip_iff_colLen]
  intro j
  rw [peelRow_colLen]
  omega

theorem peelRow_card (μ : YoungDiagram) :
    (peelRow μ).cells.card + μ.rowLen 0 = μ.cells.card := by
  unfold peelRow
  rw [cells_card_transpose, ← μ.colLen_transpose 0, peelCol_card, cells_card_transpose]

theorem peelRow_contentSum (μ : YoungDiagram) :
    contentSum μ - contentSum (peelRow μ) =
      ((μ.rowLen 0).choose 2 : ℤ) - ((peelRow μ).cells.card : ℤ) := by
  have h := peelCol_contentSum μ.transpose
  rw [contentSum_transpose] at h
  have hp : contentSum (peelRow μ) = -contentSum (peelCol μ.transpose) :=
    contentSum_transpose (peelCol μ.transpose)
  have hc : (peelRow μ).cells.card = (peelCol μ.transpose).cells.card :=
    cells_card_transpose (peelCol μ.transpose)
  rw [YoungDiagram.colLen_transpose] at h
  linarith

/-! ## Addable and removable corners, and Young's lattice diamond lemma -/

/-- A box `x ∈ μ` whose removal leaves a valid Young diagram. -/
def IsRemovable (μ : YoungDiagram) (x : ℕ × ℕ) : Prop :=
  x ∈ μ ∧ (x.1 + 1, x.2) ∉ μ ∧ (x.1, x.2 + 1) ∉ μ

/-- A box `x ∉ μ` whose addition gives a valid Young diagram. -/
def IsAddable (μ : YoungDiagram) (x : ℕ × ℕ) : Prop :=
  x ∉ μ ∧ (x.1 = 0 ∨ (x.1 - 1, x.2) ∈ μ) ∧ (x.2 = 0 ∨ (x.1, x.2 - 1) ∈ μ)

/-- Remove a removable box from `μ`. -/
def remCell (μ : YoungDiagram) (x : ℕ × ℕ) (hx : IsRemovable μ x) : YoungDiagram where
  cells := μ.cells.erase x
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.mem_coe, Finset.mem_erase, YoungDiagram.mem_cells] at ha ⊢
    refine ⟨?_, μ.up_left_mem hba.1 hba.2 ha.2⟩
    rintro rfl
    rcases eq_or_lt_of_le hba.1 with h1 | h1
    · rcases eq_or_lt_of_le hba.2 with h2 | h2
      · exact ha.1 (Prod.ext h1.symm h2.symm)
      · exact hx.2.2 (μ.up_left_mem (le_of_eq h1) h2 ha.2)
    · exact hx.2.1 (μ.up_left_mem h1 hba.2 ha.2)

/-- Add an addable box to `μ`. -/
def addCell (μ : YoungDiagram) (x : ℕ × ℕ) (hx : IsAddable μ x) : YoungDiagram where
  cells := insert x μ.cells
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.mem_coe, Finset.mem_insert, YoungDiagram.mem_cells] at ha ⊢
    rcases ha with rfl | ha
    · rcases eq_or_lt_of_le hba.1 with h1 | h1
      · rcases eq_or_lt_of_le hba.2 with h2 | h2
        · exact Or.inl (Prod.ext h1 h2)
        · right
          rcases hx.2.2 with hc0 | hleft
          · omega
          · exact μ.up_left_mem (le_of_eq h1) (by omega) hleft
      · right
        rcases hx.2.1 with hr0 | hup
        · omega
        · exact μ.up_left_mem (by omega) hba.2 hup
    · exact Or.inr (μ.up_left_mem hba.1 hba.2 ha)

theorem remCell_card {μ : YoungDiagram} {x : ℕ × ℕ} (hx : IsRemovable μ x) :
    (remCell μ x hx).cells.card + 1 = μ.cells.card :=
  Finset.card_erase_add_one ((YoungDiagram.mem_cells _).mpr hx.1)

theorem addCell_card {μ : YoungDiagram} {x : ℕ × ℕ} (hx : IsAddable μ x) :
    (addCell μ x hx).cells.card = μ.cells.card + 1 :=
  Finset.card_insert_of_notMem (by simpa using hx.1)

theorem remCell_le {μ : YoungDiagram} {x : ℕ × ℕ} (hx : IsRemovable μ x) :
    remCell μ x hx ≤ μ := by
  rw [← YoungDiagram.cells_subset_iff]
  exact Finset.erase_subset x μ.cells

theorem le_addCell {μ : YoungDiagram} {x : ℕ × ℕ} (hx : IsAddable μ x) :
    μ ≤ addCell μ x hx := by
  rw [← YoungDiagram.cells_subset_iff]
  exact Finset.subset_insert x μ.cells

/-- Distinct addable corners of `μ` have distinct contents. -/
theorem addable_content_inj {μ : YoungDiagram} {x y : ℕ × ℕ}
    (hx : IsAddable μ x) (hy : IsAddable μ y) (hc : cellContent x = cellContent y) :
    x = y := by
  unfold cellContent at hc
  rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
  · have hcol : x.2 < y.2 := by omega
    rcases hy.2.1 with hy0 | hup
    · omega
    · exact (hx.1 (μ.up_left_mem (by omega) (by omega) hup)).elim
  · exact Prod.ext heq (by omega)
  · have hcol : y.2 < x.2 := by omega
    rcases hx.2.1 with hx0 | hup
    · omega
    · exact (hy.1 (μ.up_left_mem (by omega) (by omega) hup)).elim

/-- Distinct removable corners of `μ` have distinct contents. -/
theorem removable_content_inj {μ : YoungDiagram} {x y : ℕ × ℕ}
    (hx : IsRemovable μ x) (hy : IsRemovable μ y) (hc : cellContent x = cellContent y) :
    x = y := by
  unfold cellContent at hc
  rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
  · have hcol : x.2 < y.2 := by omega
    exact (hx.2.1 (μ.up_left_mem (by omega) (by omega) hy.1)).elim
  · exact Prod.ext heq (by omega)
  · have hcol : y.2 < x.2 := by omega
    exact (hy.2.1 (μ.up_left_mem (by omega) (by omega) hx.1)).elim

/-- Finite set of removable corners of `μ`. -/
def removableCorners (μ : YoungDiagram) : Finset (ℕ × ℕ) :=
  μ.cells.filter fun x => IsRemovable μ x

/-- Finite set of addable corners of `μ`. -/
def addableCorners (μ : YoungDiagram) : Finset (ℕ × ℕ) :=
  (Finset.range (height μ + 1) ×ˢ Finset.range (width μ + 1)).filter fun x => IsAddable μ x

theorem mem_removableCorners {μ : YoungDiagram} {x : ℕ × ℕ} :
    x ∈ removableCorners μ ↔ IsRemovable μ x := by
  simp only [removableCorners, Finset.mem_filter, YoungDiagram.mem_cells]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem mem_addableCorners {μ : YoungDiagram} {x : ℕ × ℕ} :
    x ∈ addableCorners μ ↔ IsAddable μ x := by
  simp only [addableCorners, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hx
    refine ⟨⟨?_, ?_⟩, hx⟩
    · rcases hx.2.1 with hr0 | hup
      · omega
      · have := μ.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le x.2) hup)
        unfold height; omega
    · rcases hx.2.2 with hc0 | hleft
      · omega
      · have := μ.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le x.1) le_rfl hleft)
        unfold width; omega

/-- Fundamental Young's lattice identity: `(# addable corners) = (# removable corners) + 1`. -/
theorem card_addableCorners (μ : YoungDiagram) :
    (addableCorners μ).card = (removableCorners μ).card + 1 := by
  have h0 : (0, μ.rowLen 0) ∈ addableCorners μ := by
    rw [mem_addableCorners]
    refine ⟨by rw [YoungDiagram.mem_iff_lt_rowLen]; omega, Or.inl rfl, ?_⟩
    rcases Nat.eq_zero_or_pos (μ.rowLen 0) with h | h
    · exact Or.inl h
    · exact Or.inr (μ.mem_iff_lt_rowLen.mpr (by dsimp only; omega))
  rw [← Finset.card_erase_add_one h0]
  congr 1
  refine Finset.card_bij (fun x _ => (x.1 - 1, μ.rowLen (x.1 - 1) - 1)) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_erase, mem_addableCorners] at hx
    obtain ⟨hne0, hna, hup, hleft⟩ := hx
    have hxc : x.2 = μ.rowLen x.1 := by
      have hge : μ.rowLen x.1 ≤ x.2 := not_lt.mp (by rwa [← YoungDiagram.mem_iff_lt_rowLen])
      rcases hleft with hc0 | hl
      · omega
      · have := μ.mem_iff_lt_rowLen.mp hl; omega
    have hrpos : 0 < x.1 := by
      by_contra hr0
      have hx1 : x.1 = 0 := by omega
      exact hne0 (Prod.ext hx1 (by rw [hxc, hx1]))
    have hup' : (x.1 - 1, x.2) ∈ μ := by rcases hup with h | h <;> [omega; exact h]
    have hdrop : μ.rowLen x.1 < μ.rowLen (x.1 - 1) := by
      rw [← hxc]; exact μ.mem_iff_lt_rowLen.mp hup'
    rw [mem_removableCorners]
    refine ⟨by rw [YoungDiagram.mem_iff_lt_rowLen]; omega, ?_, ?_⟩
    · show (x.1 - 1 + 1, μ.rowLen (x.1 - 1) - 1) ∉ μ
      rw [Nat.sub_add_cancel hrpos, YoungDiagram.mem_iff_lt_rowLen]; omega
    · show (x.1 - 1, μ.rowLen (x.1 - 1) - 1 + 1) ∉ μ
      rw [YoungDiagram.mem_iff_lt_rowLen]; omega
  · intro x hx y hy heq
    rw [Finset.mem_erase, mem_addableCorners] at hx hy
    have hxc : x.2 = μ.rowLen x.1 := by
      have hna : (x.1, x.2) ∉ μ := hx.2.1
      have hge : μ.rowLen x.1 ≤ x.2 := not_lt.mp (by rwa [← YoungDiagram.mem_iff_lt_rowLen])
      rcases hx.2.2.2 with hc0 | hl <;> [omega; (have := μ.mem_iff_lt_rowLen.mp hl; omega)]
    have hyc : y.2 = μ.rowLen y.1 := by
      have hna : (y.1, y.2) ∉ μ := hy.2.1
      have hge : μ.rowLen y.1 ≤ y.2 := not_lt.mp (by rwa [← YoungDiagram.mem_iff_lt_rowLen])
      rcases hy.2.2.2 with hc0 | hl <;> [omega; (have := μ.mem_iff_lt_rowLen.mp hl; omega)]
    have hxpos : 0 < x.1 := by
      by_contra h; exact hx.1 (Prod.ext (by omega) (by rw [hxc, show x.1 = 0 by omega]))
    have hypos : 0 < y.1 := by
      by_contra h; exact hy.1 (Prod.ext (by omega) (by rw [hyc, show y.1 = 0 by omega]))
    have h1 : x.1 - 1 = y.1 - 1 := congrArg Prod.fst heq
    have hrow : x.1 = y.1 := by omega
    exact Prod.ext hrow (by rw [hxc, hyc, hrow])
  · intro y hy
    rw [mem_removableCorners] at hy
    obtain ⟨hmem, hdown, hright⟩ := hy
    have hyc : y.2 + 1 = μ.rowLen y.1 := by
      have h1 := μ.mem_iff_lt_rowLen.mp hmem
      have h2 := not_lt.mp (by rwa [← YoungDiagram.mem_iff_lt_rowLen] : ¬ y.2 + 1 < μ.rowLen y.1)
      omega
    have hdrop : μ.rowLen (y.1 + 1) ≤ y.2 :=
      not_lt.mp (by rwa [← YoungDiagram.mem_iff_lt_rowLen])
    let x := (y.1 + 1, μ.rowLen (y.1 + 1))
    refine ⟨x, ?_, ?_⟩
    · rw [Finset.mem_erase, mem_addableCorners]
      refine ⟨by simp [x], ?_, Or.inr (by simpa [x] using μ.mem_iff_lt_rowLen.mpr (by omega)), ?_⟩
      · simp [x, YoungDiagram.mem_iff_lt_rowLen]
      · rcases Nat.eq_zero_or_pos (μ.rowLen (y.1 + 1)) with h0' | hp
        · exact Or.inl h0'
        · exact Or.inr (μ.mem_iff_lt_rowLen.mpr (by simp [x]; omega))
    · simp only [x, Nat.add_sub_cancel, ← hyc]

/-- Covering relation in Young's lattice: `ν ≤ μ` and `|μ| = |ν| + 1`. -/
def Covers (ν μ : YoungDiagram) : Prop :=
  ν ≤ μ ∧ μ.cells.card = ν.cells.card + 1

theorem covers_iff_exists_addable {ν μ : YoungDiagram} :
    Covers ν μ ↔ ∃ x, ∃ hx : IsAddable ν x, μ = addCell ν x hx := by
  constructor
  · rintro ⟨hle, hcard⟩
    have hsub : ν.cells ⊆ μ.cells := YoungDiagram.cells_subset_iff.mpr hle
    have hsc : (μ.cells \ ν.cells).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub]; omega
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hsc
    have hx_mem : x ∈ μ.cells \ ν.cells := by rw [hx_eq]; exact Finset.mem_singleton_self x
    have hxμ : x ∈ μ := (Finset.mem_sdiff.mp hx_mem).1
    have hxν : x ∉ ν := (Finset.mem_sdiff.mp hx_mem).2
    have hcells : μ.cells = insert x ν.cells := by
      ext y
      simp only [Finset.mem_insert]
      constructor
      · intro hy
        by_cases hyν : y ∈ ν.cells
        · exact Or.inr hyν
        · left
          have : y ∈ μ.cells \ ν.cells := Finset.mem_sdiff.mpr ⟨hy, hyν⟩
          rw [hx_eq] at this
          exact Finset.mem_singleton.mp this
      · rintro (rfl | hy)
        · exact hxμ
        · exact hsub hy
    have hadd : IsAddable ν x := by
      refine ⟨hxν, ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos x.1 with hr0 | hrp
        · exact Or.inl hr0
        · right
          have h1 : (x.1 - 1, x.2) ∈ μ.cells := μ.up_left_mem (by omega) le_rfl hxμ
          rw [hcells, Finset.mem_insert] at h1
          rcases h1 with heq | hmem
          · have := congrArg Prod.fst heq; dsimp only at this; omega
          · exact hmem
      · rcases Nat.eq_zero_or_pos x.2 with hc0 | hcp
        · exact Or.inl hc0
        · right
          have h1 : (x.1, x.2 - 1) ∈ μ.cells := μ.up_left_mem le_rfl (by omega) hxμ
          rw [hcells, Finset.mem_insert] at h1
          rcases h1 with heq | hmem
          · have := congrArg Prod.snd heq; dsimp only at this; omega
          · exact hmem
    exact ⟨x, hadd, YoungDiagram.ext hcells⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨le_addCell hx, addCell_card hx⟩

theorem covers_iff_exists_removable {ν μ : YoungDiagram} :
    Covers ν μ ↔ ∃ x, ∃ hx : IsRemovable μ x, ν = remCell μ x hx := by
  constructor
  · intro hcov
    obtain ⟨x, hx, rfl⟩ := covers_iff_exists_addable.mp hcov
    have hrem : IsRemovable (addCell ν x hx) x := by
      refine ⟨(YoungDiagram.mem_cells _).mp (by change x ∈ insert x ν.cells; simp), ?_, ?_⟩
      · intro h
        change (x.1 + 1, x.2) ∈ insert x ν.cells at h
        rw [Finset.mem_insert] at h
        rcases h with heq | hmem
        · have := congrArg Prod.fst heq; dsimp only at this; omega
        · exact hx.1 (ν.up_left_mem (Nat.le_succ _) le_rfl hmem)
      · intro h
        change (x.1, x.2 + 1) ∈ insert x ν.cells at h
        rw [Finset.mem_insert] at h
        rcases h with heq | hmem
        · have := congrArg Prod.snd heq; dsimp only at this; omega
        · exact hx.1 (ν.up_left_mem le_rfl (Nat.le_succ _) hmem)
    refine ⟨x, hrem, YoungDiagram.ext ?_⟩
    simp [remCell, addCell, Finset.erase_insert (by simpa using hx.1 : x ∉ ν.cells)]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨remCell_le hx, (remCell_card hx).symm⟩

/-- Diamond lemma for Young's lattice: for distinct diagrams `μ ≠ ν` of equal size `N`,
the number of common upper covers equals the number of common lower covers (0 or 1). -/
theorem diamond_upper_iff_lower {N : ℕ} {μ ν : YDiag N} (hne : μ ≠ ν) :
    (∃ γ : YDiag (N + 1), Covers μ.1 γ.1 ∧ Covers ν.1 γ.1) ↔
    (∃ ρ : YDiag (N - 1), Covers ρ.1 μ.1 ∧ Covers ρ.1 ν.1) := by
  have hne1 : μ.1 ≠ ν.1 := fun h => hne (Subtype.ext h)
  have hinc : (μ.1 ⊔ ν.1).cells.card + (μ.1 ⊓ ν.1).cells.card = 2 * N := by
    rw [YoungDiagram.cells_sup, YoungDiagram.cells_inf, Finset.card_union_add_card_inter, μ.2, ν.2]
    omega
  have hlt_sup : N < (μ.1 ⊔ ν.1).cells.card := by
    by_contra hle
    have hsub : μ.1.cells ⊆ (μ.1 ⊔ ν.1).cells := by
      rw [YoungDiagram.cells_sup]; exact Finset.subset_union_left
    have hsub2 : ν.1.cells ⊆ (μ.1 ⊔ ν.1).cells := by
      rw [YoungDiagram.cells_sup]; exact Finset.subset_union_right
    have heq1 : μ.1.cells = (μ.1 ⊔ ν.1).cells :=
      Finset.eq_of_subset_of_card_le hsub (by rw [μ.2]; omega)
    have heq2 : ν.1.cells = (μ.1 ⊔ ν.1).cells :=
      Finset.eq_of_subset_of_card_le hsub2 (by rw [ν.2]; omega)
    exact hne1 (YoungDiagram.ext (heq1.trans heq2.symm))
  constructor
  · rintro ⟨γ, hμ, hν⟩
    have hsup_le : μ.1 ⊔ ν.1 ≤ γ.1 := sup_le hμ.1 hν.1
    have hsup_card : (μ.1 ⊔ ν.1).cells.card = N + 1 := by
      have := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hsup_le)
      rw [γ.2] at this; omega
    have hinf_card : (μ.1 ⊓ ν.1).cells.card = N - 1 := by omega
    have hNpos : 1 ≤ N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      have h1 : μ.1.cells = ∅ := Finset.card_eq_zero.mp (by rw [μ.2, hN0])
      have h2 : ν.1.cells = ∅ := Finset.card_eq_zero.mp (by rw [ν.2, hN0])
      exact hne1 (YoungDiagram.ext (h1.trans h2.symm))
    exact ⟨⟨μ.1 ⊓ ν.1, hinf_card⟩,
      ⟨inf_le_left, by rw [μ.2, hinf_card]; omega⟩,
      ⟨inf_le_right, by rw [ν.2, hinf_card]; omega⟩⟩
  · rintro ⟨ρ, hμ, hν⟩
    have hle_inf : ρ.1 ≤ μ.1 ⊓ ν.1 := le_inf hμ.1 hν.1
    have hinf_lt : (μ.1 ⊓ ν.1).cells.card < N := by omega
    have hinf_card : (μ.1 ⊓ ν.1).cells.card = N - 1 := by
      have := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hle_inf)
      rw [ρ.2] at this; omega
    have hsup_card : (μ.1 ⊔ ν.1).cells.card = N + 1 := by omega
    exact ⟨⟨μ.1 ⊔ ν.1, hsup_card⟩,
      ⟨le_sup_left, by rw [hsup_card, μ.2]⟩,
      ⟨le_sup_right, by rw [hsup_card, ν.2]⟩⟩

theorem common_upper_unique {N : ℕ} {μ ν : YDiag N} (hne : μ ≠ ν)
    {γ₁ γ₂ : YDiag (N + 1)} (h1 : Covers μ.1 γ₁.1 ∧ Covers ν.1 γ₁.1)
    (h2 : Covers μ.1 γ₂.1 ∧ Covers ν.1 γ₂.1) : γ₁ = γ₂ := by
  have hne1 : μ.1 ≠ ν.1 := fun h => hne (Subtype.ext h)
  have hlt : N < (μ.1 ⊔ ν.1).cells.card := by
    by_contra hle
    have heq1 := Finset.eq_of_subset_of_card_le
      (show μ.1.cells ⊆ (μ.1 ⊔ ν.1).cells by rw [YoungDiagram.cells_sup]; exact Finset.subset_union_left)
      (by rw [μ.2]; omega)
    have heq2 := Finset.eq_of_subset_of_card_le
      (show ν.1.cells ⊆ (μ.1 ⊔ ν.1).cells by rw [YoungDiagram.cells_sup]; exact Finset.subset_union_right)
      (by rw [ν.2]; omega)
    exact hne1 (YoungDiagram.ext (heq1.trans heq2.symm))
  have eq_sup : ∀ γ : YDiag (N + 1), Covers μ.1 γ.1 → Covers ν.1 γ.1 → γ.1 = μ.1 ⊔ ν.1 := by
    intro γ hμ hν
    have hle : (μ.1 ⊔ ν.1).cells ⊆ γ.1.cells := YoungDiagram.cells_subset_iff.mpr (sup_le hμ.1 hν.1)
    exact (YoungDiagram.ext (Finset.eq_of_subset_of_card_le hle (by rw [γ.2]; omega))).symm
  exact Subtype.ext ((eq_sup γ₁ h1.1 h1.2).trans (eq_sup γ₂ h2.1 h2.2).symm)

theorem common_lower_unique {N : ℕ} {μ ν : YDiag N} (hne : μ ≠ ν)
    {ρ₁ ρ₂ : YDiag (N - 1)} (h1 : Covers ρ₁.1 μ.1 ∧ Covers ρ₁.1 ν.1)
    (h2 : Covers ρ₂.1 μ.1 ∧ Covers ρ₂.1 ν.1) : ρ₁ = ρ₂ := by
  have hne1 : μ.1 ≠ ν.1 := fun h => hne (Subtype.ext h)
  have hlt : (μ.1 ⊓ ν.1).cells.card < N := by
    by_contra hge
    have heq1 := Finset.eq_of_subset_of_card_le
      (show (μ.1 ⊓ ν.1).cells ⊆ μ.1.cells by rw [YoungDiagram.cells_inf]; exact Finset.inter_subset_left)
      (by rw [μ.2]; omega)
    have heq2 := Finset.eq_of_subset_of_card_le
      (show (μ.1 ⊓ ν.1).cells ⊆ ν.1.cells by rw [YoungDiagram.cells_inf]; exact Finset.inter_subset_right)
      (by rw [ν.2]; omega)
    exact hne1 (YoungDiagram.ext (heq1.symm.trans heq2))
  have eq_inf : ∀ ρ : YDiag (N - 1), Covers ρ.1 μ.1 → Covers ρ.1 ν.1 → ρ.1 = μ.1 ⊓ ν.1 := by
    intro ρ hμ hν
    have hle : ρ.1.cells ⊆ (μ.1 ⊓ ν.1).cells := YoungDiagram.cells_subset_iff.mpr (le_inf hμ.1 hν.1)
    exact YoungDiagram.ext (Finset.eq_of_subset_of_card_le hle (by rw [ρ.2]; omega))
  exact Subtype.ext ((eq_inf ρ₁ h1.1 h1.2).trans (eq_inf ρ₂ h2.1 h2.2).symm)

/-! ## Vertical and horizontal Pieri content inequalities (Section 4) -/

private theorem sum_ge_choose_two_of_inj {ι : Type*} {s : Finset ι} (f : ι → ℕ)
    (hinj : Set.InjOn f s) : s.card.choose 2 ≤ ∑ i ∈ s, f i := by
  have hcard : (s.image f).card = s.card := Finset.card_image_of_injOn hinj
  have hsum : ∑ n ∈ s.image f, n = ∑ i ∈ s, f i :=
    Finset.sum_image (fun a ha b hb h => hinj ha hb h)
  rw [← hcard, ← hsum]
  -- For any finset `A` of natural numbers of card `k`, `sum A >= sum (range k)`.
  suffices ∀ (A : Finset ℕ), A.card.choose 2 ≤ ∑ n ∈ A, n from this (s.image f)
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    · let m := A.max' hne
      have hm : m ∈ A := Finset.max'_mem A hne
      have hss : A.erase m ⊂ A := Finset.erase_ssubset hm
      have hih := ih (A.erase m) hss
      have hcard' : (A.erase m).card + 1 = A.card := Finset.card_erase_add_one hm
      have hml : (A.erase m).card ≤ m := by
        have hsub : A.erase m ⊆ Finset.range m := fun x hx => by
          obtain ⟨hne', hxA⟩ := Finset.mem_erase.mp hx
          have hle := Finset.le_max' A x hxA
          exact Finset.mem_range.mpr (lt_of_le_of_ne hle hne')
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
      rw [← hcard', Nat.choose_succ_succ, Nat.choose_one_right, ← Finset.add_sum_erase _ _ hm]
      have hle2 : (A.erase m).card + (A.erase m).card.choose 2 ≤ m + ∑ x ∈ A.erase m, x :=
        Nat.add_le_add hml hih
      linarith

/-- Vertical Pieri content bound (Section 4):
if `μ / ν` is a vertical strip of size `a` and `|ν| = b`, then
`contentSum μ - contentSum ν + a.choose 2 <= b`. -/
theorem vertStrip_content_le {ν μ : YoungDiagram} (h : IsVertStrip ν μ) :
    contentSum μ - contentSum ν + ((μ.cells \ ν.cells).card.choose 2 : ℤ) ≤
      (ν.cells.card : ℤ) := by
  have hsub : ν.cells ⊆ μ.cells := YoungDiagram.cells_subset_iff.mpr h.1
  have hdiff : contentSum μ - contentSum ν = ∑ x ∈ μ.cells \ ν.cells, cellContent x := by
    unfold contentSum
    rw [← Finset.sum_sdiff hsub]
    ring
  rw [hdiff]
  unfold cellContent
  rw [Finset.sum_sub_distrib]
  have hrows : ((μ.cells \ ν.cells).card.choose 2 : ℤ) ≤
      ∑ x ∈ μ.cells \ ν.cells, (x.1 : ℤ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast sum_ge_choose_two_of_inj (fun x : ℕ × ℕ => x.1) (fun x hx y hy heq => h.2 x hx y hy heq)
  have hcols : ∑ x ∈ μ.cells \ ν.cells, (x.2 : ℤ) ≤ (ν.cells.card : ℤ) := by
    rw [← Nat.cast_sum]
    refine Nat.cast_le.mpr ?_
    have hpt : ∀ x ∈ μ.cells \ ν.cells, x.2 = ν.rowLen x.1 := by
      intro x hx
      have hxμ : x ∈ μ := (Finset.mem_sdiff.mp hx).1
      have hxν : x ∉ ν := (Finset.mem_sdiff.mp hx).2
      have h1 : ν.rowLen x.1 ≤ x.2 := not_lt.mp (by rwa [← YoungDiagram.mem_iff_lt_rowLen])
      have h2 : x.2 < μ.rowLen x.1 := μ.mem_iff_lt_rowLen.mp hxμ
      have h3 := (isVertStrip_iff_rowLen.mp h x.1).2
      omega
    rw [Finset.sum_congr rfl hpt]
    let M := max (height ν) (height μ)
    have hM : height ν ≤ M := le_max_left _ _
    rw [cells_card_eq_sum_rowLen ν hM]
    have himg : (μ.cells \ ν.cells).image Prod.fst ⊆ Finset.range M := by
      intro r hr
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_range.mpr (lt_of_lt_of_le
        (μ.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le x.2) (Finset.mem_sdiff.mp hx).1))
        (le_max_right _ _))
    have hsum_img : ∑ r ∈ (μ.cells \ ν.cells).image Prod.fst, ν.rowLen r =
        ∑ x ∈ μ.cells \ ν.cells, ν.rowLen x.1 :=
      Finset.sum_image (fun a ha b hb heq =>
        h.2 a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) heq)
    rw [← hsum_img]
    exact Finset.sum_le_sum_of_subset himg
  linarith

/-- Horizontal Pieri content bound (Section 4):
if `μ / ν` is a horizontal strip of size `a` and `|ν| = b`, then
`-b <= contentSum μ - contentSum ν - a.choose 2`. -/
theorem horizStrip_content_ge {ν μ : YoungDiagram} (h : IsHorizStrip ν μ) :
    -(ν.cells.card : ℤ) ≤
      contentSum μ - contentSum ν - ((μ.cells \ ν.cells).card.choose 2 : ℤ) := by
  have hv : IsVertStrip ν.transpose μ.transpose := by
    rwa [isVertStrip_iff_transpose, YoungDiagram.transpose_transpose, YoungDiagram.transpose_transpose]
  have hle := vertStrip_content_le hv
  rw [contentSum_transpose, contentSum_transpose, cells_card_transpose] at hle
  have hcard : (μ.transpose.cells \ ν.transpose.cells).card = (μ.cells \ ν.cells).card := by
    rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hv.1),
      Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr h.1),
      cells_card_transpose, cells_card_transpose]
  rw [hcard] at hle
  linarith

/-! ## Constructing a `YoungDiagram` from a column-length function -/

/-- Build a `YoungDiagram` from an antitone column-length function supported below `M`. -/
def ofColFn (n : ℕ → ℕ) (hanti : Antitone n) (M : ℕ) (_hout : ∀ j, M ≤ j → n j = 0) :
    YoungDiagram where
  cells := (Finset.range M).biUnion fun j => Finset.range (n j) ×ˢ {j}
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
      Finset.mem_singleton] at ha ⊢
    obtain ⟨j, hjM, ⟨ha1, rfl⟩⟩ := ha
    refine ⟨b.2, lt_of_le_of_lt hba.2 hjM, lt_of_le_of_lt hba.1 (lt_of_lt_of_le ha1 (hanti hba.2)), rfl⟩

theorem mem_ofColFn {n : ℕ → ℕ} {hanti : Antitone n} {M : ℕ} {hout : ∀ j, M ≤ j → n j = 0}
    {x : ℕ × ℕ} :
    x ∈ ofColFn n hanti M hout ↔ x.1 < n x.2 := by
  have hmem : x ∈ (ofColFn n hanti M hout).cells ↔
      x ∈ (Finset.range M).biUnion (fun j => Finset.range (n j) ×ˢ {j}) := Iff.rfl
  rw [← YoungDiagram.mem_cells, hmem]
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_product, Finset.mem_singleton]
  constructor
  · rintro ⟨j, _, hx1, rfl⟩; exact hx1
  · intro hx
    have hjM : x.2 < M := by
      by_contra hge
      have := hout x.2 (not_lt.mp hge)
      omega
    exact ⟨x.2, hjM, hx, rfl⟩

theorem ofColFn_colLen {n : ℕ → ℕ} {hanti : Antitone n} {M : ℕ} {hout : ∀ j, M ≤ j → n j = 0}
    (j : ℕ) : (ofColFn n hanti M hout).colLen j = n j := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have h1 : (n j, j) ∈ ofColFn n hanti M hout :=
      (ofColFn n hanti M hout).mem_iff_lt_colLen.mpr hgt
    exact lt_irrefl _ (mem_ofColFn.mp h1)
  · by_contra hgt
    push Not at hgt
    have h1 : ((ofColFn n hanti M hout).colLen j, j) ∈ ofColFn n hanti M hout :=
      mem_ofColFn.mpr hgt
    exact lt_irrefl _ ((ofColFn n hanti M hout).mem_iff_lt_colLen.mp h1)

theorem ofColFn_card {n : ℕ → ℕ} {hanti : Antitone n} {M : ℕ} {hout : ∀ j, M ≤ j → n j = 0} :
    (ofColFn n hanti M hout).cells.card = ∑ j ∈ Finset.range M, n j := by
  have h1 : width (ofColFn n hanti M hout) ≤ M := by
    by_contra hgt
    push Not at hgt
    have hmem : (0, M) ∈ ofColFn n hanti M hout :=
      (ofColFn n hanti M hout).mem_iff_lt_rowLen.mpr hgt
    have hlt := mem_ofColFn.mp hmem
    dsimp only at hlt
    have := hout M le_rfl
    omega
  rw [cells_card_eq_sum_colLen _ h1]
  exact Finset.sum_congr rfl fun j _ => ofColFn_colLen j

end YD
end SecantCubic
