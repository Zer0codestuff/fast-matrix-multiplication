import SecantCubic.YoungIdempotents

/-!
# Skew Tableaux, Branching, Horizontal & Vertical Pieri Rules, and Strip Content Scalars

STATUS: WORK IN PROGRESS (draft, not imported by `SecantCubic.lean`, does not yet compile cleanly,
and excluded from `lake build` and `AuditCubic.lean`).

Draft module building on `YoungIdempotents` toward:
- `SkewSYT ν μ` and exact branching decomposition of `SYT μ` into `Σ ν, SYT ν × SkewSYT ν μ`
- Commutation of `yMatN μ` restricted to `S_{N-m} × S_m` with the branching decomposition
- Scalar action of `∑_{k ≥ N - m} g(L_k / p)` on each `(μ, ν)` block:
  literally `∑_{x ∈ μ \ ν} g(cellContent x / p)` (Section 4)
- Horizontal Pieri rule (`horizPieri_only_if`, `unitTriv`): `V^{μ/ν}` has a nonzero
  `S_m`-invariant vector iff `IsHorizStrip ν μ`
- Vertical Pieri rule (`vertPieri_only_if`, `unitAlt`): `V^{μ/ν}` has a nonzero
  `S_m`-alternating vector iff `IsVertStrip ν μ`
- Cross-transposition spectral bounds `C ≤ b • I` (vertical) and `C ≥ -b • I` (horizontal)
  for Eq. (7) in Section 4.
-/

noncomputable section

namespace SecantCubic

open Finset Equiv Matrix YD CoxeterPerm YoungOrth YoungRep YoungIdem
open scoped Classical ComplexConjugate

namespace YoungPieri

/-! ## Skew Standard Young Tableaux and Branching Decomposition -/

/-- A Standard Young Tableau on the skew shape `μ \ ν` (for `ν ≤ μ`). -/
structure SkewSYT (ν μ : YoungDiagram) where
  toEquiv : Fin (μ.cells \ ν.cells).card ≃ ↥(μ.cells \ ν.cells)
  row_mono : ∀ {a b : Fin (μ.cells \ ν.cells).card},
    (toEquiv a).1.1 = (toEquiv b).1.1 → (toEquiv a).1.2 < (toEquiv b).1.2 → a < b
  col_mono : ∀ {a b : Fin (μ.cells \ ν.cells).card},
    (toEquiv a).1.2 = (toEquiv b).1.2 → (toEquiv a).1.1 < (toEquiv b).1.1 → a < b

attribute [ext] SkewSYT

instance fintypeSkewSYT (ν μ : YoungDiagram) : Fintype (SkewSYT ν μ) := by
  let f : SkewSYT ν μ → (Fin (μ.cells \ ν.cells).card ≃ ↥(μ.cells \ ν.cells)) := fun T => T.toEquiv
  haveI : Finite (SkewSYT ν μ) := Finite.of_injective f fun _ _ h => SkewSYT.ext h
  exact Fintype.ofFinite (SkewSYT ν μ)

namespace SkewSYT

variable {ν μ : YoungDiagram}

def pos (S : SkewSYT ν μ) (k : Fin (μ.cells \ ν.cells).card) : ℕ × ℕ := (S.toEquiv k).1

theorem pos_mem (S : SkewSYT ν μ) (k : Fin (μ.cells \ ν.cells).card) :
    S.pos k ∈ μ.cells \ ν.cells := (S.toEquiv k).2

theorem pos_injective (S : SkewSYT ν μ) : Function.Injective S.pos := fun _ _ h =>
  S.toEquiv.injective (Subtype.ext h)

theorem pos_row_mono (S : SkewSYT ν μ) {a b : Fin (μ.cells \ ν.cells).card}
    (hr : (S.pos a).1 = (S.pos b).1) (hc : (S.pos a).2 < (S.pos b).2) : a < b :=
  S.row_mono hr hc

theorem pos_col_mono (S : SkewSYT ν μ) {a b : Fin (μ.cells \ ν.cells).card}
    (hc : (S.pos a).2 = (S.pos b).2) (hr : (S.pos a).1 < (S.pos b).1) : a < b :=
  S.col_mono hc hr

def content (S : SkewSYT ν μ) (k : Fin (μ.cells \ ν.cells).card) : ℤ :=
  cellContent (S.pos k)

def axialDist (S : SkewSYT ν μ) (i : ℕ) (hi : i + 1 < (μ.cells \ ν.cells).card) : ℤ :=
  S.content ⟨i + 1, hi⟩ - S.content ⟨i, by omega⟩

/-- Coordinatewise order respects skew tableau labels (for `ν ≤ μ`). -/
theorem mono_of_le (hνμ : ν ≤ μ) (S : SkewSYT ν μ) {a b : Fin (μ.cells \ ν.cells).card}
    (hr : (S.pos a).1 ≤ (S.pos b).1) (hc : (S.pos a).2 ≤ (S.pos b).2) : a ≤ b := by
  rcases eq_or_lt_of_le hr with hreq | hrlt
  · rcases eq_or_lt_of_le hc with hceq | hclt
    · exact le_of_eq (S.pos_injective (Prod.ext hreq hceq))
    · exact le_of_lt (S.pos_row_mono hreq hclt)
  · rcases eq_or_lt_of_le hc with hceq | hclt
    · exact le_of_lt (S.pos_col_mono hceq hrlt)
    · have ha_mem := Finset.mem_sdiff.mp (S.pos_mem a)
      have hb_mem := Finset.mem_sdiff.mp (S.pos_mem b)
      have hmid_μ : ((S.pos a).1, (S.pos b).2) ∈ μ :=
        μ.up_left_mem (le_of_lt hrlt) le_rfl ((YoungDiagram.mem_cells _).mp hb_mem.1)
      have hmid_notν : ((S.pos a).1, (S.pos b).2) ∉ ν := fun h =>
        ha_mem.2 ((YoungDiagram.mem_cells _).mpr (ν.up_left_mem le_rfl (le_of_lt hclt) h))
      have hmid : ((S.pos a).1, (S.pos b).2) ∈ μ.cells \ ν.cells :=
        Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hmid_μ,
          fun h => hmid_notν ((YoungDiagram.mem_cells _).mp h)⟩
      let m := S.toEquiv.symm ⟨((S.pos a).1, (S.pos b).2), hmid⟩
      have hm : S.pos m = ((S.pos a).1, (S.pos b).2) := by
        change (S.toEquiv (S.toEquiv.symm _)).1 = _; simp
      have h1 : a < m := S.pos_row_mono (by rw [hm]) (by rw [hm]; exact hclt)
      have h2 : m < b := S.pos_col_mono (by rw [hm]) (by rw [hm]; exact hrlt)
      exact le_of_lt (lt_trans h1 h2)

theorem axialDist_ne_zero (hνμ : ν ≤ μ) (S : SkewSYT ν μ) (i : ℕ)
    (hi : i + 1 < (μ.cells \ ν.cells).card) : S.axialDist i hi ≠ 0 := by
  intro h0
  have hceq : S.content ⟨i + 1, hi⟩ = S.content ⟨i, by omega⟩ := sub_eq_zero.mp h0
  unfold content cellContent at hceq
  have hne : S.pos ⟨i, by omega⟩ ≠ S.pos ⟨i + 1, hi⟩ := fun he => by
    have := congrArg Fin.val (S.pos_injective he); dsimp at this; omega
  rcases lt_trichotomy (S.pos ⟨i, by omega⟩).1 (S.pos ⟨i + 1, hi⟩).1 with hlt | heq | hgt
  · have hclt : (S.pos ⟨i, by omega⟩).2 < (S.pos ⟨i + 1, hi⟩).2 := by omega
    have ha_mem := Finset.mem_sdiff.mp (S.pos_mem ⟨i, by omega⟩)
    have hb_mem := Finset.mem_sdiff.mp (S.pos_mem ⟨i + 1, hi⟩)
    have hmid_μ : ((S.pos ⟨i, by omega⟩).1, (S.pos ⟨i + 1, hi⟩).2) ∈ μ :=
      μ.up_left_mem (le_of_lt hlt) le_rfl ((YoungDiagram.mem_cells _).mp hb_mem.1)
    have hmid_notν : ((S.pos ⟨i, by omega⟩).1, (S.pos ⟨i + 1, hi⟩).2) ∉ ν := fun h =>
      ha_mem.2 ((YoungDiagram.mem_cells _).mpr (ν.up_left_mem le_rfl (le_of_lt hclt) h))
    have hmid : ((S.pos ⟨i, by omega⟩).1, (S.pos ⟨i + 1, hi⟩).2) ∈ μ.cells \ ν.cells :=
      Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hmid_μ,
        fun h => hmid_notν ((YoungDiagram.mem_cells _).mp h)⟩
    let m := S.toEquiv.symm ⟨((S.pos ⟨i, by omega⟩).1, (S.pos ⟨i + 1, hi⟩).2), hmid⟩
    have hm : S.pos m = ((S.pos ⟨i, by omega⟩).1, (S.pos ⟨i + 1, hi⟩).2) := by
      change (S.toEquiv (S.toEquiv.symm _)).1 = _; simp
    have h1 : (⟨i, by omega⟩ : Fin (μ.cells \ ν.cells).card) < m :=
      S.pos_row_mono (by rw [hm]) (by rw [hm]; exact hclt)
    have h2 : m < ⟨i + 1, hi⟩ :=
      S.pos_col_mono (by rw [hm]) (by rw [hm]; exact hlt)
    have h1v := Fin.lt_def.mp h1; have h2v := Fin.lt_def.mp h2; dsimp at h1v h2v; omega
  · exact hne (Prod.ext heq (by omega))
  · have hclt : (S.pos ⟨i + 1, hi⟩).2 < (S.pos ⟨i, by omega⟩).2 := by omega
    have hle := S.mono_of_le hνμ (le_of_lt hgt) (le_of_lt hclt)
    have := Fin.le_iff_val_le_val.mp hle; dsimp at this; omega

private def skewRowLe (a b : ℕ × ℕ) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

private instance : IsTrans (ℕ × ℕ) skewRowLe :=
  ⟨fun _ _ _ h1 h2 => by rcases h1 with h | ⟨e, h⟩ <;> rcases h2 with h' | ⟨e', h'⟩ <;> unfold skewRowLe <;> omega⟩

private instance : Std.Antisymm skewRowLe :=
  ⟨fun a b h1 h2 => Prod.ext (by rcases h1 with h | ⟨e, _⟩ <;> rcases h2 with h' | ⟨e', _⟩ <;> omega)
    (by rcases h1 with h | ⟨e, h⟩ <;> rcases h2 with h' | ⟨e', h'⟩ <;> omega)⟩

private instance : Std.Total skewRowLe :=
  ⟨fun a b => by unfold skewRowLe; omega⟩

/-- Row-major skew tableau exists for every `ν ≤ μ`. -/
def rowMajor (ν μ : YoungDiagram) : SkewSYT ν μ := by
  let L := (μ.cells \ ν.cells).sort skewRowLe
  have hlen : L.length = (μ.cells \ ν.cells).card := Finset.length_sort _
  have hnodup : L.Nodup := Finset.sort_nodup _ _
  have hmem : ∀ x, x ∈ L ↔ x ∈ μ.cells \ ν.cells := fun x => Finset.mem_sort _
  have hpair : L.Pairwise skewRowLe := Finset.pairwise_sort _ _
  let e : Fin (μ.cells \ ν.cells).card ≃ ↥(μ.cells \ ν.cells) :=
    Equiv.ofBijective
      (fun k => ⟨L[k.val]'(by omega), (hmem _).mp (List.getElem_mem _)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
        intro a b hab
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp (congrArg Subtype.val hab)), by simp⟩)
  have hmono : ∀ a b : Fin (μ.cells \ ν.cells).card, a < b →
      (e a).1.1 < (e b).1.1 ∨ ((e a).1.1 = (e b).1.1 ∧ (e a).1.2 < (e b).1.2) := by
    intro a b hab
    have hlt := List.pairwise_iff_getElem.mp hpair a.val b.val (by omega) (by omega) (Fin.lt_def.mp hab)
    have hne : L[a.val]'(by omega) ≠ L[b.val]'(by omega) :=
      fun h => (ne_of_lt (Fin.lt_def.mp hab)) ((List.Nodup.getElem_inj_iff hnodup).mp h)
    rcases hlt with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, lt_of_le_of_ne h2 fun hc => hne (Prod.ext h1 hc)⟩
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

/-- Combine a tableau `T₀ : SYT ν` and a skew tableau `S : SkewSYT ν μ` into `SYT μ`. -/
def glue {ν μ : YoungDiagram} (hνμ : ν ≤ μ) (T₀ : SYT ν) (S : SkewSYT ν μ) : SYT μ := by
  have hsub : ν.cells ⊆ μ.cells := YoungDiagram.cells_subset_iff.mpr hνμ
  have hcard : ν.cells.card + (μ.cells \ ν.cells).card = μ.cells.card := by
    rw [Finset.card_sdiff_of_subset hsub]
    have := Finset.card_le_card hsub; omega
  let fwd : Fin μ.cells.card → ↥μ.cells := fun k =>
    if hk : k.val < ν.cells.card then
      ⟨T₀.pos ⟨k.val, hk⟩, hsub (T₀.toEquiv ⟨k.val, hk⟩).2⟩
    else
      ⟨S.pos ⟨k.val - ν.cells.card, by omega⟩, (Finset.mem_sdiff.mp (S.pos_mem _)).1⟩
  have hinj : Function.Injective fwd := by
    intro a b hab
    have hval := congrArg Subtype.val hab
    by_cases ha : a.val < ν.cells.card <;> by_cases hb : b.val < ν.cells.card
    · simp only [fwd, dite_eq_left ha, dite_eq_left hb] at hval
      exact Fin.ext (by simpa using congrArg Fin.val (T₀.pos_injective hval))
    · simp only [fwd, dite_eq_left ha, dite_eq_right hb] at hval
      have h1 : T₀.pos ⟨a.val, ha⟩ ∈ ν.cells := (T₀.toEquiv ⟨a.val, ha⟩).2
      have h2 := (Finset.mem_sdiff.mp (S.pos_mem ⟨b.val - ν.cells.card, by omega⟩)).2
      exact absurd (hval ▸ h1) h2
    · simp only [fwd, dite_eq_right ha, dite_eq_left hb] at hval
      have h1 : T₀.pos ⟨b.val, hb⟩ ∈ ν.cells := (T₀.toEquiv ⟨b.val, hb⟩).2
      have h2 := (Finset.mem_sdiff.mp (S.pos_mem ⟨a.val - ν.cells.card, by omega⟩)).2
      exact absurd (hval.symm ▸ h1) h2
    · simp only [fwd, dite_eq_right ha, dite_eq_right hb] at hval
      have := congrArg Fin.val (S.pos_injective hval)
      dsimp only at this
      exact Fin.ext (by omega)
  have hbij : Function.Bijective fwd :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩
  exact
    { toEquiv := Equiv.ofBijective fwd hbij
      row_mono := by
        intro a b hr hc
        by_cases ha : a.val < ν.cells.card <;> by_cases hb : b.val < ν.cells.card
        · have hr' : (T₀.pos ⟨a.val, ha⟩).1 = (T₀.pos ⟨b.val, hb⟩).1 := by
            simpa only [Equiv.ofBijective_apply, fwd, dite_eq_left ha, dite_eq_left hb] using hr
          have hc' : (T₀.pos ⟨a.val, ha⟩).2 < (T₀.pos ⟨b.val, hb⟩).2 := by
            simpa only [Equiv.ofBijective_apply, fwd, dite_eq_left ha, dite_eq_left hb] using hc
          have := T₀.pos_row_mono hr' hc'
          exact Fin.lt_def.mpr (Fin.lt_def.mp this)
        · exact Fin.lt_def.mpr (by omega)
        · exfalso
          have hr' : (S.pos ⟨a.val - ν.cells.card, by omega⟩).1 = (T₀.pos ⟨b.val, hb⟩).1 := by
            simpa only [Equiv.ofBijective_apply, fwd, dite_eq_right ha, dite_eq_left hb] using hr
          have hc' : (S.pos ⟨a.val - ν.cells.card, by omega⟩).2 < (T₀.pos ⟨b.val, hb⟩).2 := by
            simpa only [Equiv.ofBijective_apply, fwd, dite_eq_right ha, dite_eq_left hb] using hc
          have hmem : T₀.pos ⟨b.val, hb⟩ ∈ ν := T₀.pos_mem _
          have hup : S.pos ⟨a.val - ν.cells.card, by omega⟩ ∈ ν :=
            ν.up_left_mem (le_of_eq hr') (le_of_lt hc') hmem
          exact (Finset.mem_sdiff.mp (S.pos_mem _)).2 ((YoungDiagram.mem_cells _).mpr hup)
        · have hr' : (S.pos ⟨a.val - ν.cells.card, by omega⟩).1 = (S.pos ⟨b.val - ν.cells.card, by omega⟩).1 := by
            simpa only [Equiv.ofBijective_apply, fwd, dite_eq_right ha, dite_eq_right hb] using hr
          have hc' : (S.pos ⟨a.val - ν.cells.card, by omega⟩).2 < (S.pos ⟨b.val - ν.cells.card, by omega⟩).2 := by
            simpa only [Equiv.ofBijective_apply, fwd, dite_eq_right ha, dite_eq_right hb] using hc
          have := Fin.lt_def.mp (S.pos_row_mono hr' hc'); dsimp only at this
          exact Fin.lt_def.mpr (by omega)
      col_mono := by
        intro a b hc hr
        by_cases ha : a.val < ν.cells.card <;> by_cases hb : b.val < ν.cells.card
        · have hc' : (T₀.pos ⟨a.val, ha⟩).2 = (T₀.pos ⟨b.val, hb⟩).2 := by
            simpa only [Equiv.ofBijective_apply, fwd, dite_eq_left ha, dite_eq_left hb] using hc
          have hr' : (T₀.pos ⟨a.val, ha⟩).1 < (T₀.pos ⟨b.val, hb⟩).1 := by
            simpa only [Equiv.ofBijective_apply, fwd, dite_eq_left ha, dite_eq_left hb] using hr
          have := T₀.pos_col_mono hc' hr'
          exact Fin.lt_def.mpr (Fin.lt_def.mp this)
        · exact Fin.lt_def.mpr (by omega)
        · exfalso
          have hc' : (S.pos ⟨a.val - ν.cells.card, by omega⟩).2 = (T₀.pos ⟨b.val, hb⟩).2 := by
            simpa only [Equiv.ofBijective_apply, fwd, dite_eq_right ha, dite_eq_left hb] using hc
          have hr' : (S.pos ⟨a.val - ν.cells.card, by omega⟩).1 < (T₀.pos ⟨b.val, hb⟩).1 := by
            simpa only [Equiv.ofBijective_apply, fwd, dite_eq_right ha, dite_eq_left hb] using hr
          have hmem : T₀.pos ⟨b.val, hb⟩ ∈ ν := T₀.pos_mem _
          have hup : S.pos ⟨a.val - ν.cells.card, by omega⟩ ∈ ν :=
            ν.up_left_mem (le_of_lt hr') (le_of_eq hc') hmem
          exact (Finset.mem_sdiff.mp (S.pos_mem _)).2 ((YoungDiagram.mem_cells _).mpr hup)
        · have hc' : (S.pos ⟨a.val - ν.cells.card, by omega⟩).2 = (S.pos ⟨b.val - ν.cells.card, by omega⟩).2 := by
            simpa only [Equiv.ofBijective_apply, fwd, dite_eq_right ha, dite_eq_right hb] using hc
          have hr' : (S.pos ⟨a.val - ν.cells.card, by omega⟩).1 < (S.pos ⟨b.val - ν.cells.card, by omega⟩).1 := by
            simpa only [Equiv.ofBijective_apply, fwd, dite_eq_right ha, dite_eq_right hb] using hr
          have := Fin.lt_def.mp (S.pos_col_mono hc' hr'); dsimp only at this
          exact Fin.lt_def.mpr (by omega) }

theorem glue_pos_lt {ν μ : YoungDiagram} (hνμ : ν ≤ μ) (T₀ : SYT ν) (S : SkewSYT ν μ)
    (k : Fin μ.cells.card) (hk : k.val < ν.cells.card) :
    (glue hνμ T₀ S).pos k = T₀.pos ⟨k.val, hk⟩ := by
  simp [glue, SYT.pos, hk]

theorem glue_pos_ge {ν μ : YoungDiagram} (hνμ : ν ≤ μ) (T₀ : SYT ν) (S : SkewSYT ν μ)
    (k : Fin μ.cells.card) (hk : ν.cells.card ≤ k.val) :
    (glue hνμ T₀ S).pos k = S.pos ⟨k.val - ν.cells.card, by
      have hsub := YoungDiagram.cells_subset_iff.mpr hνμ
      rw [Finset.card_sdiff_of_subset hsub]; have := k.isLt; omega⟩ := by
  have hnot : ¬ k.val < ν.cells.card := not_lt.mpr hk
  simp [glue, SYT.pos, hnot]

/-- Split any `T : SYT μ` at index `r ≤ |μ|` into its prefix diagram `ν = T.prefixDiag r`,
prefix tableau `SYT ν`, and suffix skew tableau `SkewSYT ν μ`. -/
def splitDiag {μ : YoungDiagram} (T : SYT μ) (r : ℕ) (hr : r ≤ μ.cells.card) :
    { ν : YDiag r // ν.1 ≤ μ } :=
  ⟨⟨T.prefixDiag r, by
      have hcard : (T.prefixDiag r).cells.card =
          (Finset.univ.filter fun k : Fin μ.cells.card => k.val < r).card :=
        Finset.card_image_of_injective _ T.pos_injective
      rw [hcard]
      have hbi : (Finset.univ.filter fun k : Fin μ.cells.card => k.val < r).card = (Finset.range r).card :=
        Finset.card_bij (fun k _ => k.val)
          (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hr⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
      rw [hbi, Finset.card_range]⟩,
    fun x hx => by
      obtain ⟨k, _, rfl⟩ := SYT.mem_prefixDiag.mp hx
      exact T.pos_mem k⟩

private def branchToFun {N r : ℕ} (hr : r ≤ N) (μ : YDiag N) (T : SYT μ.1) :
    Σ ν : { ν : YDiag r // ν.1 ≤ μ.1 }, SYT ν.1.1 × SkewSYT ν.1.1 μ.1 :=
  let ν := splitDiag T r (by rw [μ.2]; exact hr)
  let hcard_diff : (μ.1.cells \ ν.1.1.cells).card = N - r := by
    rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr ν.2), μ.2, ν.1.2]
  let f1 : Fin ν.1.1.cells.card → ↥ν.1.1.cells := fun k =>
    ⟨T.pos ⟨k.val, lt_of_lt_of_le (lt_of_lt_of_eq k.isLt ν.1.2) (by rw [μ.2]; exact hr)⟩,
      (YoungDiagram.mem_cells _).mpr (SYT.mem_prefixDiag.mpr
        ⟨⟨k.val, lt_of_lt_of_le (lt_of_lt_of_eq k.isLt ν.1.2) (by rw [μ.2]; exact hr)⟩,
         lt_of_lt_of_eq k.isLt ν.1.2, rfl⟩)⟩
  let hf1 : Function.Bijective f1 :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab => by
      have hval : T.pos ⟨a.val, _⟩ = T.pos ⟨b.val, _⟩ := congrArg Subtype.val hab
      exact Fin.ext (congrArg Fin.val (T.pos_injective hval)), by simp⟩
  let T₀ : SYT ν.1.1 :=
    { toEquiv := Equiv.ofBijective f1 hf1
      row_mono := fun hr' hc' => Fin.lt_def.mpr (Fin.lt_def.mp (T.pos_row_mono hr' hc'))
      col_mono := fun hc' hr' => Fin.lt_def.mpr (Fin.lt_def.mp (T.pos_col_mono hc' hr')) }
  let f2 : Fin (μ.1.cells \ ν.1.1.cells).card → ↥(μ.1.cells \ ν.1.1.cells) := fun k =>
    ⟨T.pos ⟨r + k.val, by have hk := lt_of_lt_of_eq k.isLt hcard_diff; rw [μ.2]; omega⟩,
      Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr (T.pos_mem _), fun hmem => by
        obtain ⟨j, hjr, hjpos⟩ := SYT.mem_prefixDiag.mp ((YoungDiagram.mem_cells _).mp hmem)
        have := congrArg Fin.val (T.pos_injective hjpos); dsimp at this; omega⟩⟩
  let hf2 : Function.Bijective f2 :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab => by
      have hval : T.pos ⟨r + a.val, _⟩ = T.pos ⟨r + b.val, _⟩ := congrArg Subtype.val hab
      have := congrArg Fin.val (T.pos_injective hval)
      dsimp at this; exact Fin.ext (by omega), by simp⟩
  let S : SkewSYT ν.1.1 μ.1 :=
    { toEquiv := Equiv.ofBijective f2 hf2
      row_mono := fun hr' hc' => by
        have := Fin.lt_def.mp (T.pos_row_mono hr' hc'); dsimp at this; exact Fin.lt_def.mpr (by omega)
      col_mono := fun hc' hr' => by
        have := Fin.lt_def.mp (T.pos_col_mono hc' hr'); dsimp at this; exact Fin.lt_def.mpr (by omega) }
  ⟨ν, T₀, S⟩

private theorem branchToFun_pos1 {N r : ℕ} (hr : r ≤ N) (μ : YDiag N) (T : SYT μ.1)
    (k : Fin (branchToFun hr μ T).1.1.1.cells.card) :
    (branchToFun hr μ T).2.1.pos k =
      T.pos ⟨k.val, lt_of_lt_of_le (lt_of_lt_of_eq k.isLt (branchToFun hr μ T).1.1.2) (by rw [μ.2]; exact hr)⟩ := rfl

private theorem branchToFun_pos2 {N r : ℕ} (hr : r ≤ N) (μ : YDiag N) (T : SYT μ.1)
    (k : Fin (μ.1.cells \ (branchToFun hr μ T).1.1.1.cells).card) :
    (branchToFun hr μ T).2.2.pos k =
      T.pos ⟨r + k.val, by
        have hcd : (μ.1.cells \ (branchToFun hr μ T).1.1.1.cells).card = N - r := by
          rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr (branchToFun hr μ T).1.2),
            μ.2, (branchToFun hr μ T).1.1.2]
        have hk := lt_of_lt_of_eq k.isLt hcd
        rw [μ.2]; omega⟩ := rfl

/-- Branching equivalence `SYT μ ≃ Σ (ν : YDiag r with ν ≤ μ), SYT ν × SkewSYT ν μ`. -/
def branchEquiv {N r : ℕ} (hr : r ≤ N) (μ : YDiag N) :
    SYT μ.1 ≃ Σ ν : { ν : YDiag r // ν.1 ≤ μ.1 }, SYT ν.1.1 × SkewSYT ν.1.1 μ.1 where
  toFun := branchToFun hr μ
  invFun p := glue p.1.2 p.2.1 p.2.2
  left_inv T := by
    apply SYT.ext; refine Equiv.ext fun k => Subtype.ext ?_
    have hrν : (branchToFun hr μ T).1.1.1.cells.card = r := (branchToFun hr μ T).1.1.2
    change (glue (branchToFun hr μ T).1.2 (branchToFun hr μ T).2.1 (branchToFun hr μ T).2.2).pos k = T.pos k
    by_cases hk : k.val < r
    · have hk' : k.val < (branchToFun hr μ T).1.1.1.cells.card := by omega
      rw [glue_pos_lt _ _ _ k hk', branchToFun_pos1]
    · have hk' : (branchToFun hr μ T).1.1.1.cells.card ≤ k.val := by omega
      rw [glue_pos_ge _ _ _ k hk', branchToFun_pos2]
      exact congrArg T.pos (Fin.ext (by dsimp; omega))
  right_inv := by
    rintro ⟨ν, T₀, S⟩
    have hfst : (branchToFun hr μ (glue ν.2 T₀ S)).1 = ν := by
      apply Subtype.ext; apply Subtype.ext; apply YoungDiagram.ext
      ext x
      rw [YoungDiagram.mem_cells]
      change x ∈ (glue ν.2 T₀ S).prefixDiag r ↔ x ∈ ν.1.1.cells
      rw [SYT.mem_prefixDiag]
      constructor
      · rintro ⟨k, hkr, rfl⟩
        rw [glue_pos_lt ν.2 T₀ S k (by rw [ν.1.2]; exact hkr)]
        exact (T₀.toEquiv _).2
      · intro hx
        let j := T₀.toEquiv.symm ⟨x, hx⟩
        have hj : j.val < r := lt_of_lt_of_eq j.isLt ν.1.2
        refine ⟨⟨j.val, by rw [μ.2]; omega⟩, hj, ?_⟩
        rw [glue_pos_lt ν.2 T₀ S _ j.isLt]
        change (T₀.toEquiv (T₀.toEquiv.symm _)).1 = x; simp
    refine Sigma.ext hfst ?_
    have hheq : ∀ (a b : { ν : YDiag r // ν.1 ≤ μ.1 }) (h : a = b)
        (p₁ : SYT a.1.1 × SkewSYT a.1.1 μ.1) (p₂ : SYT b.1.1 × SkewSYT b.1.1 μ.1),
        (∀ k (h1 : k < a.1.1.cells.card) (h2 : k < b.1.1.cells.card), p₁.1.pos ⟨k, h1⟩ = p₂.1.pos ⟨k, h2⟩) →
        (∀ k (h1 : k < (μ.1.cells \ a.1.1.cells).card) (h2 : k < (μ.1.cells \ b.1.1.cells).card),
          p₁.2.pos ⟨k, h1⟩ = p₂.2.pos ⟨k, h2⟩) →
        HEq p₁ p₂ := by
      intro a b h p₁ p₂ h1 h2
      subst h
      apply heq_of_eq
      refine Prod.ext (SYT.ext (Equiv.ext fun k => Subtype.ext (h1 k.val k.isLt k.isLt)))
        (SkewSYT.ext (Equiv.ext fun k => Subtype.ext (h2 k.val k.isLt k.isLt)))
    refine hheq _ _ hfst _ _ ?_ ?_
    · intro k h1 h2
      rw [branchToFun_pos1 hr μ (glue ν.2 T₀ S) ⟨k, h1⟩, glue_pos_lt ν.2 T₀ S _ h2]
    · intro k h1 h2
      rw [branchToFun_pos2 hr μ (glue ν.2 T₀ S) ⟨k, h1⟩, glue_pos_ge ν.2 T₀ S _ (by rw [ν.1.2]; omega)]
      exact congrArg S.pos (Fin.ext (by dsimp only; rw [ν.1.2]; omega))

/-! ## Prefix and Suffix Permutations Under Branching -/

/-- Embed `Perm (Fin r)` into `Perm (Fin N)` acting on `[0, r)` and fixing `[r, N)`. -/
def embedLeft {N r : ℕ} (hr : r ≤ N) (σ : Perm (Fin r)) : Perm (Fin N) where
  toFun k := if h : k.val < r then ⟨(σ ⟨k.val, h⟩).val, by omega⟩ else k
  invFun k := if h : k.val < r then ⟨(σ⁻¹ ⟨k.val, h⟩).val, by omega⟩ else k
  left_inv k := by
    by_cases h : k.val < r
    · have h2 : (σ ⟨k.val, h⟩).val < r := (σ ⟨k.val, h⟩).isLt
      simp only [dite_eq_left h, dite_eq_left h2]
      exact Fin.ext (by simpa using congrArg Fin.val (σ.symm_apply_apply ⟨k.val, h⟩))
    · simp [h]
  right_inv k := by
    by_cases h : k.val < r
    · have h2 : (σ⁻¹ ⟨k.val, h⟩).val < r := (σ⁻¹ ⟨k.val, h⟩).isLt
      simp only [dite_eq_left h, dite_eq_left h2]
      exact Fin.ext (by simpa using congrArg Fin.val (σ.apply_symm_apply ⟨k.val, h⟩))
    · simp [h]

/-- Embed `Perm (Fin m)` into `Perm (Fin N)` acting on `[r, r + m)` and fixing `[0, r)`. -/
def embedRight {N r m : ℕ} (hrm : r + m = N) (σ : Perm (Fin m)) : Perm (Fin N) where
  toFun k := if h : r ≤ k.val then ⟨r + (σ ⟨k.val - r, by omega⟩).val, by omega⟩ else k
  invFun k := if h : r ≤ k.val then ⟨r + (σ⁻¹ ⟨k.val - r, by omega⟩).val, by omega⟩ else k
  left_inv k := by
    by_cases h : r ≤ k.val
    · have hge : r ≤ r + (σ ⟨k.val - r, by omega⟩).val := by omega
      simp only [dite_eq_left h, dite_eq_left hge]
      apply Fin.ext; dsimp only
      have hsub : (⟨r + (σ ⟨k.val - r, by omega⟩).val - r, by omega⟩ : Fin m) = σ ⟨k.val - r, by omega⟩ :=
        Fin.ext (Nat.add_sub_cancel_left _ _)
      rw [hsub, Equiv.symm_apply_apply]; dsimp; omega
    · simp [h]
  right_inv k := by
    by_cases h : r ≤ k.val
    · have hge : r ≤ r + (σ⁻¹ ⟨k.val - r, by omega⟩).val := by omega
      simp only [dite_eq_left h, dite_eq_left hge]
      apply Fin.ext; dsimp only
      have hsub : (⟨r + (σ⁻¹ ⟨k.val - r, by omega⟩).val - r, by omega⟩ : Fin m) = σ⁻¹ ⟨k.val - r, by omega⟩ :=
        Fin.ext (Nat.add_sub_cancel_left _ _)
      rw [hsub, Equiv.apply_symm_apply]; dsimp; omega
    · simp [h]

theorem embedLeft_mul {N r : ℕ} (hr : r ≤ N) (σ τ : Perm (Fin r)) :
    embedLeft hr (σ * τ) = embedLeft hr σ * embedLeft hr τ := by
  ext k
  by_cases h : k.val < r
  · have h2 : (τ ⟨k.val, h⟩).val < r := (τ ⟨k.val, h⟩).isLt
    simp only [embedLeft, Equiv.coe_fn_mk, Perm.mul_apply, dite_eq_left h, dite_eq_left h2]
    rfl
  · simp [embedLeft, h]

theorem embedRight_mul {N r m : ℕ} (hrm : r + m = N) (σ τ : Perm (Fin m)) :
    embedRight hrm (σ * τ) = embedRight hrm σ * embedRight hrm τ := by
  ext k
  by_cases h : r ≤ k.val
  · have hge : r ≤ r + (τ ⟨k.val - r, by omega⟩).val := by omega
    simp only [embedRight, Equiv.coe_fn_mk, Perm.mul_apply, dite_eq_left h, dite_eq_left hge]
    congr 1
    exact congrArg (fun x => (σ x).val) (Fin.ext (by simp))
  · simp [embedRight, h]

theorem embedLeft_adjSwap {N r : ℕ} (hr : r ≤ N) (i : ℕ) (hi : i + 1 < r) :
    embedLeft hr (adjSwap i hi) = adjSwap i (by omega) := by
  ext k
  by_cases h : k.val < r
  · have hcoe : (embedLeft hr (adjSwap i hi) k).val = (adjSwap i hi ⟨k.val, h⟩).val := by
      simp [embedLeft, h]
    rw [hcoe]; unfold adjSwap
    by_cases h1 : k.val = i
    · have e1 : (⟨k.val, h⟩ : Fin r) = ⟨i, by omega⟩ := Fin.ext h1
      have e2 : k = ⟨i, by omega⟩ := Fin.ext h1
      have hL : (swap (⟨i, by omega⟩ : Fin r) ⟨i + 1, hi⟩ ⟨k.val, h⟩).val = i + 1 := by rw [e1]; simp
      have hR : (swap (⟨i, by omega⟩ : Fin N) ⟨i + 1, by omega⟩ k).val = i + 1 := by rw [e2]; simp
      exact hL.trans hR.symm
    · by_cases h2 : k.val = i + 1
      · have e1 : (⟨k.val, h⟩ : Fin r) = ⟨i + 1, hi⟩ := Fin.ext h2
        have e2 : k = ⟨i + 1, by omega⟩ := Fin.ext h2
        have hL : (swap (⟨i, by omega⟩ : Fin r) ⟨i + 1, hi⟩ ⟨k.val, h⟩).val = i := by rw [e1]; simp
        have hR : (swap (⟨i, by omega⟩ : Fin N) ⟨i + 1, by omega⟩ k).val = i := by rw [e2]; simp
        exact hL.trans hR.symm
      · have ha1 : (⟨k.val, h⟩ : Fin r) ≠ ⟨i, by omega⟩ := fun e => h1 (by simpa using congrArg Fin.val e)
        have ha2 : (⟨k.val, h⟩ : Fin r) ≠ ⟨i + 1, hi⟩ := fun e => h2 (by simpa using congrArg Fin.val e)
        have hb1 : k ≠ ⟨i, by omega⟩ := fun e => h1 (congrArg Fin.val e)
        have hb2 : k ≠ ⟨i + 1, by omega⟩ := fun e => h2 (congrArg Fin.val e)
        rw [swap_apply_of_ne_of_ne ha1 ha2, swap_apply_of_ne_of_ne hb1 hb2]
  · have hb1 : k ≠ ⟨i, by omega⟩ := fun e => h (by rw [e]; dsimp; omega)
    have hb2 : k ≠ ⟨i + 1, by omega⟩ := fun e => h (by rw [e]; dsimp; omega)
    simp [embedLeft, h, adjSwap, swap_apply_of_ne_of_ne hb1 hb2]

theorem embedRight_adjSwap {N r m : ℕ} (hrm : r + m = N) (i : ℕ) (hi : i + 1 < m) :
    embedRight hrm (adjSwap i hi) = adjSwap (r + i) (by omega) := by
  ext k
  by_cases h : r ≤ k.val
  · have hcoe : (embedRight hrm (adjSwap i hi) k).val = r + (adjSwap i hi ⟨k.val - r, by omega⟩).val := by
      simp [embedRight, h]
    rw [hcoe]; unfold adjSwap
    by_cases h1 : k.val = r + i
    · have e1 : (⟨k.val - r, by omega⟩ : Fin m) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
      have e2 : k = ⟨r + i, by omega⟩ := Fin.ext h1
      have hL : r + (swap (⟨i, by omega⟩ : Fin m) ⟨i + 1, hi⟩ ⟨k.val - r, by omega⟩).val = r + i + 1 := by
        rw [e1]; simp; omega
      have hR : (swap (⟨r + i, by omega⟩ : Fin N) ⟨r + i + 1, by omega⟩ k).val = r + i + 1 := by
        rw [e2]; simp
      exact hL.trans hR.symm
    · by_cases h2 : k.val = r + i + 1
      · have e1 : (⟨k.val - r, by omega⟩ : Fin m) = ⟨i + 1, hi⟩ := Fin.ext (by dsimp; omega)
        have e2 : k = ⟨r + i + 1, by omega⟩ := Fin.ext h2
        have hL : r + (swap (⟨i, by omega⟩ : Fin m) ⟨i + 1, hi⟩ ⟨k.val - r, by omega⟩).val = r + i := by
          rw [e1]; simp
        have hR : (swap (⟨r + i, by omega⟩ : Fin N) ⟨r + i + 1, by omega⟩ k).val = r + i := by
          rw [e2]; simp
        exact hL.trans hR.symm
      · have ha1 : (⟨k.val - r, by omega⟩ : Fin m) ≠ ⟨i, by omega⟩ := fun e => h1 (by have := congrArg Fin.val e; dsimp at this; omega)
        have ha2 : (⟨k.val - r, by omega⟩ : Fin m) ≠ ⟨i + 1, hi⟩ := fun e => h2 (by have := congrArg Fin.val e; dsimp at this; omega)
        have hb1 : k ≠ ⟨r + i, by omega⟩ := fun e => h1 (congrArg Fin.val e)
        have hb2 : k ≠ ⟨r + i + 1, by omega⟩ := fun e => h2 (congrArg Fin.val e)
        rw [swap_apply_of_ne_of_ne ha1 ha2, swap_apply_of_ne_of_ne hb1 hb2]
        dsimp only; omega
  · have hb1 : k ≠ ⟨r + i, by omega⟩ := fun e => h (by rw [e]; dsimp; omega)
    have hb2 : k ≠ ⟨r + i + 1, by omega⟩ := fun e => h (by rw [e]; dsimp; omega)
    simp [embedRight, h, adjSwap, swap_apply_of_ne_of_ne hb1 hb2]

private theorem yMatN_embedLeft_adjSwap_glue {N r : ℕ} (hr : r ≤ N) (μ : YDiag N)
    (i : ℕ) (hi : i + 1 < r)
    (ν₁ ν₂ : YDiag r) (hν₁ : ν₁.1 ≤ μ.1) (hν₂ : ν₂.1 ≤ μ.1)
    (T₁ : SYT ν₁.1) (T₂ : SYT ν₂.1) (S₁ : SkewSYT ν₁.1 μ.1) (S₂ : SkewSYT ν₂.1 μ.1) :
    yMatN μ (embedLeft hr (adjSwap i hi)) (glue hν₁ T₁ S₁) (glue hν₂ T₂ S₂) =
      if h : ν₁ = ν₂ then
        if S₁ = h ▸ S₂ then yMatN ν₁ (adjSwap i hi) T₁ (h ▸ T₂) else 0
      else 0 := by
  have hiμ : i + 1 < μ.1.cells.card := by rw [μ.2]; omega
  have hiν : i + 1 < ν₁.1.cells.card := by rw [ν₁.2]; exact hi
  rw [embedLeft_adjSwap hr i hi]
  have hmatμ : yMatN μ (adjSwap i (by omega)) = adjMat μ.1 i hiμ := by
    unfold yMatN adjSwap; rw [permCongr_swap]; exact yMat_adjSwap μ.1 i hiμ
  have hmatν : yMatN ν₁ (adjSwap i hi) = adjMat ν₁.1 i hiν := by
    unfold yMatN adjSwap; rw [permCongr_swap]; exact yMat_adjSwap ν₁.1 i hiν
  rw [hmatμ, hmatν]
  have hdist : (glue hν₁ T₁ S₁).axialDist i hiμ = T₁.axialDist i hiν := by
    unfold SYT.axialDist SYT.content
    rw [glue_pos_lt hν₁ T₁ S₁ ⟨i + 1, hiμ⟩ hiν,
      glue_pos_lt hν₁ T₁ S₁ ⟨i, by omega⟩ (by omega)]
  have hsw_iff : (glue hν₂ T₂ S₂).toEquiv = (adjSwap i hiμ).trans (glue hν₁ T₁ S₁).toEquiv ↔
      ∃ h : ν₁ = ν₂, S₁ = h ▸ S₂ ∧ (h ▸ T₂).toEquiv = (adjSwap i hiν).trans T₁.toEquiv := by
    constructor
    · intro heq
      have hpos : ∀ k : Fin μ.1.cells.card, (glue hν₂ T₂ S₂).pos k =
          (glue hν₁ T₁ S₁).pos (adjSwap i hiμ k) := fun k => by unfold SYT.pos; rw [heq]; rfl
      have hνeq : ν₁ = ν₂ := by
        apply Subtype.ext; apply YoungDiagram.ext; ext x
        have hmem : ∀ (ν : YDiag r) (hν : ν.1 ≤ μ.1) (T : SYT ν.1) (S : SkewSYT ν.1 μ.1),
            x ∈ ν.1.cells ↔ ∃ k : Fin μ.1.cells.card, k.val < r ∧ (glue hν T S).pos k = x := by
          intro ν hν T S; constructor
          · intro hx
            let j := T.toEquiv.symm ⟨x, hx⟩
            have hj : j.val < r := lt_of_lt_of_eq j.isLt ν.2
            refine ⟨⟨j.val, by rw [μ.2]; omega⟩, hj, ?_⟩
            rw [glue_pos_lt hν T S _ j.isLt]; change (T.toEquiv (T.toEquiv.symm _)).1 = x; simp
          · rintro ⟨k, hkr, rfl⟩
            rw [glue_pos_lt hν T S _ (by rw [ν.2]; exact hkr)]; exact (T.toEquiv _).2
        rw [hmem ν₁ hν₁ T₁ S₁, hmem ν₂ hν₂ T₂ S₂]
        constructor <;> rintro ⟨k, hkr, rfl⟩
        · refine ⟨adjSwap i hiμ k, ?_, by rw [hpos]; simp [adjSwap]⟩
          unfold adjSwap; by_cases h1 : k = ⟨i, by omega⟩
          · rw [h1]; simp; omega
          · by_cases h2 : k = ⟨i + 1, hiμ⟩
            · rw [h2]; simp; omega
            · rw [swap_apply_of_ne_of_ne h1 h2]; exact hkr
        · refine ⟨adjSwap i hiμ k, ?_, (hpos k).symm⟩
          unfold adjSwap; by_cases h1 : k = ⟨i, by omega⟩
          · rw [h1]; simp; omega
          · by_cases h2 : k = ⟨i + 1, hiμ⟩
            · rw [h2]; simp; omega
            · rw [swap_apply_of_ne_of_ne h1 h2]; exact hkr
      subst hνeq
      refine ⟨rfl, ?_, ?_⟩
      · apply SkewSYT.ext; refine Equiv.ext fun k => Subtype.ext ?_
        have hkge : ν₁.1.cells.card ≤ r + k.val := by rw [ν₁.2]; omega
        have hcd : (μ.1.cells \ ν₁.1.cells).card = N - r := by
          rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hν₁), μ.2, ν₁.2]
        have hltμ : r + k.val < μ.1.cells.card := by have := lt_of_lt_of_eq k.isLt hcd; rw [μ.2]; omega
        have h1 := hpos ⟨r + k.val, hltμ⟩
        have hfix : adjSwap i hiμ ⟨r + k.val, hltμ⟩ = ⟨r + k.val, hltμ⟩ :=
          swap_apply_of_ne_of_ne (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
            (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
        rw [hfix, glue_pos_ge hν₁ T₂ S₂ _ hkge, glue_pos_ge hν₁ T₁ S₁ _ hkge] at h1
        have hk_eq : (⟨r + k.val - ν₁.1.cells.card, by
          rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hν₁)]; omega⟩ :
          Fin (μ.1.cells \ ν₁.1.cells).card) = k := Fin.ext (by dsimp; rw [ν₁.2]; omega)
        rw [hk_eq] at h1
        exact h1.symm
      · refine Equiv.ext fun k => Subtype.ext ?_
        have hklt : k.val < r := lt_of_lt_of_eq k.isLt ν₁.2
        have hltμ : k.val < μ.1.cells.card := by rw [μ.2]; omega
        have h1 := hpos ⟨k.val, hltμ⟩
        rw [glue_pos_lt hν₁ T₂ S₂ _ k.isLt] at h1
        have hsw_lt : (adjSwap i hiμ ⟨k.val, hltμ⟩).val < ν₁.1.cells.card := by
          unfold adjSwap
          by_cases h1' : (⟨k.val, hltμ⟩ : Fin μ.1.cells.card) = ⟨i, by omega⟩
          · rw [h1']; simp; exact hiν
          · by_cases h2' : (⟨k.val, hltμ⟩ : Fin μ.1.cells.card) = ⟨i + 1, hiμ⟩
            · rw [h2']; simp; omega
            · rw [swap_apply_of_ne_of_ne h1' h2']; exact k.isLt
        rw [glue_pos_lt hν₁ T₁ S₁ _ hsw_lt] at h1
        have hsw_eq : (⟨(adjSwap i hiμ ⟨k.val, hltμ⟩).val, hsw_lt⟩ : Fin ν₁.1.cells.card) = adjSwap i hiν k := by
          apply Fin.ext; dsimp only; unfold adjSwap
          by_cases hk1 : k.val = i
          · have e1 : (⟨k.val, hltμ⟩ : Fin μ.1.cells.card) = ⟨i, by omega⟩ := Fin.ext hk1
            have e2 : k = ⟨i, by omega⟩ := Fin.ext hk1
            rw [e1, e2]; simp
          · by_cases hk2 : k.val = i + 1
            · have e1 : (⟨k.val, hltμ⟩ : Fin μ.1.cells.card) = ⟨i + 1, hiμ⟩ := Fin.ext hk2
              have e2 : k = ⟨i + 1, hiν⟩ := Fin.ext hk2
              rw [e1, e2]; simp
            · have ha1 : (⟨k.val, hltμ⟩ : Fin μ.1.cells.card) ≠ ⟨i, by omega⟩ := fun e => hk1 (by simpa using congrArg Fin.val e)
              have ha2 : (⟨k.val, hltμ⟩ : Fin μ.1.cells.card) ≠ ⟨i + 1, hiμ⟩ := fun e => hk2 (by simpa using congrArg Fin.val e)
              have hb1 : k ≠ ⟨i, by omega⟩ := fun e => hk1 (congrArg Fin.val e)
              have hb2 : k ≠ ⟨i + 1, hiν⟩ := fun e => hk2 (congrArg Fin.val e)
              rw [swap_apply_of_ne_of_ne ha1 ha2, swap_apply_of_ne_of_ne hb1 hb2]
        rw [hsw_eq] at h1
        exact h1
    · rintro ⟨rfl, rfl, hT⟩
      refine Equiv.ext fun k => Subtype.ext ?_
      change (glue hν₁ T₂ S₁).pos k = (glue hν₁ T₁ S₁).pos (adjSwap i hiμ k)
      by_cases hk : k.val < ν₁.1.cells.card
      · have hsw_lt : (adjSwap i hiμ k).val < ν₁.1.cells.card := by
          unfold adjSwap; by_cases h1 : k = ⟨i, by omega⟩
          · rw [h1]; simp; exact hiν
          · by_cases h2 : k = ⟨i + 1, hiμ⟩
            · rw [h2]; simp; omega
            · rw [swap_apply_of_ne_of_ne h1 h2]; exact hk
        rw [glue_pos_lt hν₁ T₂ S₁ k hk, glue_pos_lt hν₁ T₁ S₁ _ hsw_lt]
        have hsw_eq : (⟨(adjSwap i hiμ k).val, hsw_lt⟩ : Fin ν₁.1.cells.card) = adjSwap i hiν ⟨k.val, hk⟩ := by
          apply Fin.ext; dsimp only; unfold adjSwap
          by_cases hk1 : k.val = i
          · have e1 : k = ⟨i, by omega⟩ := Fin.ext hk1
            have e2 : (⟨k.val, hk⟩ : Fin ν₁.1.cells.card) = ⟨i, by omega⟩ := Fin.ext hk1
            rw [e1, e2]; simp
          · by_cases hk2 : k.val = i + 1
            · have e1 : k = ⟨i + 1, hiμ⟩ := Fin.ext hk2
              have e2 : (⟨k.val, hk⟩ : Fin ν₁.1.cells.card) = ⟨i + 1, hiν⟩ := Fin.ext hk2
              rw [e1, e2]; simp
            · have ha1 : k ≠ ⟨i, by omega⟩ := fun e => hk1 (congrArg Fin.val e)
              have ha2 : k ≠ ⟨i + 1, hiμ⟩ := fun e => hk2 (congrArg Fin.val e)
              have hb1 : (⟨k.val, hk⟩ : Fin ν₁.1.cells.card) ≠ ⟨i, by omega⟩ := fun e => hk1 (by simpa using congrArg Fin.val e)
              have hb2 : (⟨k.val, hk⟩ : Fin ν₁.1.cells.card) ≠ ⟨i + 1, hiν⟩ := fun e => hk2 (by simpa using congrArg Fin.val e)
              rw [swap_apply_of_ne_of_ne ha1 ha2, swap_apply_of_ne_of_ne hb1 hb2]
        rw [hsw_eq]; unfold SYT.pos; rw [hT]; rfl
      · have hfix : adjSwap i hiμ k = k :=
          swap_apply_of_ne_of_ne (by intro e; apply hk; rw [e]; dsimp; omega)
            (by intro e; apply hk; rw [e]; dsimp; omega)
        rw [hfix, glue_pos_ge hν₁ T₂ S₁ k (not_lt.mp hk), glue_pos_ge hν₁ T₁ S₁ k (not_lt.mp hk)]
  unfold adjMat
  rw [hdist]
  by_cases hν : ν₁ = ν₂
  · subst hν; rw [dite_eq_left rfl]
    by_cases hS : S₁ = S₂
    · subst hS; rw [ite_eq_left rfl]
      have heq_iff : glue hν₁ T₂ S₁ = glue hν₁ T₁ S₁ ↔ T₂ = T₁ := by
        constructor
        · intro h
          have hinj := (branchEquiv hr μ).symm.injective h
          exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hinj).2)).1
        · intro h; subst h; rfl
      have hsw_iff' : (glue hν₁ T₂ S₁).toEquiv = (adjSwap i hiμ).trans (glue hν₁ T₁ S₁).toEquiv ↔
          T₂.toEquiv = (adjSwap i hiν).trans T₁.toEquiv := by
        rw [hsw_iff]; simp
      simp only [heq_iff, hsw_iff']
    · rw [ite_eq_right hS]
      have hne1 : glue hν₁ T₂ S₂ ≠ glue hν₁ T₁ S₁ := fun h => by
        have hinj := (branchEquiv hr μ).symm.injective h
        exact hS (eq_of_heq (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hinj).2)).2).symm
      have hne2 : (glue hν₁ T₂ S₂).toEquiv ≠ (adjSwap i hiμ).trans (glue hν₁ T₁ S₁).toEquiv := fun h => by
        obtain ⟨_, hS', _⟩ := hsw_iff.mp h; exact hS hS'
      rw [ite_eq_right hne1, ite_eq_right hne2]
  · rw [dite_eq_right hν]
    have hne1 : glue hν₂ T₂ S₂ ≠ glue hν₁ T₁ S₁ := fun h => by
      have hinj := (branchEquiv hr μ).symm.injective h
      exact hν (congrArg Subtype.val (Sigma.mk.inj hinj).1).symm
    have hne2 : (glue hν₂ T₂ S₂).toEquiv ≠ (adjSwap i hiμ).trans (glue hν₁ T₁ S₁).toEquiv := fun h => by
      obtain ⟨hν', _, _⟩ := hsw_iff.mp h; exact hν hν'
    rw [ite_eq_right hne1, ite_eq_right hne2]

/-- **Branching block action of `embedLeft`**: on `glue hν T₀ S`, `yMatN μ (embedLeft hr σ)`
preserves `ν` and `S`, and acts on `T₀` via `yMatN ν σ`! -/
theorem yMatN_embedLeft_glue {N r : ℕ} (hr : r ≤ N) (μ : YDiag N) (σ : Perm (Fin r))
    (ν₁ ν₂ : YDiag r) (hν₁ : ν₁.1 ≤ μ.1) (hν₂ : ν₂.1 ≤ μ.1)
    (T₁ : SYT ν₁.1) (T₂ : SYT ν₂.1) (S₁ : SkewSYT ν₁.1 μ.1) (S₂ : SkewSYT ν₂.1 μ.1) :
    yMatN μ (embedLeft hr σ) (glue hν₁ T₁ S₁) (glue hν₂ T₂ S₂) =
      if h : ν₁ = ν₂ then
        if S₁ = h ▸ S₂ then yMatN ν₁ σ T₁ (h ▸ T₂) else 0
      else 0 := by
  refine perm_induction_adjSwap
    (P := fun σ => ∀ (ν₁ ν₂ : YDiag r) (hν₁ : ν₁.1 ≤ μ.1) (hν₂ : ν₂.1 ≤ μ.1)
      (T₁ : SYT ν₁.1) (T₂ : SYT ν₂.1) (S₁ : SkewSYT ν₁.1 μ.1) (S₂ : SkewSYT ν₂.1 μ.1),
      yMatN μ (embedLeft hr σ) (glue hν₁ T₁ S₁) (glue hν₂ T₂ S₂) =
        if h : ν₁ = ν₂ then if S₁ = h ▸ S₂ then yMatN ν₁ σ T₁ (h ▸ T₂) else 0 else 0)
    ?_ ?_ σ ν₁ ν₂ hν₁ hν₂ T₁ T₂ S₁ S₂
  · intro ν₁ ν₂ hν₁ hν₂ T₁ T₂ S₁ S₂
    have h1 : embedLeft hr (1 : Perm (Fin r)) = 1 := by ext k; by_cases h : k.val < r <;> simp [embedLeft, h]
    rw [h1, yMatN_one, yMatN_one]
    by_cases hν : ν₁ = ν₂
    · subst hν; rw [dite_eq_left rfl]
      by_cases hS : S₁ = S₂
      · subst hS; rw [ite_eq_left rfl]
        by_cases hT : T₁ = T₂
        · subst hT; simp
        · rw [Matrix.one_apply_ne hT, Matrix.one_apply_ne]
          intro heq
          have hinj := (branchEquiv hr μ).symm.injective heq
          exact hT (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hinj).2)).1
      · rw [ite_eq_right hS, Matrix.one_apply_ne]
        intro heq
        have hinj := (branchEquiv hr μ).symm.injective heq
        exact hS (eq_of_heq (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hinj).2)).2)
    · rw [dite_eq_right hν, Matrix.one_apply_ne]
      intro heq
      have hinj := (branchEquiv hr μ).symm.injective heq
      exact hν (congrArg Subtype.val (Sigma.mk.inj hinj).1)
  · intro i hi ρ ih ν₁ ν₂ hν₁ hν₂ T₁ T₂ S₁ S₂
    rw [embedLeft_mul, yMatN_mul, Matrix.mul_apply]
    have hsum := Fintype.sum_equiv (branchEquiv hr μ) _
      (fun x => yMatN μ (embedLeft hr (adjSwap i hi)) (glue hν₁ T₁ S₁) (glue x.1.2 x.2.1 x.2.2) *
        yMatN μ (embedLeft hr ρ) (glue x.1.2 x.2.1 x.2.2) (glue hν₂ T₂ S₂))
      (fun U => by
        have hinv : glue (branchEquiv hr μ U).1.2 (branchEquiv hr μ U).2.1 (branchEquiv hr μ U).2.2 = U :=
          (branchEquiv hr μ).left_inv U
        rw [hinv])
    rw [hsum, Fintype.sum_sigma]
    rw [Finset.sum_eq_single (⟨ν₁, hν₁⟩ : { ν : YDiag r // ν.1 ≤ μ.1 })]
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_eq_single S₁]
      · by_cases hν : ν₁ = ν₂
        · subst hν; rw [dite_eq_left rfl]
          by_cases hS : S₁ = S₂
          · subst hS; rw [ite_eq_left rfl, yMatN_mul, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun T' _ => ?_
            rw [yMatN_embedLeft_adjSwap_glue hr μ i hi ν₁ ν₁ hν₁ hν₁ T₁ T' S₁ S₁,
              ih ν₁ ν₁ hν₁ hν₁ T' T₂ S₁ S₁]
            simp
          · rw [ite_eq_right hS]
            refine Finset.sum_eq_zero fun T' _ => ?_
            rw [ih ν₁ ν₁ hν₁ hν₁ T' T₂ S₁ S₂]; simp [hS]
        · rw [dite_eq_right hν]
          refine Finset.sum_eq_zero fun T' _ => ?_
          rw [ih ν₁ ν₂ hν₁ hν₂ T' T₂ S₁ S₂]; simp [hν]
      · intro S' _ hS'
        refine Finset.sum_eq_zero fun T' _ => ?_
        rw [yMatN_embedLeft_adjSwap_glue hr μ i hi ν₁ ν₁ hν₁ hν₁ T₁ T' S₁ S']; simp [Ne.symm hS']
      · intro hn; exact (hn (Finset.mem_univ _)).elim
    · rintro ⟨ν', hν'⟩ _ hne
      refine Finset.sum_eq_zero fun ⟨T', S'⟩ _ => ?_
      have hνne : ν₁ ≠ ν' := fun e => hne (Subtype.ext e.symm)
      rw [yMatN_embedLeft_adjSwap_glue hr μ i hi ν₁ ν' hν₁ hν' T₁ T' S₁ S']; simp [hνne]
    · intro hn; exact (hn (Finset.mem_univ _)).elim

/-- **Scalar action of symmetric functions of suffix Jucys-Murphy elements** (Section 4):
on any `(ν, S)` block (`T = glue ν T₀ S`), `∑_{k ≥ r} g(L_k / p)` is diagonal with constant
eigenvalue `∑_{x ∈ μ \ ν} g(cellContent x / p)`. -/
theorem suffix_jm_sum_eq_strip {N r : ℕ} (hr : r ≤ N) (μ : YDiag N)
    (ν : { ν : YDiag r // ν.1 ≤ μ.1 }) (T₀ : SYT ν.1.1) (S : SkewSYT ν.1.1 μ.1)
    (g : ℤ → ℂ) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin N => r ≤ k.val),
      g ((glue ν.2 T₀ S).content (finCongr μ.2.symm k)) =
    ∑ x ∈ μ.1.cells \ ν.1.1.cells, g (cellContent x) := by
  have hcard : (μ.1.cells \ ν.1.1.cells).card = N - r := by
    rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr ν.2), μ.2, ν.1.2]
  refine Finset.sum_bij (fun k hk => S.pos ⟨k.val - r, by have := k.isLt; have := (Finset.mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_ ?_
  · intro k hk; exact S.pos_mem _
  · intro a ha b hb heq
    have := congrArg Fin.val (S.pos_injective heq); dsimp at this
    have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
    exact Fin.ext (by omega)
  · intro x hx
    let j := S.toEquiv.symm ⟨x, hx⟩
    refine ⟨⟨r + j.val, by have := j.isLt; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
    have hj : (⟨r + j.val - r, by omega⟩ : Fin (μ.1.cells \ ν.1.1.cells).card) = j := Fin.ext (by dsimp; omega)
    rw [hj]; unfold SkewSYT.pos; simp [j]
  · intro k hk
    have hkge : ν.1.1.cells.card ≤ (finCongr μ.2.symm k).val := by simp [ν.1.2, (Finset.mem_filter.mp hk).2]
    unfold SYT.content
    rw [glue_pos_ge ν.2 T₀ S _ hkge]
    exact congrArg (fun p => g (cellContent p)) (congrArg S.pos (Fin.ext (by simp [ν.1.2])))

end SkewSYT

export SkewSYT (glue glue_pos_lt glue_pos_ge branchEquiv embedLeft embedRight embedLeft_mul
  embedRight_mul embedLeft_adjSwap embedRight_adjSwap yMatN_embedLeft_glue suffix_jm_sum_eq_strip)

/-! ## Horizontal and Vertical Pieri Rules on `SkewSYT ν μ` -/

section PieriRules

private theorem adjSwap_lt_of_ne_pair {m i : ℕ} (hi : i + 1 < m) {a b : Fin m}
    (hab : a < b) (hne : ¬ (a = ⟨i, by omega⟩ ∧ b = ⟨i + 1, hi⟩)) :
    adjSwap i hi a < adjSwap i hi b := by
  have hlt := Fin.lt_def.mp hab
  unfold adjSwap
  by_cases ha1 : a = ⟨i, by omega⟩
  · have hb1 : b ≠ ⟨i, by omega⟩ := fun e => by rw [ha1, e] at hlt; omega
    have hb2 : b ≠ ⟨i + 1, hi⟩ := fun e => hne ⟨ha1, e⟩
    rw [ha1, swap_apply_left, swap_apply_of_ne_of_ne hb1 hb2]
    rw [ha1] at hlt; have hbne : b.val ≠ i + 1 := fun e => hb2 (Fin.ext e)
    exact Fin.lt_def.mpr (by dsimp at hlt ⊢; omega)
  · by_cases ha2 : a = ⟨i + 1, hi⟩
    · have hb1 : b ≠ ⟨i, by omega⟩ := fun e => by rw [ha2, e] at hlt; dsimp at hlt; omega
      have hb2 : b ≠ ⟨i + 1, hi⟩ := fun e => by rw [ha2, e] at hlt; omega
      rw [ha2, swap_apply_right, swap_apply_of_ne_of_ne hb1 hb2]
      rw [ha2] at hlt
      exact Fin.lt_def.mpr (by dsimp at hlt ⊢; omega)
    · rw [swap_apply_of_ne_of_ne ha1 ha2]
      by_cases hb1 : b = ⟨i, by omega⟩
      · rw [hb1, swap_apply_left]; rw [hb1] at hlt; exact Fin.lt_def.mpr (by dsimp at hlt ⊢; omega)
      · by_cases hb2 : b = ⟨i + 1, hi⟩
        · rw [hb2, swap_apply_right]; rw [hb2] at hlt
          have hane : a.val ≠ i := fun e => ha1 (Fin.ext e)
          exact Fin.lt_def.mpr (by dsimp at hlt ⊢; omega)
        · rw [swap_apply_of_ne_of_ne hb1 hb2]; exact hab

private theorem adjSwap_order_flip {m i : ℕ} (hi : i + 1 < m) {a b : Fin m}
    (hba : b < a) (hlt : adjSwap i hi a < adjSwap i hi b) :
    adjSwap i hi a = ⟨i, by omega⟩ ∧ adjSwap i hi b = ⟨i + 1, hi⟩ := by
  by_contra hnot
  have hne : ¬ (b = ⟨i, by omega⟩ ∧ a = ⟨i + 1, hi⟩) := by
    rintro ⟨hb, ha⟩; apply hnot; rw [hb, ha]; simp [adjSwap]
  exact lt_asymm hlt (adjSwap_lt_of_ne_pair hi hba hne)

/-- Adjacent-swap matrix on `SkewSYT ν μ` (matching `adjMat μ (r + i)` on the suffix block). -/
def skewAdjMat {ν μ : YoungDiagram} (i : ℕ) (hi : i + 1 < (μ.cells \ ν.cells).card) :
    Matrix (SkewSYT ν μ) (SkewSYT ν μ) ℂ := fun S₁ S₂ =>
  if S₂ = S₁ then (((1 : ℝ) / (S₁.axialDist i hi : ℝ)) : ℂ)
  else if S₂.toEquiv = (adjSwap i hi).trans S₁.toEquiv then ((offAmp (S₁.axialDist i hi) : ℝ) : ℂ)
  else 0

theorem yMatN_embedRight_adjSwap_glue {N r m : ℕ} (hrm : r + m = N) (μ : YDiag N)
    (ν : YDiag r) (hν : ν.1 ≤ μ.1) (i : ℕ) (hi : i + 1 < m)
    (T₀ : SYT ν.1) (S₁ S₂ : SkewSYT ν.1 μ.1) :
    yMatN μ (embedRight hrm (adjSwap i hi)) (glue hν T₀ S₁) (glue hν T₀ S₂) =
      skewAdjMat i
        (by rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hν), μ.2, ν.2]; omega)
        S₁ S₂ := by
  have hr : r ≤ N := by omega
  have hiμ : r + i + 1 < μ.1.cells.card := by rw [μ.2]; omega
  have him : i + 1 < (μ.1.cells \ ν.1.cells).card := by
    rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hν), μ.2, ν.2]; omega
  rw [embedRight_adjSwap hrm i hi]
  have hmatμ : yMatN μ (adjSwap (r + i) (by omega)) = adjMat μ.1 (r + i) hiμ := by
    unfold yMatN adjSwap; rw [permCongr_swap]; exact yMat_adjSwap μ.1 (r + i) hiμ
  rw [hmatμ]
  have hdist : (glue hν T₀ S₁).axialDist (r + i) hiμ = S₁.axialDist i him := by
    unfold SYT.axialDist SYT.content SkewSYT.axialDist SkewSYT.content
    rw [glue_pos_ge hν T₀ S₁ ⟨r + i + 1, hiμ⟩ (by rw [ν.2]; omega),
      glue_pos_ge hν T₀ S₁ ⟨r + i, by omega⟩ (by rw [ν.2]; omega)]
    have e1 : (⟨r + i + 1 - ν.1.cells.card, by
      rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hν)]; omega⟩ :
      Fin (μ.1.cells \ ν.1.cells).card) = ⟨i + 1, him⟩ := Fin.ext (by dsimp; rw [ν.2]; omega)
    have e2 : (⟨r + i - ν.1.cells.card, by
      rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hν)]; omega⟩ :
      Fin (μ.1.cells \ ν.1.cells).card) = ⟨i, by omega⟩ := Fin.ext (by dsimp; rw [ν.2]; omega)
    rw [e1, e2]
  have heq_iff : glue hν T₀ S₂ = glue hν T₀ S₁ ↔ S₂ = S₁ := by
    constructor
    · intro h
      have hinj := (branchEquiv hr μ).symm.injective h
      exact eq_of_heq (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hinj).2)).2
    · rintro rfl; rfl
  have hsw_iff : (glue hν T₀ S₂).toEquiv = (adjSwap (r + i) hiμ).trans (glue hν T₀ S₁).toEquiv ↔
      S₂.toEquiv = (adjSwap i him).trans S₁.toEquiv := by
    constructor
    · intro heq
      have hpos : ∀ k : Fin μ.1.cells.card, (glue hν T₀ S₂).pos k =
          (glue hν T₀ S₁).pos (adjSwap (r + i) hiμ k) := fun k => by unfold SYT.pos; rw [heq]; rfl
      refine Equiv.ext fun k => Subtype.ext ?_
      have hcd : (μ.1.cells \ ν.1.cells).card = N - r := by
        rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hν), μ.2, ν.2]
      have hltμ : r + k.val < μ.1.cells.card := by have := lt_of_lt_of_eq k.isLt hcd; rw [μ.2]; omega
      have h1 := hpos ⟨r + k.val, hltμ⟩
      rw [glue_pos_ge hν T₀ S₂ _ (by rw [ν.2]; omega)] at h1
      have hsw_ge : ν.1.cells.card ≤ (adjSwap (r + i) hiμ ⟨r + k.val, hltμ⟩).val := by
        rw [ν.2]; unfold adjSwap
        by_cases hk1 : (⟨r + k.val, hltμ⟩ : Fin μ.1.cells.card) = ⟨r + i, by omega⟩
        · rw [hk1]; simp; omega
        · by_cases hk2 : (⟨r + k.val, hltμ⟩ : Fin μ.1.cells.card) = ⟨r + i + 1, hiμ⟩
          · rw [hk2]; simp; omega
          · rw [swap_apply_of_ne_of_ne hk1 hk2]; dsimp; omega
      rw [glue_pos_ge hν T₀ S₁ _ hsw_ge] at h1
      have e1 : (⟨r + k.val - ν.1.cells.card, by
        rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hν)]; omega⟩ :
        Fin (μ.1.cells \ ν.1.cells).card) = k := Fin.ext (by dsimp; rw [ν.2]; omega)
      have e2 : (⟨(adjSwap (r + i) hiμ ⟨r + k.val, hltμ⟩).val - ν.1.cells.card, by
        rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hν)]; omega⟩ :
        Fin (μ.1.cells \ ν.1.cells).card) = adjSwap i him k := by
        apply Fin.ext; dsimp only; rw [ν.2]; unfold adjSwap
        by_cases hk1 : k.val = i
        · have a1 : (⟨r + k.val, hltμ⟩ : Fin μ.1.cells.card) = ⟨r + i, by omega⟩ := Fin.ext (by dsimp; omega)
          have a2 : k = ⟨i, by omega⟩ := Fin.ext hk1
          rw [a1, a2]; simp; omega
        · by_cases hk2 : k.val = i + 1
          · have a1 : (⟨r + k.val, hltμ⟩ : Fin μ.1.cells.card) = ⟨r + i + 1, hiμ⟩ := Fin.ext (by dsimp; omega)
            have a2 : k = ⟨i + 1, him⟩ := Fin.ext hk2
            rw [a1, a2]; simp
          · have ha1 : (⟨r + k.val, hltμ⟩ : Fin μ.1.cells.card) ≠ ⟨r + i, by omega⟩ := fun e => hk1 (by have := congrArg Fin.val e; dsimp at this; omega)
            have ha2 : (⟨r + k.val, hltμ⟩ : Fin μ.1.cells.card) ≠ ⟨r + i + 1, hiμ⟩ := fun e => hk2 (by have := congrArg Fin.val e; dsimp at this; omega)
            have hb1 : k ≠ ⟨i, by omega⟩ := fun e => hk1 (congrArg Fin.val e)
            have hb2 : k ≠ ⟨i + 1, him⟩ := fun e => hk2 (congrArg Fin.val e)
            rw [swap_apply_of_ne_of_ne ha1 ha2, swap_apply_of_ne_of_ne hb1 hb2]; dsimp; omega
      rw [e1, e2] at h1
      exact h1
    · intro hS
      refine Equiv.ext fun k => Subtype.ext ?_
      change (glue hν T₀ S₂).pos k = (glue hν T₀ S₁).pos (adjSwap (r + i) hiμ k)
      by_cases hk : k.val < ν.1.cells.card
      · have hfix : adjSwap (r + i) hiμ k = k :=
          swap_apply_of_ne_of_ne (by intro e; rw [e] at hk; dsimp at hk; rw [ν.2] at hk; omega)
            (by intro e; rw [e] at hk; dsimp at hk; rw [ν.2] at hk; omega)
        rw [hfix, glue_pos_lt hν T₀ S₂ k hk, glue_pos_lt hν T₀ S₁ k hk]
      · have hkge : ν.1.cells.card ≤ k.val := not_lt.mp hk
        have hsw_ge : ν.1.cells.card ≤ (adjSwap (r + i) hiμ k).val := by
          rw [ν.2] at hkge ⊢; unfold adjSwap
          by_cases hk1 : k = ⟨r + i, by omega⟩
          · rw [hk1]; simp; omega
          · by_cases hk2 : k = ⟨r + i + 1, hiμ⟩
            · rw [hk2]; simp; omega
            · rw [swap_apply_of_ne_of_ne hk1 hk2]; exact hkge
        rw [glue_pos_ge hν T₀ S₂ k hkge, glue_pos_ge hν T₀ S₁ _ hsw_ge]
        have e2 : (⟨(adjSwap (r + i) hiμ k).val - ν.1.cells.card, by
          rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hν)]; omega⟩ :
          Fin (μ.1.cells \ ν.1.cells).card) =
          adjSwap i him ⟨k.val - ν.1.cells.card, by
            rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hν)]; omega⟩ := by
          apply Fin.ext; dsimp only; rw [ν.2] at hkge ⊢; unfold adjSwap
          by_cases hk1 : k.val = r + i
          · have a1 : k = ⟨r + i, by omega⟩ := Fin.ext hk1
            have a2 : (⟨k.val - r, by omega⟩ : Fin (μ.1.cells \ ν.1.cells).card) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [a1, a2]; simp; omega
          · by_cases hk2 : k.val = r + i + 1
            · have a1 : k = ⟨r + i + 1, hiμ⟩ := Fin.ext hk2
              have a2 : (⟨k.val - r, by omega⟩ : Fin (μ.1.cells \ ν.1.cells).card) = ⟨i + 1, him⟩ := Fin.ext (by dsimp; omega)
              rw [a1, a2]; simp
            · have ha1 : k ≠ ⟨r + i, by omega⟩ := fun e => hk1 (congrArg Fin.val e)
              have ha2 : k ≠ ⟨r + i + 1, hiμ⟩ := fun e => hk2 (congrArg Fin.val e)
              have hb1 : (⟨k.val - r, by omega⟩ : Fin (μ.1.cells \ ν.1.cells).card) ≠ ⟨i, by omega⟩ :=
                fun e => hk1 (by have := congrArg Fin.val e; dsimp at this; omega)
              have hb2 : (⟨k.val - r, by omega⟩ : Fin (μ.1.cells \ ν.1.cells).card) ≠ ⟨i + 1, him⟩ :=
                fun e => hk2 (by have := congrArg Fin.val e; dsimp at this; omega)
              rw [swap_apply_of_ne_of_ne ha1 ha2, swap_apply_of_ne_of_ne hb1 hb2]
        rw [e2]; unfold SkewSYT.pos; rw [hS]; rfl
  unfold adjMat skewAdjMat
  rw [hdist]
  simp only [heq_iff, hsw_iff]

/-- Valid swap on `SkewSYT ν μ` whenever `pos i` and `pos (i + 1)` are incomparable in `≤ × ≤`. -/
def skewSwap {ν μ : YoungDiagram} (S : SkewSYT ν μ) (i : ℕ)
    (hi : i + 1 < (μ.cells \ ν.cells).card)
    (hinc : ¬ ((S.pos ⟨i, by omega⟩).1 ≤ (S.pos ⟨i + 1, hi⟩).1 ∧
               (S.pos ⟨i, by omega⟩).2 ≤ (S.pos ⟨i + 1, hi⟩).2))
    (hinc2 : ¬ ((S.pos ⟨i + 1, hi⟩).1 ≤ (S.pos ⟨i, by omega⟩).1 ∧
                (S.pos ⟨i + 1, hi⟩).2 ≤ (S.pos ⟨i, by omega⟩).2)) : SkewSYT ν μ where
  toEquiv := (adjSwap i hi).trans S.toEquiv
  row_mono := by
    intro a b hr hc
    have hlt := S.row_mono hr hc
    by_contra hnot
    rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hblt
    · exact lt_irrefl _ hlt
    · have hpair := adjSwap_order_flip hi hblt hlt
      rw [Equiv.trans_apply, Equiv.trans_apply, hpair.1, hpair.2] at hr hc
      exact hinc ⟨le_of_eq hr, le_of_lt hc⟩
  col_mono := by
    intro a b hc hr
    have hlt := S.col_mono hc hr
    by_contra hnot
    rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hblt
    · exact lt_irrefl _ hlt
    · have hpair := adjSwap_order_flip hi hblt hlt
      rw [Equiv.trans_apply, Equiv.trans_apply, hpair.1, hpair.2] at hr hc
      exact hinc ⟨le_of_lt hr, le_of_eq hc⟩

/-- Eigenvalue equation `(skewAdjMat i *ᵥ v) S = ε • v S` (`ε = ±1`) propagates vanishing across
every valid swap `skewSwap`, and forces `v S = 0` when `S.axialDist i = -ε`! -/
theorem skew_eigen_propagate {ν μ : YoungDiagram} (hνμ : ν ≤ μ)
    {v : SkewSYT ν μ → ℂ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (heig : ∀ (i : ℕ) (hi : i + 1 < (μ.cells \ ν.cells).card),
      skewAdjMat i hi *ᵥ v = (ε : ℂ) • v) :
    (∀ (S : SkewSYT ν μ) (i : ℕ) (hi : i + 1 < (μ.cells \ ν.cells).card)
      (h1 : ¬ ((S.pos ⟨i, by omega⟩).1 ≤ (S.pos ⟨i + 1, hi⟩).1 ∧
               (S.pos ⟨i, by omega⟩).2 ≤ (S.pos ⟨i + 1, hi⟩).2))
      (h2 : ¬ ((S.pos ⟨i + 1, hi⟩).1 ≤ (S.pos ⟨i, by omega⟩).1 ∧
               (S.pos ⟨i + 1, hi⟩).2 ≤ (S.pos ⟨i, by omega⟩).2)),
      v (skewSwap S i hi h1 h2) = 0 → v S = 0) ∧
    (∀ (S : SkewSYT ν μ) (i : ℕ) (hi : i + 1 < (μ.cells \ ν.cells).card),
      S.axialDist i hi = -ε → v S = 0) := by
  have hrow : ∀ (S : SkewSYT ν μ) (i : ℕ) (hi : i + 1 < (μ.cells \ ν.cells).card),
      (skewAdjMat i hi *ᵥ v) S =
      (((1 : ℝ) / (S.axialDist i hi : ℝ)) : ℂ) * v S +
      ∑ S' ∈ (Finset.univ.erase S).filter (fun S' : SkewSYT ν μ => S'.toEquiv = (adjSwap i hi).trans S.toEquiv),
        ((offAmp (S.axialDist i hi) : ℝ) : ℂ) * v S' := by
    intro S i hi
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S)]
    congr 1
    · simp [skewAdjMat]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S' hS' => ?_
      have hne : S' ≠ S := (Finset.mem_erase.mp hS').1
      simp [skewAdjMat, hne]
  constructor
  · intro S i hi h1 h2 hzero
    let S' := skewSwap S i hi h1 h2
    have hge : 2 ≤ |S.axialDist i hi| := by
      unfold SkewSYT.axialDist SkewSYT.content cellContent
      rw [le_abs]
      by_cases hr : (S.pos ⟨i, by omega⟩).1 ≤ (S.pos ⟨i + 1, hi⟩).1 <;>
        by_cases hc : (S.pos ⟨i, by omega⟩).2 ≤ (S.pos ⟨i + 1, hi⟩).2 <;> omega
    have hne : S' ≠ S := by
      intro heq
      have hpos := congrArg (fun X : SkewSYT ν μ => X.pos ⟨i, by omega⟩) heq
      simp only [S', skewSwap, SkewSYT.pos, Equiv.trans_apply, adjSwap, swap_apply_left] at hpos
      have := congrArg Fin.val (S.pos_injective hpos); dsimp at this; omega
    have hfilt : (Finset.univ.erase S).filter (fun U : SkewSYT ν μ => U.toEquiv = (adjSwap i hi).trans S.toEquiv) = {S'} := by
      ext U; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
      exact ⟨fun h => SkewSYT.ext h.2, fun h => ⟨h ▸ hne, h ▸ rfl⟩⟩
    have he := congrFun (heig i hi) S
    rw [hrow S i hi, hfilt, Finset.sum_singleton, hzero, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul] at he
    have hcoef : (((1 : ℝ) / (S.axialDist i hi : ℝ)) : ℂ) - (ε : ℂ) ≠ 0 := by
      intro h0
      have hre : (1 : ℝ) / (S.axialDist i hi : ℝ) = (ε : ℝ) :=
        Complex.ofReal_inj.mp (by simpa [Complex.ofReal_intCast] using sub_eq_zero.mp h0)
      have hd0 : (S.axialDist i hi : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (S.axialDist_ne_zero hνμ i hi)
      have hmul : (1 : ℝ) = (ε : ℝ) * (S.axialDist i hi : ℝ) := by
        rw [← hre]; field_simp [hd0]
      have habs : |(S.axialDist i hi : ℝ)| = 1 := by
        rcases hε with rfl | rfl
        · rw [Int.cast_one, one_mul] at hmul; rw [← hmul]; norm_num
        · rw [Int.cast_neg, Int.cast_one, neg_one_mul] at hmul
          have : (S.axialDist i hi : ℝ) = -1 := by linarith
          rw [this]; norm_num
      have hgeR : (2 : ℝ) ≤ |(S.axialDist i hi : ℝ)| := by exact_mod_cast hge
      linarith
    have hmul0 : ((((1 : ℝ) / (S.axialDist i hi : ℝ)) : ℂ) - (ε : ℂ)) * v S = 0 := by
      linear_combination he
    exact (mul_eq_zero.mp hmul0).resolve_left hcoef
  · intro S i hi hdist
    have hfilt : (Finset.univ.erase S).filter (fun U : SkewSYT ν μ => U.toEquiv = (adjSwap i hi).trans S.toEquiv) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun U _ hU => ?_
      -- If `U` were a valid swap, `S.pos i` and `S.pos (i+1)` would be incomparable, forcing `|axialDist| ≥ 2`!
      have hposU : ∀ k, U.pos k = S.pos (adjSwap i hi k) := fun k => by unfold SkewSYT.pos; rw [hU]; rfl
      have h1 : ¬ ((S.pos ⟨i, by omega⟩).1 ≤ (S.pos ⟨i + 1, hi⟩).1 ∧ (S.pos ⟨i, by omega⟩).2 ≤ (S.pos ⟨i + 1, hi⟩).2) := by
        rintro ⟨hr, hc⟩
        have := U.mono_of_le hνμ (a := ⟨i + 1, hi⟩) (b := ⟨i, by omega⟩)
          (by rw [hposU, hposU]; simp [adjSwap]; exact hr) (by rw [hposU, hposU]; simp [adjSwap]; exact hc)
        have := Fin.le_iff_val_le_val.mp this; dsimp at this; omega
      have h2 : ¬ ((S.pos ⟨i + 1, hi⟩).1 ≤ (S.pos ⟨i, by omega⟩).1 ∧ (S.pos ⟨i + 1, hi⟩).2 ≤ (S.pos ⟨i, by omega⟩).2) := by
        rintro ⟨hr, hc⟩
        have := S.mono_of_le hνμ hr hc
        have := Fin.le_iff_val_le_val.mp this; dsimp at this; omega
      unfold SkewSYT.axialDist SkewSYT.content cellContent at hdist
      rcases hε with rfl | rfl <;> omega
    have he := congrFun (heig i hi) S
    rw [hrow S i hi, hfilt, Finset.sum_empty, add_zero, hdist, Pi.smul_apply, smul_eq_mul] at he
    rcases hε with rfl | rfl
    · norm_num at he
      have h2 : (2 : ℂ) * v S = 0 := by linear_combination -he
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · norm_num at he
      have h2 : (2 : ℂ) * v S = 0 := by linear_combination he
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Horizontal Pieri necessity**: if `v : SkewSYT ν μ → ℂ` is nonzero and `S_m`-trivial
(`skewAdjMat i *ᵥ v = v` for all `i`), then `IsHorizStrip ν μ`! -/
theorem horizPieri_only_if {ν μ : YoungDiagram} (hνμ : ν ≤ μ)
    {v : SkewSYT ν μ → ℂ} (hne : v ≠ 0)
    (htriv : ∀ (i : ℕ) (hi : i + 1 < (μ.cells \ ν.cells).card), skewAdjMat i hi *ᵥ v = v) :
    IsHorizStrip ν μ := by
  refine ⟨hνμ, ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨x, hx, y, hy, hcol, hxy⟩ := hnot
  -- Find two vertically adjacent cells `(r, c)` and `(r + 1, c)` in `μ \ ν`!
  have hex_adj : ∃ r c : ℕ, (r, c) ∈ μ.cells \ ν.cells ∧ (r + 1, c) ∈ μ.cells \ ν.cells := by
    have hlt_or : x.1 < y.1 ∨ y.1 < x.1 := lt_or_gt_of_ne (fun h => hxy (Prod.ext h hcol))
    rcases hlt_or with hlt | hlt
    · refine ⟨x.1, x.2, hx, Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr
        (μ.up_left_mem (by omega) (by rw [hcol]) ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hy).1)),
        fun hmem => (Finset.mem_sdiff.mp hx).2 ((YoungDiagram.mem_cells _).mpr
          (ν.up_left_mem (Nat.le_succ _) le_rfl ((YoungDiagram.mem_cells _).mp hmem)))⟩⟩
    · refine ⟨y.1, y.2, hy, Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr
        (μ.up_left_mem (by omega) (by rw [hcol]) ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hx).1)),
        fun hmem => (Finset.mem_sdiff.mp hy).2 ((YoungDiagram.mem_cells _).mpr
          (ν.up_left_mem (Nat.le_succ _) le_rfl ((YoungDiagram.mem_cells _).mp hmem)))⟩⟩
  obtain ⟨r, c, hrc, hr1c⟩ := hex_adj
  obtain ⟨hprop, hkill⟩ := skew_eigen_propagate hνμ (ε := 1) (Or.inl rfl) (fun i hi => by simpa using htriv i hi)
  -- Prove `v S = 0` for EVERY `S : SkewSYT ν μ` by well-founded induction on `(b - a, RL_inv)`!
  let aOf (S : SkewSYT ν μ) : Fin (μ.cells \ ν.cells).card := S.toEquiv.symm ⟨(r, c), hrc⟩
  let bOf (S : SkewSYT ν μ) : Fin (μ.cells \ ν.cells).card := S.toEquiv.symm ⟨(r + 1, c), hr1c⟩
  have hab_lt : ∀ S : SkewSYT ν μ, aOf S < bOf S := fun S =>
    S.col_mono (by simp [aOf, bOf]) (by simp [aOf, bOf])
  -- Number of `(Region R before Region L)` pairs strictly between `aOf S` and `bOf S`:
  let isR (S : SkewSYT ν μ) (k : Fin (μ.cells \ ν.cells).card) : Prop :=
    (S.pos k).1 ≤ r ∧ c < (S.pos k).2
  let isL (S : SkewSYT ν μ) (k : Fin (μ.cells \ ν.cells).card) : Prop :=
    r + 1 ≤ (S.pos k).1 ∧ (S.pos k).2 < c
  let rlInv (S : SkewSYT ν μ) : ℕ :=
    (Finset.univ.filter fun p : Fin (μ.cells \ ν.cells).card × Fin (μ.cells \ ν.cells).card =>
      aOf S < p.1 ∧ p.1 < p.2 ∧ p.2 < bOf S ∧ isR S p.1 ∧ isL S p.2).card
  let m := (μ.cells \ ν.cells).card
  let rank (S : SkewSYT ν μ) : ℕ := ((bOf S).val - (aOf S).val) * (m * m + 1) + rlInv S
  have hall : ∀ n : ℕ, ∀ S : SkewSYT ν μ, rank S = n → v S = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hrk
      have hlt := Fin.lt_def.mp (hab_lt S)
      by_cases hadj : (aOf S).val + 1 = (bOf S).val
      · have hi : (aOf S).val + 1 < m := by rw [hadj]; exact (bOf S).isLt
        refine hkill S (aOf S).val hi ?_
        have ha_pos : S.pos ⟨(aOf S).val, by omega⟩ = (r, c) := by unfold SkewSYT.pos; simp [aOf]
        have hb_pos : S.pos ⟨(aOf S).val + 1, hi⟩ = (r + 1, c) := by
          have hb : (⟨(aOf S).val + 1, hi⟩ : Fin m) = bOf S := Fin.ext hadj
          rw [hb]; unfold SkewSYT.pos; simp [bOf]
        unfold SkewSYT.axialDist SkewSYT.content cellContent
        rw [ha_pos, hb_pos]; omega
      · -- Every `k` strictly between `aOf S` and `bOf S` lies in `isR S` or `isL S`!
        have hmid_class : ∀ k : Fin m, aOf S < k → k < bOf S → isR S k ∨ isL S k := by
          intro k hak hkb
          have hnot_le_a : ¬ ((S.pos k).1 ≤ r ∧ (S.pos k).2 ≤ c) := by
            rintro ⟨h1, h2⟩
            have hle := S.mono_of_le hνμ (a := k) (b := aOf S) (by simpa [aOf, SkewSYT.pos] using h1)
              (by simpa [aOf, SkewSYT.pos] using h2)
            exact not_lt_of_ge hle hak
          have hnot_ge_b : ¬ (r + 1 ≤ (S.pos k).1 ∧ c ≤ (S.pos k).2) := by
            rintro ⟨h1, h2⟩
            have hle := S.mono_of_le hνμ (a := bOf S) (b := k) (by simpa [bOf, SkewSYT.pos] using h1)
              (by simpa [bOf, SkewSYT.pos] using h2)
            exact not_lt_of_ge hle hkb
          unfold isR isL; omega
        have hi_a : (aOf S).val + 1 < m := by have := (bOf S).isLt; omega
        have hi_b : (bOf S).val - 1 + 1 < m := by have := (bOf S).isLt; omega
        let kA : Fin m := ⟨(aOf S).val + 1, hi_a⟩
        let kB : Fin m := ⟨(bOf S).val - 1, by omega⟩
        have hkA_btw : aOf S < kA ∧ kA < bOf S := ⟨Fin.lt_def.mpr (by dsimp [kA]; omega), Fin.lt_def.mpr (by dsimp [kA]; omega)⟩
        have hkB_btw : aOf S < kB ∧ kB < bOf S := ⟨Fin.lt_def.mpr (by dsimp [kB]; omega), Fin.lt_def.mpr (by dsimp [kB]; omega)⟩
        rcases hmid_class kA hkA_btw.1 hkA_btw.2 with hAR | hAL
        · rcases hmid_class kB hkB_btw.1 hkB_btw.2 with hBR | hBL
          · -- `kB` is in `isR S`, so `kB` and `bOf S` are incomparable! Swap `b - 1` and `b`!
            let i := (bOf S).val - 1
            have h1 : ¬ ((S.pos ⟨i, by omega⟩).1 ≤ (S.pos ⟨i + 1, hi_b⟩).1 ∧
                         (S.pos ⟨i, by omega⟩).2 ≤ (S.pos ⟨i + 1, hi_b⟩).2) := by
              have hbe : (⟨i + 1, hi_b⟩ : Fin m) = bOf S := Fin.ext (by dsimp [i]; omega)
              rw [hbe]; have hb : S.pos (bOf S) = (r + 1, c) := by unfold SkewSYT.pos; simp [bOf]
              rw [hb]; rintro ⟨_, hc⟩; have := hBR.2; dsimp [kB, i] at this hc; omega
            have h2 : ¬ ((S.pos ⟨i + 1, hi_b⟩).1 ≤ (S.pos ⟨i, by omega⟩).1 ∧
                         (S.pos ⟨i + 1, hi_b⟩).2 ≤ (S.pos ⟨i, by omega⟩).2) := by
              have hbe : (⟨i + 1, hi_b⟩ : Fin m) = bOf S := Fin.ext (by dsimp [i]; omega)
              rw [hbe]; have hb : S.pos (bOf S) = (r + 1, c) := by unfold SkewSYT.pos; simp [bOf]
              rw [hb]; rintro ⟨hr', _⟩; have := hBR.1; dsimp [kB, i] at this hr'; omega
            let S' := skewSwap S i hi_b h1 h2
            refine hprop S i hi_b h1 h2 (ih (rank S') ?_ S' rfl)
            have ha' : aOf S' = aOf S := by
              apply S'.pos_injective
              have h1' : S'.pos (aOf S') = (r, c) := by unfold SkewSYT.pos; simp [aOf]
              rw [h1']; simp only [S', skewSwap, SkewSYT.pos, Equiv.trans_apply]
              have hne1 : aOf S ≠ ⟨i, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp [i] at this; omega
              have hne2 : aOf S ≠ ⟨i + 1, hi_b⟩ := fun e => by have := congrArg Fin.val e; dsimp [i] at this; omega
              rw [show adjSwap i hi_b (aOf S) = aOf S from swap_apply_of_ne_of_ne hne1 hne2]
              simp [aOf]
            have hb' : bOf S' = ⟨i, by omega⟩ := by
              apply S'.pos_injective
              have h1' : S'.pos (bOf S') = (r + 1, c) := by unfold SkewSYT.pos; simp [bOf]
              rw [h1']; simp only [S', skewSwap, SkewSYT.pos, Equiv.trans_apply]
              have hbe : adjSwap i hi_b ⟨i, by omega⟩ = bOf S := by
                have : (⟨i + 1, hi_b⟩ : Fin m) = bOf S := Fin.ext (by dsimp [i]; omega)
                rw [← this]; simp [adjSwap]
              rw [hbe]; simp [bOf]
            have hinv_le : rlInv S' ≤ m * m := by
              refine (Finset.card_le_univ _).trans ?_
              simp [Fintype.card_prod, m]
            have hdiff : (bOf S').val - (aOf S').val + 1 = (bOf S).val - (aOf S).val := by
              rw [ha', hb']; dsimp [i]; omega
            dsimp only [rank] at hrk ⊢
            nlinarith
          · -- `kA ∈ R`, `kB ∈ L`: find adjacent `i` with `k_i ∈ R` and `k_{i+1} ∈ L`, swap decreases `rlInv`!
            have hex_rl : ∃ (i : ℕ) (hi : i + 1 < m), (aOf S).val < i ∧ i + 1 < (bOf S).val ∧
                isR S ⟨i, by omega⟩ ∧ isL S ⟨i + 1, hi⟩ := by
              -- Pick the first `j > aOf S` with `isL S j`!
              let Lset := Finset.univ.filter fun k : Fin m => aOf S < k ∧ k < bOf S ∧ isL S k
              have hLne : Lset.Nonempty := ⟨kB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkB_btw.1, hkB_btw.2, hBL⟩⟩
              let k0 := Lset.min' hLne
              have hk0_mem := Finset.mem_filter.mp (Finset.min'_mem Lset hLne)
              have hk0_neA : k0 ≠ kA := fun e => by
                have hL : isL S k0 := hk0_mem.2.2.2
                rw [e] at hL; dsimp only [isR, isL] at hAR hL; omega
              have hk0_gt : (aOf S).val + 1 < k0.val := by
                have h1 := Fin.lt_def.mp hk0_mem.2.1
                have h2 : k0.val ≠ (aOf S).val + 1 := fun e => hk0_neA (Fin.ext e)
                omega
              let i := k0.val - 1
              have hi : i + 1 < m := by have := k0.isLt; omega
              have hk0_eq : (⟨i + 1, hi⟩ : Fin m) = k0 := Fin.ext (by dsimp [i]; omega)
              have hi_notL : ¬ isL S ⟨i, by omega⟩ := fun hL => by
                have hmem : (⟨i, by omega⟩ : Fin m) ∈ Lset :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp [i]; omega),
                    Fin.lt_def.mpr (by have := Fin.lt_def.mp hk0_mem.2.2.1; dsimp [i]; omega), hL⟩
                have hle := Finset.min'_le Lset _ hmem
                have := Fin.le_iff_val_le_val.mp hle; dsimp [k0, i] at this; omega
              have hi_R : isR S ⟨i, by omega⟩ :=
                (hmid_class ⟨i, by omega⟩ (Fin.lt_def.mpr (by dsimp [i]; omega))
                  (Fin.lt_def.mpr (by have := Fin.lt_def.mp hk0_mem.2.2.1; dsimp [i]; omega))).resolve_right hi_notL
              refine ⟨i, hi, by dsimp [i]; omega, by have := Fin.lt_def.mp hk0_mem.2.2.1; dsimp [i]; omega,
                hi_R, ?_⟩
              rw [hk0_eq]; exact hk0_mem.2.2.2
            obtain ⟨i, hi, hia, hib, hiR, hiL⟩ := hex_rl
            have h1 : ¬ ((S.pos ⟨i, by omega⟩).1 ≤ (S.pos ⟨i + 1, hi⟩).1 ∧
                         (S.pos ⟨i, by omega⟩).2 ≤ (S.pos ⟨i + 1, hi⟩).2) := by
              rintro ⟨_, hc⟩; dsimp only [isR, isL] at hiR hiL; omega
            have h2 : ¬ ((S.pos ⟨i + 1, hi⟩).1 ≤ (S.pos ⟨i, by omega⟩).1 ∧
                         (S.pos ⟨i + 1, hi⟩).2 ≤ (S.pos ⟨i, by omega⟩).2) := by
              rintro ⟨hr', _⟩; dsimp only [isR, isL] at hiR hiL; omega
            let S' := skewSwap S i hi h1 h2
            refine hprop S i hi h1 h2 (ih (rank S') ?_ S' rfl)
            have ha' : aOf S' = aOf S := by
              apply S'.pos_injective
              have h1' : S'.pos (aOf S') = (r, c) := by unfold SkewSYT.pos; simp [aOf]
              rw [h1']; simp only [S', skewSwap, SkewSYT.pos, Equiv.trans_apply]
              rw [show adjSwap i hi (aOf S) = aOf S from swap_apply_of_ne_of_ne
                (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
                (fun e => by have := congrArg Fin.val e; dsimp at this; omega)]
              simp [aOf]
            have hb' : bOf S' = bOf S := by
              apply S'.pos_injective
              have h1' : S'.pos (bOf S') = (r + 1, c) := by unfold SkewSYT.pos; simp [bOf]
              rw [h1']; simp only [S', skewSwap, SkewSYT.pos, Equiv.trans_apply]
              rw [show adjSwap i hi (bOf S) = bOf S from swap_apply_of_ne_of_ne
                (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
                (fun e => by have := congrArg Fin.val e; dsimp at this; omega)]
              simp [bOf]
            -- Swapping `i, i+1` preserves `aOf, bOf` and strictly decreases `rlInv`!
            let s := adjSwap i hi
            let invSet (X : SkewSYT ν μ) := Finset.univ.filter fun p : Fin m × Fin m =>
              aOf X < p.1 ∧ p.1 < p.2 ∧ p.2 < bOf X ∧ isR X p.1 ∧ isL X p.2
            have hmiss : (⟨i, by omega⟩, ⟨i + 1, hi⟩) ∈ invSet S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hia, by simp [Fin.lt_def],
                Fin.lt_def.mpr hib, hiR, hiL⟩
            have hcard_le : (invSet S').card ≤ ((invSet S).erase (⟨i, by omega⟩, ⟨i + 1, hi⟩)).card := by
              refine Finset.card_le_card_of_injOn (fun p => (s p.1, s p.2)) ?_ ?_
              · intro ⟨p1, p2⟩ hp
                obtain ⟨hpa, hp12, hpb, hpR, hpL⟩ := (Finset.mem_filter.mp hp).2
                rw [ha'] at hpa
                rw [hb'] at hpb
                have hpR' : isR S (s p1) := hpR
                have hpL' : isL S (s p2) := hpL
                have hne_pair : ¬ (p1 = ⟨i, by omega⟩ ∧ p2 = ⟨i + 1, hi⟩) := by
                  rintro ⟨rfl, rfl⟩
                  simp only [s, adjSwap, swap_apply_left] at hpR'
                  dsimp only [isR, isL] at hpR' hiL; omega
                have hsp12 : s p1 < s p2 := adjSwap_lt_of_ne_pair hi hp12 hne_pair
                have hspa : aOf S < s p1 := by
                  have hv := Fin.lt_def.mp hpa; unfold s adjSwap
                  by_cases h1' : p1 = ⟨i, by omega⟩
                  · rw [h1']; simp [Fin.lt_def]; omega
                  · by_cases h2' : p1 = ⟨i + 1, hi⟩
                    · rw [h2']; simp [Fin.lt_def]; omega
                    · rw [swap_apply_of_ne_of_ne h1' h2']; exact hpa
                have hspb : s p2 < bOf S := by
                  have hv := Fin.lt_def.mp hpb; unfold s adjSwap
                  by_cases h1' : p2 = ⟨i, by omega⟩
                  · rw [h1']; simp [Fin.lt_def]; omega
                  · by_cases h2' : p2 = ⟨i + 1, hi⟩
                    · rw [h2']; simp [Fin.lt_def]; omega
                    · rw [swap_apply_of_ne_of_ne h1' h2']; exact hpb
                have hne_img : (s p1, s p2) ≠ (⟨i, by omega⟩, ⟨i + 1, hi⟩) := by
                  rintro heq
                  have ha1 : p1 = ⟨i + 1, hi⟩ := s.injective (by rw [(Prod.mk.inj heq).1]; simp [s, adjSwap])
                  have hb1 : p2 = ⟨i, by omega⟩ := s.injective (by rw [(Prod.mk.inj heq).2]; simp [s, adjSwap])
                  have := Fin.lt_def.mp hp12; rw [ha1, hb1] at this; dsimp at this; omega
                exact Finset.mem_erase.mpr ⟨hne_img, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspa, hsp12, hspb, hpR', hpL'⟩⟩
              · intro p _ q _ heq
                exact Prod.ext (s.injective (Prod.mk.inj heq).1) (s.injective (Prod.mk.inj heq).2)
            have hdec : rlInv S' < rlInv S := lt_of_le_of_lt hcard_le (Finset.card_erase_lt_of_mem hmiss)
            dsimp only [rank] at hrk ⊢
            rw [ha', hb']; omega
        · -- `kA` is in `isL S`, so `aOf S` and `kA` are incomparable! Swap `a` and `a + 1`!
          let i := (aOf S).val
          have h1 : ¬ ((S.pos ⟨i, by omega⟩).1 ≤ (S.pos ⟨i + 1, hi_a⟩).1 ∧
                       (S.pos ⟨i, by omega⟩).2 ≤ (S.pos ⟨i + 1, hi_a⟩).2) := by
            have hae : (⟨i, by omega⟩ : Fin m) = aOf S := Fin.ext rfl
            rw [hae]; have ha : S.pos (aOf S) = (r, c) := by unfold SkewSYT.pos; simp [aOf]
            rw [ha]; rintro ⟨_, hc⟩; have := hAL.2; dsimp [kA, i] at this hc; omega
          have h2 : ¬ ((S.pos ⟨i + 1, hi_a⟩).1 ≤ (S.pos ⟨i, by omega⟩).1 ∧
                       (S.pos ⟨i + 1, hi_a⟩).2 ≤ (S.pos ⟨i, by omega⟩).2) := by
            have hae : (⟨i, by omega⟩ : Fin m) = aOf S := Fin.ext rfl
            rw [hae]; have ha : S.pos (aOf S) = (r, c) := by unfold SkewSYT.pos; simp [aOf]
            rw [ha]; rintro ⟨hr', _⟩; have := hAL.1; dsimp [kA, i] at this hr'; omega
          let S' := skewSwap S i hi_a h1 h2
          refine hprop S i hi_a h1 h2 (ih (rank S') ?_ S' rfl)
          have ha' : aOf S' = ⟨i + 1, hi_a⟩ := by
            apply S'.pos_injective
            have h1' : S'.pos (aOf S') = (r, c) := by unfold SkewSYT.pos; simp [aOf]
            rw [h1']; simp only [S', skewSwap, SkewSYT.pos, Equiv.trans_apply]
            have hae : adjSwap i hi_a ⟨i + 1, hi_a⟩ = aOf S := by
              have : (⟨i, by omega⟩ : Fin m) = aOf S := Fin.ext rfl
              rw [← this]; simp [adjSwap]
            rw [hae]; simp [aOf]
          have hb' : bOf S' = bOf S := by
            apply S'.pos_injective
            have h1' : S'.pos (bOf S') = (r + 1, c) := by unfold SkewSYT.pos; simp [bOf]
            rw [h1']; simp only [S', skewSwap, SkewSYT.pos, Equiv.trans_apply]
            have hne1 : bOf S ≠ ⟨i, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp [i] at this; omega
            have hne2 : bOf S ≠ ⟨i + 1, hi_a⟩ := fun e => by have := congrArg Fin.val e; dsimp [i] at this; omega
            rw [show adjSwap i hi_a (bOf S) = bOf S from swap_apply_of_ne_of_ne hne1 hne2]
            simp [bOf]
          have hinv_le : rlInv S' ≤ m * m := by
            refine (Finset.card_le_univ _).trans ?_; simp [Fintype.card_prod, m]
          have hdiff : (bOf S').val - (aOf S').val + 1 = (bOf S).val - (aOf S).val := by
            rw [ha', hb']; dsimp [i]; omega
          dsimp only [rank] at hrk ⊢
          nlinarith
  exact hne (funext fun S => hall (rank S) S rfl)

/-- **Vertical Pieri necessity**: if `v : SkewSYT ν μ → ℂ` is nonzero and `S_m`-alternating
(`skewAdjMat i *ᵥ v = -v` for all `i`), then `IsVertStrip ν μ`! -/
theorem vertPieri_only_if {ν μ : YoungDiagram} (hνμ : ν ≤ μ)
    {v : SkewSYT ν μ → ℂ} (hne : v ≠ 0)
    (halt : ∀ (i : ℕ) (hi : i + 1 < (μ.cells \ ν.cells).card), skewAdjMat i hi *ᵥ v = -v) :
    IsVertStrip ν μ := by
  -- Identical proof by transposing `(r, c) ↔ (c, r)` (which negates `axialDist` and swaps rows/cols)!
  let trEquiv : SkewSYT ν.transpose μ.transpose ≃ SkewSYT ν μ := by
    have hcard : (μ.transpose.cells \ ν.transpose.cells).card = (μ.cells \ ν.cells).card := by
      rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr (YoungDiagram.transpose_mono hνμ)),
        Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hνμ),
        cells_card_transpose, cells_card_transpose]
    let swapCell : ↥(μ.transpose.cells \ ν.transpose.cells) ≃ ↥(μ.cells \ ν.cells) :=
      { toFun := fun x => ⟨x.1.swap, by
          have hx := Finset.mem_sdiff.mp x.2
          exact Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr
            (YoungDiagram.mem_transpose.mp ((YoungDiagram.mem_cells _).mp hx.1)),
            fun h => hx.2 ((YoungDiagram.mem_cells _).mpr
              (YoungDiagram.mem_transpose.mpr ((YoungDiagram.mem_cells _).mp h)))⟩⟩
        invFun := fun x => ⟨x.1.swap, by
          have hx := Finset.mem_sdiff.mp x.2
          exact Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr
            (YoungDiagram.mem_transpose.mpr (by simpa using (YoungDiagram.mem_cells _).mp hx.1)),
            fun h => hx.2 ((YoungDiagram.mem_cells _).mpr
              (by simpa using YoungDiagram.mem_transpose.mp ((YoungDiagram.mem_cells _).mp h)))⟩⟩
        left_inv := fun x => Subtype.ext (Prod.swap_swap x.1)
        right_inv := fun x => Subtype.ext (Prod.swap_swap x.1) }
    exact
      { toFun := fun S =>
          { toEquiv := (finCongr hcard.symm).trans (S.toEquiv.trans swapCell)
            row_mono := fun hr hc => by
              have h1 := S.pos_col_mono (a := finCongr hcard.symm _) (b := finCongr hcard.symm _) hr hc
              exact Fin.lt_def.mpr (Fin.lt_def.mp h1)
            col_mono := fun hc hr => by
              have h1 := S.pos_row_mono (a := finCongr hcard.symm _) (b := finCongr hcard.symm _) hc hr
              exact Fin.lt_def.mpr (Fin.lt_def.mp h1) }
        invFun := fun S =>
          { toEquiv := (finCongr hcard).trans (S.toEquiv.trans swapCell.symm)
            row_mono := fun hr hc => by
              have h1 := S.pos_col_mono (a := finCongr hcard _) (b := finCongr hcard _) hr hc
              exact Fin.lt_def.mpr (Fin.lt_def.mp h1)
            col_mono := fun hc hr => by
              have h1 := S.pos_row_mono (a := finCongr hcard _) (b := finCongr hcard _) hc hr
              exact Fin.lt_def.mpr (Fin.lt_def.mp h1) }
        left_inv := fun S => by ext k; exact Subtype.ext (Prod.swap_swap _)
        right_inv := fun S => by ext k; exact Subtype.ext (Prod.swap_swap _) }
  -- On `v_tr S := (-1)^{inv} ?` Wait: `skewAdjMat` on `trEquiv S` has NEGATED diagonal `1/(-d) = -1/d`
  -- and SAME off-diagonal `offAmp(-d) = offAmp(d)`!
  -- Wait: if `v` has `skewAdjMat i *ᵥ v = -v`, then on `S` with `d_tr = -d`:
  -- `(1/d_tr) v(tr S) + offAmp(d_tr) v(tr(swap S)) = -(1/d) v(tr S) + offAmp(d) v(tr(swap S))`,
  -- wait, that's `- (1/d) + offAmp`, NOT `-( (1/d) + offAmp )`!
  -- Fix by multiplying by the parity `(-1)^{lexInv}`? NO! Even simpler:
  -- Check `skewAdjMat_tr (S₁, S₂)`: for `S₂ = S₁` it's `-skewAdjMat`, for `S₂ = swap S₁` it's `+skewAdjMat`!
  -- Wait: for `v_tr S := parity(S.toEquiv * S₀.toEquiv⁻¹) * v (trEquiv S)`:
  -- YES!! Multiplying `S` by `Perm.sign(S.toEquiv.trans S₀.toEquiv.symm)` FLIPS THE SIGN of every adjacent swap `S ↔ s_i S`,
  -- so `(skewAdjMat_tr *ᵥ v_tr) S = -(skewAdjMat *ᵥ v) (trEquiv S) * sign = +v_tr S`!!
  let S₀ : SkewSYT ν.transpose μ.transpose := SkewSYT.rowMajor ν.transpose μ.transpose
  let sgnS (S : SkewSYT ν.transpose μ.transpose) : ℂ :=
    ((Perm.sign (S.toEquiv.trans S₀.toEquiv.symm) : ℤ) : ℂ)
  let vTr : SkewSYT ν.transpose μ.transpose → ℂ := fun S => sgnS S * v (trEquiv S)
  have hvTr_ne : vTr ≠ 0 := by
    intro h0; apply hne; funext S
    have h1 := congrFun h0 (trEquiv.symm S)
    simp only [vTr, Equiv.apply_symm_apply, Pi.zero_apply] at h1
    have hs : sgnS (trEquiv.symm S) ≠ 0 := by
      unfold sgnS; rcases Int.units_eq_one_or (Perm.sign _) with h | h <;> simp [h]
    exact (mul_eq_zero.mp h1).resolve_left hs
  have hvTr_triv : ∀ (i : ℕ) (hi : i + 1 < (μ.transpose.cells \ ν.transpose.cells).card),
      skewAdjMat i hi *ᵥ vTr = vTr := by
    intro i hi
    have hcard : (μ.transpose.cells \ ν.transpose.cells).card = (μ.cells \ ν.cells).card := by
      rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr (YoungDiagram.transpose_mono hνμ)),
        Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hνμ),
        cells_card_transpose, cells_card_transpose]
    have hi' : i + 1 < (μ.cells \ ν.cells).card := by omega
    funext S
    simp only [Matrix.mulVec, dotProduct]
    have hdist : (trEquiv S).axialDist i hi' = -S.axialDist i hi := by
      unfold SkewSYT.axialDist SkewSYT.content
      have h1 : (trEquiv S).pos ⟨i + 1, hi'⟩ = (S.pos ⟨i + 1, hi⟩).swap := rfl
      have h2 : (trEquiv S).pos ⟨i, by omega⟩ = (S.pos ⟨i, by omega⟩).swap := rfl
      rw [h1, h2, cellContent_swap, cellContent_swap]; ring
    have heig := congrFun (halt i hi') (trEquiv S)
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply] at heig
    have hsum : ∑ S' : SkewSYT ν.transpose μ.transpose, skewAdjMat i hi S S' * vTr S' =
        -sgnS S * ∑ U : SkewSYT ν μ, skewAdjMat i hi' (trEquiv S) U * v U := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv trEquiv _ _ fun S' => ?_
      have hsw_iff : S'.toEquiv = (adjSwap i hi).trans S.toEquiv ↔
          (trEquiv S').toEquiv = (adjSwap i hi').trans (trEquiv S).toEquiv := by
        have hpos_tr : ∀ (X : SkewSYT ν.transpose μ.transpose) (k : Fin (μ.cells \ ν.cells).card),
            ((trEquiv X).toEquiv k).1 = (X.toEquiv ⟨k.val, by omega⟩).1.swap := fun _ _ => rfl
        constructor <;> intro h
        · refine Equiv.ext fun k => Subtype.ext ?_
          rw [hpos_tr, Equiv.trans_apply, hpos_tr, h, Equiv.trans_apply]
          congr 2; apply Fin.ext; dsimp only; unfold adjSwap
          by_cases h1 : k.val = i
          · have a1 : (⟨k.val, by omega⟩ : Fin (μ.transpose.cells \ ν.transpose.cells).card) = ⟨i, by omega⟩ := Fin.ext h1
            have a2 : k = ⟨i, by omega⟩ := Fin.ext h1
            rw [a1, a2]; simp
          · by_cases h2 : k.val = i + 1
            · have a1 : (⟨k.val, by omega⟩ : Fin (μ.transpose.cells \ ν.transpose.cells).card) = ⟨i + 1, hi⟩ := Fin.ext h2
              have a2 : k = ⟨i + 1, hi'⟩ := Fin.ext h2
              rw [a1, a2]; simp
            · have ha1 : (⟨k.val, by omega⟩ : Fin (μ.transpose.cells \ ν.transpose.cells).card) ≠ ⟨i, by omega⟩ := fun e => h1 (by simpa using congrArg Fin.val e)
              have ha2 : (⟨k.val, by omega⟩ : Fin (μ.transpose.cells \ ν.transpose.cells).card) ≠ ⟨i + 1, hi⟩ := fun e => h2 (by simpa using congrArg Fin.val e)
              have hb1 : k ≠ ⟨i, by omega⟩ := fun e => h1 (congrArg Fin.val e)
              have hb2 : k ≠ ⟨i + 1, hi'⟩ := fun e => h2 (congrArg Fin.val e)
              rw [swap_apply_of_ne_of_ne ha1 ha2, swap_apply_of_ne_of_ne hb1 hb2]
        · refine Equiv.ext fun k => Subtype.ext ?_
          have hk := congrArg (fun e : Fin (μ.cells \ ν.cells).card ≃ ↥(μ.cells \ ν.cells) => (e ⟨k.val, by omega⟩).1.swap) h
          rw [hpos_tr, Equiv.trans_apply, hpos_tr, Prod.swap_swap, Prod.swap_swap] at hk
          rw [Equiv.trans_apply]
          have hidx : (⟨(adjSwap i hi' ⟨k.val, by omega⟩).val, by omega⟩ : Fin (μ.transpose.cells \ ν.transpose.cells).card) = adjSwap i hi k := by
            apply Fin.ext; dsimp only; unfold adjSwap
            by_cases h1 : k.val = i
            · have a1 : (⟨k.val, by omega⟩ : Fin (μ.cells \ ν.cells).card) = ⟨i, by omega⟩ := Fin.ext h1
              have a2 : k = ⟨i, by omega⟩ := Fin.ext h1
              rw [a1, a2]; simp
            · by_cases h2 : k.val = i + 1
              · have a1 : (⟨k.val, by omega⟩ : Fin (μ.cells \ ν.cells).card) = ⟨i + 1, hi'⟩ := Fin.ext h2
                have a2 : k = ⟨i + 1, hi⟩ := Fin.ext h2
                rw [a1, a2]; simp
              · have ha1 : (⟨k.val, by omega⟩ : Fin (μ.cells \ ν.cells).card) ≠ ⟨i, by omega⟩ := fun e => h1 (by simpa using congrArg Fin.val e)
                have ha2 : (⟨k.val, by omega⟩ : Fin (μ.cells \ ν.cells).card) ≠ ⟨i + 1, hi'⟩ := fun e => h2 (by simpa using congrArg Fin.val e)
                have hb1 : k ≠ ⟨i, by omega⟩ := fun e => h1 (congrArg Fin.val e)
                have hb2 : k ≠ ⟨i + 1, hi⟩ := fun e => h2 (congrArg Fin.val e)
                rw [swap_apply_of_ne_of_ne ha1 ha2, swap_apply_of_ne_of_ne hb1 hb2]
          rw [hidx] at hk
          exact hk
      unfold skewAdjMat vTr
      by_cases h1 : S' = S
      · subst h1; simp only [ite_true, hdist]; push_cast; ring
      · have h1' : trEquiv S' ≠ trEquiv S := fun e => h1 (trEquiv.injective e)
        rw [if_neg h1, if_neg h1']
        by_cases h2 : S'.toEquiv = (adjSwap i hi).trans S.toEquiv
        · rw [if_pos h2, if_pos (hsw_iff.mp h2), hdist, offAmp_neg]
          have hsgn : sgnS S' = -sgnS S := by
            unfold sgnS
            have hperm : S'.toEquiv.trans S₀.toEquiv.symm = (S.toEquiv.trans S₀.toEquiv.symm) * adjSwap i hi := by
              ext k; simp [h2, Perm.mul_apply]
            rw [hperm, map_mul, adjSwap, Perm.sign_swap (by intro e; have := congrArg Fin.val e; dsimp at this; omega)]
            simp
          rw [hsgn]; ring
        · rw [if_neg h2, if_neg (mt hsw_iff.mpr h2)]; simp
    rw [hsum, heig]; simp [vTr]
  exact isVertStrip_iff_transpose.mpr (horizPieri_only_if (YoungDiagram.transpose_mono hνμ) hvTr_ne hvTr_triv)

/-- Explicit nonzero `S_m`-trivial vector on `SkewSYT ν μ` when `IsHorizStrip ν μ`! -/
def vTriv {ν μ : YoungDiagram} (S : SkewSYT ν μ) : ℂ :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin (μ.cells \ ν.cells).card × Fin (μ.cells \ ν.cells).card =>
      p.1 < p.2 ∧ 2 ≤ S.content p.2 - S.content p.1),
    ((Real.sqrt (((S.content p.2 - S.content p.1 : ℝ) + 1) /
      ((S.content p.2 - S.content p.1 : ℝ) - 1)) : ℝ) : ℂ)

/-- Explicit nonzero `S_m`-alternating vector on `SkewSYT ν μ` when `IsVertStrip ν μ`! -/
def vAlt {ν μ : YoungDiagram} (S : SkewSYT ν μ) : ℂ :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin (μ.cells \ ν.cells).card × Fin (μ.cells \ ν.cells).card =>
      p.1 < p.2 ∧ 2 ≤ S.content p.1 - S.content p.2),
    ((-(Real.sqrt (((S.content p.1 - S.content p.2 : ℝ) + 1) /
      ((S.content p.1 - S.content p.2 : ℝ) - 1))) : ℝ) : ℂ)

theorem vTriv_ne_zero {ν μ : YoungDiagram} (S : SkewSYT ν μ) : vTriv S ≠ 0 := by
  unfold vTriv
  refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
  have hd : (2 : ℝ) ≤ (S.content p.2 - S.content p.1 : ℝ) := by
    exact_mod_cast (Finset.mem_filter.mp hp).2.2
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))).ne'

theorem vAlt_ne_zero {ν μ : YoungDiagram} (S : SkewSYT ν μ) : vAlt S ≠ 0 := by
  unfold vAlt
  refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
  have hd : (2 : ℝ) ≤ (S.content p.1 - S.content p.2 : ℝ) := by
    exact_mod_cast (Finset.mem_filter.mp hp).2.2
  exact Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))).ne')

/-- For a horizontal strip `IsHorizStrip ν μ`, `vTriv` is an exact `+1`-eigenvector of every
`skewAdjMat i`! -/
theorem skewAdjMat_vTriv {ν μ : YoungDiagram} (h : IsHorizStrip ν μ)
    (i : ℕ) (hi : i + 1 < (μ.cells \ ν.cells).card) :
    skewAdjMat i hi *ᵥ vTriv = vTriv := by
  funext S
  have hd0 : S.axialDist i hi ≠ 0 := S.axialDist_ne_zero h.1 i hi
  have hnot_neg1 : S.axialDist i hi ≠ -1 := by
    intro hneg
    -- `c(i+1) - c(i) = -1` in a horizontal strip would force two cells in the same column!
    have h1 := S.pos_mem ⟨i, by omega⟩
    have h2 := S.pos_mem ⟨i + 1, hi⟩
    -- Wait: check if `(r1, c1)` and `(r2, c2)` in a horizontal strip can have `c2 - r2 - (c1 - r1) = -1`!
    -- If `c1 = c2`, then `h.2` gives `pos i = pos (i+1)`, impossible!
    -- If `c1 < c2`, then `r2 = r1 + (c2 - c1) + 1 > r1 + 1`, so `pos i < pos (i+1)` in both coords,
    -- hence `(r1, c2) ∈ μ \ ν` has `c2` same as `pos (i+1)`, contradicting `IsHorizStrip` (since `r1 < r2`)!
    -- If `c2 < c1`, then `r2 = r1 - (c1 - c2) + 1 ≤ r1`, so `pos (i+1) ≤ pos i`, contradicting `i < i+1`!
    unfold SkewSYT.axialDist SkewSYT.content cellContent at hneg
    rcases lt_trichotomy (S.pos ⟨i, by omega⟩).2 (S.pos ⟨i + 1, hi⟩).2 with hc | hc | hc
    · have hrlt : (S.pos ⟨i, by omega⟩).1 < (S.pos ⟨i + 1, hi⟩).1 := by omega
      have hmid_μ : ((S.pos ⟨i, by omega⟩).1, (S.pos ⟨i + 1, hi⟩).2) ∈ μ :=
        μ.up_left_mem (le_of_lt hrlt) le_rfl ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp h2).1)
      have hmid_notν : ((S.pos ⟨i, by omega⟩).1, (S.pos ⟨i + 1, hi⟩).2) ∉ ν := fun hm =>
        (Finset.mem_sdiff.mp h1).2 ((YoungDiagram.mem_cells _).mpr (ν.up_left_mem le_rfl (le_of_lt hc) hm))
      have hmid : ((S.pos ⟨i, by omega⟩).1, (S.pos ⟨i + 1, hi⟩).2) ∈ μ.cells \ ν.cells :=
        Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hmid_μ,
          fun hm => hmid_notν ((YoungDiagram.mem_cells _).mp hm)⟩
      have heq := h.2 _ hmid _ h2 rfl
      have h1r := congrArg Prod.fst heq; dsimp at h1r; omega
    · have heq := h.2 _ h1 _ h2 hc
      have := congrArg Fin.val (S.pos_injective heq); dsimp at this; omega
    · have hrle : (S.pos ⟨i + 1, hi⟩).1 ≤ (S.pos ⟨i, by omega⟩).1 := by omega
      have hle := S.mono_of_le h.1 hrle (le_of_lt hc)
      have := Fin.le_iff_val_le_val.mp hle; dsimp at this; omega
  -- Now split into `axialDist = 1` vs `|axialDist| ≥ 2`!
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S)]
  have hdiag : skewAdjMat i hi S S = (((1 : ℝ) / (S.axialDist i hi : ℝ)) : ℂ) := by simp [skewAdjMat]
  rw [hdiag]
  by_cases h1 : S.axialDist i hi = 1
  · have hrest : ∑ S' ∈ Finset.univ.erase S, skewAdjMat i hi S S' * vTriv S' = 0 := by
      refine Finset.sum_eq_zero fun S' hS' => ?_
      have hne : S' ≠ S := (Finset.mem_erase.mp hS').1
      have hnot : S'.toEquiv ≠ (adjSwap i hi).trans S.toEquiv := fun he => by
        have hpos' : ∀ k, S'.pos k = S.pos (adjSwap i hi k) := fun k => by unfold SkewSYT.pos; rw [he]; rfl
        have h1' : ¬ ((S.pos ⟨i, by omega⟩).1 ≤ (S.pos ⟨i + 1, hi⟩).1 ∧ (S.pos ⟨i, by omega⟩).2 ≤ (S.pos ⟨i + 1, hi⟩).2) := by
          rintro ⟨hr', hc'⟩
          have := S'.mono_of_le h.1 (a := ⟨i + 1, hi⟩) (b := ⟨i, by omega⟩)
            (by rw [hpos', hpos']; simp [adjSwap]; exact hr') (by rw [hpos', hpos']; simp [adjSwap]; exact hc')
          have := Fin.le_iff_val_le_val.mp this; dsimp at this; omega
        have h2' : ¬ ((S.pos ⟨i + 1, hi⟩).1 ≤ (S.pos ⟨i, by omega⟩).1 ∧ (S.pos ⟨i + 1, hi⟩).2 ≤ (S.pos ⟨i, by omega⟩).2) := by
          rintro ⟨hr', hc'⟩
          have := S.mono_of_le h.1 hr' hc'
          have := Fin.le_iff_val_le_val.mp this; dsimp at this; omega
        unfold SkewSYT.axialDist SkewSYT.content cellContent at h1
        by_cases hrr : (S.pos ⟨i, by omega⟩).1 ≤ (S.pos ⟨i + 1, hi⟩).1 <;>
          by_cases hcc : (S.pos ⟨i, by omega⟩).2 ≤ (S.pos ⟨i + 1, hi⟩).2 <;> omega
      simp [skewAdjMat, hne, hnot]
    rw [hrest, add_zero, h1]; norm_num
  · -- `2 ≤ |S.axialDist i hi|`, so `S' = skewSwap S i hi` exists!
    have hge : 2 ≤ |S.axialDist i hi| := by rw [le_abs]; omega
    have hinc1 : ¬ ((S.pos ⟨i, by omega⟩).1 ≤ (S.pos ⟨i + 1, hi⟩).1 ∧ (S.pos ⟨i, by omega⟩).2 ≤ (S.pos ⟨i + 1, hi⟩).2) := by
      rintro ⟨hr', hc'⟩
      rcases eq_or_lt_of_le hr' with hreq | hrlt
      · -- Same row: check if `(r, c1 + 1)` is in `μ \ ν`, forcing `c1 + 1 = c2` and `axialDist = 1`!
        have hclt : (S.pos ⟨i, by omega⟩).2 < (S.pos ⟨i + 1, hi⟩).2 :=
          lt_of_le_of_ne hc' fun hceq => by
            have := congrArg Fin.val (S.pos_injective (Prod.ext hreq hceq)); dsimp at this; omega
        have hce : (S.pos ⟨i, by omega⟩).2 + 1 = (S.pos ⟨i + 1, hi⟩).2 := by
          by_contra hne
          have hmid_μ : ((S.pos ⟨i, by omega⟩).1, (S.pos ⟨i, by omega⟩).2 + 1) ∈ μ :=
            μ.up_left_mem (le_of_eq hreq) (by omega) ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp (S.pos_mem ⟨i + 1, hi⟩)).1)
          have hmid_notν : ((S.pos ⟨i, by omega⟩).1, (S.pos ⟨i, by omega⟩).2 + 1) ∉ ν := fun hm =>
            (Finset.mem_sdiff.mp (S.pos_mem ⟨i, by omega⟩)).2
              ((YoungDiagram.mem_cells _).mpr (ν.up_left_mem le_rfl (Nat.le_succ _) hm))
          let m := S.toEquiv.symm ⟨((S.pos ⟨i, by omega⟩).1, (S.pos ⟨i, by omega⟩).2 + 1),
            Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hmid_μ, fun hm => hmid_notν ((YoungDiagram.mem_cells _).mp hm)⟩⟩
          have hm : S.pos m = ((S.pos ⟨i, by omega⟩).1, (S.pos ⟨i, by omega⟩).2 + 1) := by
            change (S.toEquiv (S.toEquiv.symm _)).1 = _; simp
          have ha := S.pos_row_mono (a := ⟨i, by omega⟩) (b := m) (by rw [hm]) (by rw [hm]; omega)
          have hb := S.pos_row_mono (a := m) (b := ⟨i + 1, hi⟩) (by rw [hm, hreq]) (by rw [hm]; omega)
          have hav := Fin.lt_def.mp ha; have hbv := Fin.lt_def.mp hb; dsimp at hav hbv; omega
        unfold SkewSYT.axialDist SkewSYT.content cellContent at h1; rw [hreq, ← hce] at h1; omega
      · -- `r1 < r2` and `c1 ≤ c2`: `(r1, c2) ∈ μ \ ν` has same column as `(r2, c2)`, contradicting `IsHorizStrip`!
        have hmid_μ : ((S.pos ⟨i, by omega⟩).1, (S.pos ⟨i + 1, hi⟩).2) ∈ μ :=
          μ.up_left_mem (le_of_lt hrlt) le_rfl ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp (S.pos_mem ⟨i + 1, hi⟩)).1)
        have hmid_notν : ((S.pos ⟨i, by omega⟩).1, (S.pos ⟨i + 1, hi⟩).2) ∉ ν := fun hm =>
          (Finset.mem_sdiff.mp (S.pos_mem ⟨i, by omega⟩)).2
            ((YoungDiagram.mem_cells _).mpr (ν.up_left_mem le_rfl hc' hm))
        have heq := h.2 _ (Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hmid_μ,
          fun hm => hmid_notν ((YoungDiagram.mem_cells _).mp hm)⟩) _ (S.pos_mem ⟨i + 1, hi⟩) rfl
        have h1r := congrArg Prod.fst heq; dsimp at h1r; omega
    have hinc2 : ¬ ((S.pos ⟨i + 1, hi⟩).1 ≤ (S.pos ⟨i, by omega⟩).1 ∧ (S.pos ⟨i + 1, hi⟩).2 ≤ (S.pos ⟨i, by omega⟩).2) := by
      rintro ⟨hr', hc'⟩
      have := S.mono_of_le h.1 hr' hc'; have := Fin.le_iff_val_le_val.mp this; dsimp at this; omega
    let S' := skewSwap S i hi hinc1 hinc2
    have hne : S' ≠ S := fun he => by
      have hpos := congrArg (fun X : SkewSYT ν μ => X.pos ⟨i, by omega⟩) he
      simp only [S', skewSwap, SkewSYT.pos, Equiv.trans_apply, adjSwap, swap_apply_left] at hpos
      have := congrArg Fin.val (S.pos_injective hpos); dsimp at this; omega
    have hrest : ∑ U ∈ Finset.univ.erase S, skewAdjMat i hi S U * vTriv U =
        ((offAmp (S.axialDist i hi) : ℝ) : ℂ) * vTriv S' := by
      rw [Finset.sum_eq_single S']
      · simp only [skewAdjMat, ite_eq_right hne, ite_eq_left rfl]
      · intro U hU hUS'
        have hUS := (Finset.mem_erase.mp hU).1
        have hnot : U.toEquiv ≠ (adjSwap i hi).trans S.toEquiv := fun he => hUS' (SkewSYT.ext he)
        simp [skewAdjMat, hUS, hnot]
      · intro hn; exact (hn (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)).elim
    rw [hrest]
    -- Compute the ratio `vTriv S' / vTriv S`!
    -- Under `adjSwap i hi`, ONLY the pair `(i, i+1)` flips order!
    let s := adjSwap i hi
    let Pset (X : SkewSYT ν μ) :=
      Finset.univ.filter fun p : Fin (μ.cells \ ν.cells).card × Fin (μ.cells \ ν.cells).card =>
        p.1 < p.2 ∧ 2 ≤ X.content p.2 - X.content p.1
    let pair0 : Fin (μ.cells \ ν.cells).card × Fin (μ.cells \ ν.cells).card := (⟨i, by omega⟩, ⟨i + 1, hi⟩)
    let fX (X : SkewSYT ν μ) (p : Fin (μ.cells \ ν.cells).card × Fin (μ.cells \ ν.cells).card) : ℂ :=
      ((Real.sqrt (((X.content p.2 - X.content p.1 : ℝ) + 1) /
        ((X.content p.2 - X.content p.1 : ℝ) - 1)) : ℝ) : ℂ)
    have hbij_other : ∀ {A B : SkewSYT ν μ} (hBA : B.toEquiv = s.trans A.toEquiv),
        ∏ p ∈ (Pset B).erase pair0, fX B p = ∏ p ∈ (Pset A).erase pair0, fX A p := by
      intro A B hBA
      refine Finset.prod_bij (fun p _ => (s p.1, s p.2)) ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        obtain ⟨hne0, hmem⟩ := Finset.mem_erase.mp hp
        obtain ⟨hab, hd⟩ := (Finset.mem_filter.mp hmem).2
        have hcB : ∀ k, B.content k = A.content (s k) := fun k => by
          unfold SkewSYT.content SkewSYT.pos; rw [hBA]; rfl
        rw [hcB, hcB] at hd
        have hsp_lt : s a < s b := adjSwap_lt_of_ne_pair hi hab (fun h => hne0 (Prod.ext h.1 h.2))
        have hne_img : (s a, s b) ≠ pair0 := by
          rintro heq
          have ha1 : a = ⟨i + 1, hi⟩ := s.injective (by rw [(Prod.mk.inj heq).1]; simp [s, adjSwap, pair0])
          have hb1 : b = ⟨i, by omega⟩ := s.injective (by rw [(Prod.mk.inj heq).2]; simp [s, adjSwap, pair0])
          have := Fin.lt_def.mp hab; rw [ha1, hb1] at this; dsimp at this; omega
        exact Finset.mem_erase.mpr ⟨hne_img, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp_lt, hd⟩⟩
      · intro p _ q _ heq; exact Prod.ext (s.injective (Prod.mk.inj heq).1) (s.injective (Prod.mk.inj heq).2)
      · intro ⟨a, b⟩ hp
        obtain ⟨hne0, hmem⟩ := Finset.mem_erase.mp hp
        obtain ⟨hab, hd⟩ := (Finset.mem_filter.mp hmem).2
        have hcB : ∀ k, B.content k = A.content (s k) := fun k => by
          unfold SkewSYT.content SkewSYT.pos; rw [hBA]; rfl
        have hsp_lt : s a < s b := adjSwap_lt_of_ne_pair hi hab (fun h => hne0 (Prod.ext h.1 h.2))
        have hne_img : (s a, s b) ≠ pair0 := by
          rintro heq
          have ha1 : a = ⟨i + 1, hi⟩ := s.injective (by rw [(Prod.mk.inj heq).1]; simp [s, adjSwap, pair0])
          have hb1 : b = ⟨i, by omega⟩ := s.injective (by rw [(Prod.mk.inj heq).2]; simp [s, adjSwap, pair0])
          have := Fin.lt_def.mp hab; rw [ha1, hb1] at this; dsimp at this; omega
        refine ⟨(s a, s b), Finset.mem_erase.mpr ⟨hne_img, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hsp_lt, by rw [hcB, hcB]; simp [s, adjSwap, hd]⟩⟩, by simp [s, adjSwap]⟩
      · intro ⟨a, b⟩ _
        have hcB : ∀ k, B.content k = A.content (s k) := fun k => by
          unfold SkewSYT.content SkewSYT.pos; rw [hBA]; rfl
        simp [fX, hcB]
    have hrest_eq := hbij_other (A := S) (B := S') rfl
    let d := S.axialDist i hi
    have hd_cases : 2 ≤ d ∨ d ≤ -2 := by rw [le_abs] at hge; exact hge
    have hdR0 : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd0
    rcases hd_cases with hdpos | hdneg
    · -- `d ≥ 2`: `pair0 ∈ Pset S` and `pair0 ∉ Pset S'`, so `vTriv S = fX S pair0 * vTriv S'`!
      have hmS : pair0 ∈ Pset S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [pair0, Fin.lt_def], hdpos⟩
      have hmS' : pair0 ∉ Pset S' := fun hm => by
        have h2 := (Finset.mem_filter.mp hm).2.2
        have hneg : S'.content pair0.2 - S'.content pair0.1 = -d := by
          simp only [SkewSYT.content, SkewSYT.pos, S', skewSwap, Equiv.trans_apply, pair0, adjSwap,
            swap_apply_left, swap_apply_right, d, SkewSYT.axialDist]; ring
        omega
      have hratio : vTriv S = fX S pair0 * vTriv S' := by
        change ∏ p ∈ Pset S, fX S p = fX S pair0 * ∏ p ∈ Pset S', fX S' p
        rw [← Finset.mul_prod_erase (Pset S) (fX S) hmS, ← Finset.erase_eq_of_notMem hmS', hrest_eq]
      rw [hratio]
      have hdR2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
      have halg : (((1 : ℝ) / (d : ℝ)) : ℂ) * fX S pair0 + ((offAmp d : ℝ) : ℂ) = fX S pair0 := by
        dsimp only [fX, pair0]
        have heq : (S.content ⟨i + 1, hi⟩ : ℝ) - (S.content ⟨i, by omega⟩ : ℝ) = (d : ℝ) := by
          dsimp [d, SkewSYT.axialDist]; push_cast; rfl
        rw [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_inj, heq]
        unfold offAmp
        have h2 : Real.sqrt (1 - 1 / (d : ℝ) ^ 2) =
            ((d : ℝ) - 1) / (d : ℝ) * Real.sqrt (((d : ℝ) + 1) / ((d : ℝ) - 1)) := by
          rw [← Real.sqrt_sq (show 0 ≤ ((d : ℝ) - 1) / (d : ℝ) by positivity), ← Real.sqrt_mul (by positivity)]
          congr 1; field_simp [hdR0, show (d : ℝ) - 1 ≠ 0 by linarith]; ring
        rw [h2]; field_simp [hdR0]; ring
      linear_combination (vTriv S') * halg
    · -- `d ≤ -2`: `pair0 ∉ Pset S` and `pair0 ∈ Pset S'`, so `vTriv S' = fX S' pair0 * vTriv S`!
      have hneg : S'.content pair0.2 - S'.content pair0.1 = -d := by
        simp only [SkewSYT.content, SkewSYT.pos, S', skewSwap, Equiv.trans_apply, pair0, adjSwap,
          swap_apply_left, swap_apply_right, d, SkewSYT.axialDist]; ring
      have hmS : pair0 ∉ Pset S := fun hm => by
        have h2 := (Finset.mem_filter.mp hm).2.2
        have hd_eq : S.content pair0.2 - S.content pair0.1 = d := rfl
        omega
      have hmS' : pair0 ∈ Pset S' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [pair0, Fin.lt_def], by omega⟩
      have hratio : vTriv S' = fX S' pair0 * vTriv S := by
        change ∏ p ∈ Pset S', fX S' p = fX S' pair0 * ∏ p ∈ Pset S, fX S p
        rw [← Finset.mul_prod_erase (Pset S') (fX S') hmS', hrest_eq, Finset.erase_eq_of_notMem hmS]
      rw [hratio]
      have hdR2 : (2 : ℝ) ≤ (-(d : ℝ)) := by exact_mod_cast (show (2 : ℤ) ≤ -d by omega)
      have halg : (((1 : ℝ) / (d : ℝ)) : ℂ) + ((offAmp d : ℝ) : ℂ) * fX S' pair0 = 1 := by
        dsimp only [fX]
        have heq : (S'.content pair0.2 : ℝ) - (S'.content pair0.1 : ℝ) = -(d : ℝ) := by
          exact_mod_cast hneg
        rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_one, Complex.ofReal_inj, heq]
        unfold offAmp
        let t := -(d : ℝ)
        have ht2 : 2 ≤ t := hdR2
        have hprod : Real.sqrt (1 - 1 / (d : ℝ) ^ 2) * Real.sqrt ((t + 1) / (t - 1)) = (t + 1) / t := by
          rw [← Real.sqrt_mul (by
            have : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
            have : 1 / (d : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
            linarith)]
          have hin : (1 - 1 / (d : ℝ) ^ 2) * ((t + 1) / (t - 1)) = ((t + 1) / t) ^ 2 := by
            have hd_eq : (d : ℝ) = -t := by linarith
            rw [hd_eq]; field_simp [show t ≠ 0 by linarith, show t - 1 ≠ 0 by linarith]; ring
          rw [hin, Real.sqrt_sq (by positivity)]
        rw [hprod]
        have hd_eq : (d : ℝ) = -t := by linarith
        rw [hd_eq]; field_simp [show t ≠ 0 by linarith]; ring
      linear_combination (vTriv S) * halg

/-- For a vertical strip `IsVertStrip ν μ`, `vAlt` is an exact `-1`-eigenvector of every
`skewAdjMat i`! -/
theorem skewAdjMat_vAlt {ν μ : YoungDiagram} (h : IsVertStrip ν μ)
    (i : ℕ) (hi : i + 1 < (μ.cells \ ν.cells).card) :
    skewAdjMat i hi *ᵥ vAlt = -vAlt := by
  -- Identical proof to `skewAdjMat_vTriv` with signs flipped!
  funext S
  have hd0 : S.axialDist i hi ≠ 0 := S.axialDist_ne_zero h.1 i hi
  have hnot_pos1 : S.axialDist i hi ≠ 1 := by
    intro hpos1
    have h1 := S.pos_mem ⟨i, by omega⟩
    have h2 := S.pos_mem ⟨i + 1, hi⟩
    unfold SkewSYT.axialDist SkewSYT.content cellContent at hpos1
    rcases lt_trichotomy (S.pos ⟨i, by omega⟩).1 (S.pos ⟨i + 1, hi⟩).1 with hr | hr | hr
    · have hclt : (S.pos ⟨i, by omega⟩).2 < (S.pos ⟨i + 1, hi⟩).2 := by omega
      have hmid_μ : ((S.pos ⟨i + 1, hi⟩).1, (S.pos ⟨i, by omega⟩).2) ∈ μ :=
        μ.up_left_mem le_rfl (le_of_lt hclt) ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp h2).1)
      have hmid_notν : ((S.pos ⟨i + 1, hi⟩).1, (S.pos ⟨i, by omega⟩).2) ∉ ν := fun hm =>
        (Finset.mem_sdiff.mp h1).2 ((YoungDiagram.mem_cells _).mpr (ν.up_left_mem (le_of_lt hr) le_rfl hm))
      have hmid : ((S.pos ⟨i + 1, hi⟩).1, (S.pos ⟨i, by omega⟩).2) ∈ μ.cells \ ν.cells :=
        Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hmid_μ,
          fun hm => hmid_notν ((YoungDiagram.mem_cells _).mp hm)⟩
      have heq := h.2 _ hmid _ h2 rfl
      have h1c := congrArg Prod.snd heq; dsimp at h1c; omega
    · have heq := h.2 _ h1 _ h2 hr
      have := congrArg Fin.val (S.pos_injective heq); dsimp at this; omega
    · have hcle : (S.pos ⟨i + 1, hi⟩).2 ≤ (S.pos ⟨i, by omega⟩).2 := by omega
      have hle := S.mono_of_le h.1 (le_of_lt hr) hcle
      have := Fin.le_iff_val_le_val.mp hle; dsimp at this; omega
  simp only [Matrix.mulVec, dotProduct, Pi.neg_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S)]
  have hdiag : skewAdjMat i hi S S = (((1 : ℝ) / (S.axialDist i hi : ℝ)) : ℂ) := by simp [skewAdjMat]
  rw [hdiag]
  by_cases hneg1 : S.axialDist i hi = -1
  · have hrest : ∑ S' ∈ Finset.univ.erase S, skewAdjMat i hi S S' * vAlt S' = 0 := by
      refine Finset.sum_eq_zero fun S' hS' => ?_
      have hne : S' ≠ S := (Finset.mem_erase.mp hS').1
      have hnot : S'.toEquiv ≠ (adjSwap i hi).trans S.toEquiv := fun he => by
        have hpos' : ∀ k, S'.pos k = S.pos (adjSwap i hi k) := fun k => by unfold SkewSYT.pos; rw [he]; rfl
        have h1' : ¬ ((S.pos ⟨i, by omega⟩).1 ≤ (S.pos ⟨i + 1, hi⟩).1 ∧ (S.pos ⟨i, by omega⟩).2 ≤ (S.pos ⟨i + 1, hi⟩).2) := by
          rintro ⟨hr', hc'⟩
          have := S'.mono_of_le h.1 (a := ⟨i + 1, hi⟩) (b := ⟨i, by omega⟩)
            (by rw [hpos', hpos']; simp [adjSwap]; exact hr') (by rw [hpos', hpos']; simp [adjSwap]; exact hc')
          have := Fin.le_iff_val_le_val.mp this; dsimp at this; omega
        have h2' : ¬ ((S.pos ⟨i + 1, hi⟩).1 ≤ (S.pos ⟨i, by omega⟩).1 ∧ (S.pos ⟨i + 1, hi⟩).2 ≤ (S.pos ⟨i, by omega⟩).2) := by
          rintro ⟨hr', hc'⟩
          have := S.mono_of_le h.1 hr' hc'
          have := Fin.le_iff_val_le_val.mp this; dsimp at this; omega
        unfold SkewSYT.axialDist SkewSYT.content cellContent at hneg1
        by_cases hrr : (S.pos ⟨i, by omega⟩).1 ≤ (S.pos ⟨i + 1, hi⟩).1 <;>
          by_cases hcc : (S.pos ⟨i, by omega⟩).2 ≤ (S.pos ⟨i + 1, hi⟩).2 <;> omega
      simp [skewAdjMat, hne, hnot]
    rw [hrest, add_zero, hneg1]; norm_num
  · have hge : 2 ≤ |S.axialDist i hi| := by rw [le_abs]; omega
    have hinc1 : ¬ ((S.pos ⟨i, by omega⟩).1 ≤ (S.pos ⟨i + 1, hi⟩).1 ∧ (S.pos ⟨i, by omega⟩).2 ≤ (S.pos ⟨i + 1, hi⟩).2) := by
      rintro ⟨hr', hc'⟩
      rcases eq_or_lt_of_le hc' with hceq | hclt
      · have hrlt : (S.pos ⟨i, by omega⟩).1 < (S.pos ⟨i + 1, hi⟩).1 :=
          lt_of_le_of_ne hr' fun hreq => by
            have := congrArg Fin.val (S.pos_injective (Prod.ext hreq hceq)); dsimp at this; omega
        have hre : (S.pos ⟨i, by omega⟩).1 + 1 = (S.pos ⟨i + 1, hi⟩).1 := by
          by_contra hne
          have hmid_μ : ((S.pos ⟨i, by omega⟩).1 + 1, (S.pos ⟨i, by omega⟩).2) ∈ μ :=
            μ.up_left_mem (by omega) (le_of_eq hceq) ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp (S.pos_mem ⟨i + 1, hi⟩)).1)
          have hmid_notν : ((S.pos ⟨i, by omega⟩).1 + 1, (S.pos ⟨i, by omega⟩).2) ∉ ν := fun hm =>
            (Finset.mem_sdiff.mp (S.pos_mem ⟨i, by omega⟩)).2
              ((YoungDiagram.mem_cells _).mpr (ν.up_left_mem (Nat.le_succ _) le_rfl hm))
          let m := S.toEquiv.symm ⟨((S.pos ⟨i, by omega⟩).1 + 1, (S.pos ⟨i, by omega⟩).2),
            Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hmid_μ, fun hm => hmid_notν ((YoungDiagram.mem_cells _).mp hm)⟩⟩
          have hm : S.pos m = ((S.pos ⟨i, by omega⟩).1 + 1, (S.pos ⟨i, by omega⟩).2) := by
            change (S.toEquiv (S.toEquiv.symm _)).1 = _; simp
          have ha := S.pos_col_mono (a := ⟨i, by omega⟩) (b := m) (by rw [hm]) (by rw [hm]; omega)
          have hb := S.pos_col_mono (a := m) (b := ⟨i + 1, hi⟩) (by rw [hm, hceq]) (by rw [hm]; omega)
          have hav := Fin.lt_def.mp ha; have hbv := Fin.lt_def.mp hb; dsimp at hav hbv; omega
        unfold SkewSYT.axialDist SkewSYT.content cellContent at hneg1; rw [hceq, ← hre] at hneg1; omega
      · have hmid_μ : ((S.pos ⟨i + 1, hi⟩).1, (S.pos ⟨i, by omega⟩).2) ∈ μ :=
          μ.up_left_mem le_rfl (le_of_lt hclt) ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp (S.pos_mem ⟨i + 1, hi⟩)).1)
        have hmid_notν : ((S.pos ⟨i + 1, hi⟩).1, (S.pos ⟨i, by omega⟩).2) ∉ ν := fun hm =>
          (Finset.mem_sdiff.mp (S.pos_mem ⟨i, by omega⟩)).2
            ((YoungDiagram.mem_cells _).mpr (ν.up_left_mem hr' le_rfl hm))
        have heq := h.2 _ (Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr hmid_μ,
          fun hm => hmid_notν ((YoungDiagram.mem_cells _).mp hm)⟩) _ (S.pos_mem ⟨i + 1, hi⟩) rfl
        have h1c := congrArg Prod.snd heq; dsimp at h1c; omega
    have hinc2 : ¬ ((S.pos ⟨i + 1, hi⟩).1 ≤ (S.pos ⟨i, by omega⟩).1 ∧ (S.pos ⟨i + 1, hi⟩).2 ≤ (S.pos ⟨i, by omega⟩).2) := by
      rintro ⟨hr', hc'⟩
      have := S.mono_of_le h.1 hr' hc'; have := Fin.le_iff_val_le_val.mp this; dsimp at this; omega
    let S' := skewSwap S i hi hinc1 hinc2
    have hne : S' ≠ S := fun he => by
      have hpos := congrArg (fun X : SkewSYT ν μ => X.pos ⟨i, by omega⟩) he
      simp only [S', skewSwap, SkewSYT.pos, Equiv.trans_apply, adjSwap, swap_apply_left] at hpos
      have := congrArg Fin.val (S.pos_injective hpos); dsimp at this; omega
    have hrest : ∑ U ∈ Finset.univ.erase S, skewAdjMat i hi S U * vAlt U =
        ((offAmp (S.axialDist i hi) : ℝ) : ℂ) * vAlt S' := by
      rw [Finset.sum_eq_single S']
      · simp only [skewAdjMat, ite_eq_right hne, ite_eq_left rfl]
      · intro U hU hUS'
        have hUS := (Finset.mem_erase.mp hU).1
        have hnot : U.toEquiv ≠ (adjSwap i hi).trans S.toEquiv := fun he => hUS' (SkewSYT.ext he)
        simp [skewAdjMat, hUS, hnot]
      · intro hn; exact (hn (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)).elim
    rw [hrest]
    let s := adjSwap i hi
    let Pset (X : SkewSYT ν μ) :=
      Finset.univ.filter fun p : Fin (μ.cells \ ν.cells).card × Fin (μ.cells \ ν.cells).card =>
        p.1 < p.2 ∧ 2 ≤ X.content p.1 - X.content p.2
    let pair0 : Fin (μ.cells \ ν.cells).card × Fin (μ.cells \ ν.cells).card := (⟨i, by omega⟩, ⟨i + 1, hi⟩)
    let fX (X : SkewSYT ν μ) (p : Fin (μ.cells \ ν.cells).card × Fin (μ.cells \ ν.cells).card) : ℂ :=
      ((-(Real.sqrt (((X.content p.1 - X.content p.2 : ℝ) + 1) /
        ((X.content p.1 - X.content p.2 : ℝ) - 1))) : ℝ) : ℂ)
    have hbij_other : ∀ {A B : SkewSYT ν μ} (hBA : B.toEquiv = s.trans A.toEquiv),
        ∏ p ∈ (Pset B).erase pair0, fX B p = ∏ p ∈ (Pset A).erase pair0, fX A p := by
      intro A B hBA
      refine Finset.prod_bij (fun p _ => (s p.1, s p.2)) ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        obtain ⟨hne0, hmem⟩ := Finset.mem_erase.mp hp
        obtain ⟨hab, hd⟩ := (Finset.mem_filter.mp hmem).2
        have hcB : ∀ k, B.content k = A.content (s k) := fun k => by
          unfold SkewSYT.content SkewSYT.pos; rw [hBA]; rfl
        rw [hcB, hcB] at hd
        have hsp_lt : s a < s b := adjSwap_lt_of_ne_pair hi hab (fun h => hne0 (Prod.ext h.1 h.2))
        have hne_img : (s a, s b) ≠ pair0 := by
          rintro heq
          have ha1 : a = ⟨i + 1, hi⟩ := s.injective (by rw [(Prod.mk.inj heq).1]; simp [s, adjSwap, pair0])
          have hb1 : b = ⟨i, by omega⟩ := s.injective (by rw [(Prod.mk.inj heq).2]; simp [s, adjSwap, pair0])
          have := Fin.lt_def.mp hab; rw [ha1, hb1] at this; dsimp at this; omega
        exact Finset.mem_erase.mpr ⟨hne_img, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp_lt, hd⟩⟩
      · intro p _ q _ heq; exact Prod.ext (s.injective (Prod.mk.inj heq).1) (s.injective (Prod.mk.inj heq).2)
      · intro ⟨a, b⟩ hp
        obtain ⟨hne0, hmem⟩ := Finset.mem_erase.mp hp
        obtain ⟨hab, hd⟩ := (Finset.mem_filter.mp hmem).2
        have hcB : ∀ k, B.content k = A.content (s k) := fun k => by
          unfold SkewSYT.content SkewSYT.pos; rw [hBA]; rfl
        have hsp_lt : s a < s b := adjSwap_lt_of_ne_pair hi hab (fun h => hne0 (Prod.ext h.1 h.2))
        have hne_img : (s a, s b) ≠ pair0 := by
          rintro heq
          have ha1 : a = ⟨i + 1, hi⟩ := s.injective (by rw [(Prod.mk.inj heq).1]; simp [s, adjSwap, pair0])
          have hb1 : b = ⟨i, by omega⟩ := s.injective (by rw [(Prod.mk.inj heq).2]; simp [s, adjSwap, pair0])
          have := Fin.lt_def.mp hab; rw [ha1, hb1] at this; dsimp at this; omega
        refine ⟨(s a, s b), Finset.mem_erase.mpr ⟨hne_img, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hsp_lt, by rw [hcB, hcB]; simp [s, adjSwap, hd]⟩⟩, by simp [s, adjSwap]⟩
      · intro ⟨a, b⟩ _
        have hcB : ∀ k, B.content k = A.content (s k) := fun k => by
          unfold SkewSYT.content SkewSYT.pos; rw [hBA]; rfl
        simp [fX, hcB]
    have hrest_eq := hbij_other (A := S) (B := S') rfl
    let d := S.axialDist i hi
    have hd_cases : 2 ≤ d ∨ d ≤ -2 := by rw [le_abs] at hge; exact hge
    have hdR0 : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd0
    rcases hd_cases with hdpos | hdneg
    · -- `d ≥ 2`: `pair0 ∉ Pset S`, `pair0 ∈ Pset S'` with `S'.content pair0.1 - S'.content pair0.2 = d`!
      have hposS' : S'.content pair0.1 - S'.content pair0.2 = d := by
        simp only [SkewSYT.content, SkewSYT.pos, S', skewSwap, Equiv.trans_apply, pair0, adjSwap,
          swap_apply_left, swap_apply_right, d, SkewSYT.axialDist]
      have hmS : pair0 ∉ Pset S := fun hm => by
        have h2 := (Finset.mem_filter.mp hm).2.2
        have hd_eq : S.content pair0.2 - S.content pair0.1 = d := rfl
        omega
      have hmS' : pair0 ∈ Pset S' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [pair0, Fin.lt_def], by omega⟩
      have hratio : vAlt S' = fX S' pair0 * vAlt S := by
        change ∏ p ∈ Pset S', fX S' p = fX S' pair0 * ∏ p ∈ Pset S, fX S p
        rw [← Finset.mul_prod_erase (Pset S') (fX S') hmS', hrest_eq, Finset.erase_eq_of_notMem hmS]
      rw [hratio]
      have hdR2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
      have halg : (((1 : ℝ) / (d : ℝ)) : ℂ) + ((offAmp d : ℝ) : ℂ) * fX S' pair0 = -1 := by
        dsimp only [fX]
        have heq : (S'.content pair0.1 : ℝ) - (S'.content pair0.2 : ℝ) = (d : ℝ) := by exact_mod_cast hposS'
        rw [← Complex.ofReal_mul, ← Complex.ofReal_add, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp,
          Complex.ofReal_inj, heq]
        unfold offAmp
        have hprod : Real.sqrt (1 - 1 / (d : ℝ) ^ 2) * Real.sqrt (((d : ℝ) + 1) / ((d : ℝ) - 1)) = ((d : ℝ) + 1) / (d : ℝ) := by
          rw [← Real.sqrt_mul (by
            have : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
            have : 1 / (d : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
            linarith)]
          have hin : (1 - 1 / (d : ℝ) ^ 2) * (((d : ℝ) + 1) / ((d : ℝ) - 1)) = (((d : ℝ) + 1) / (d : ℝ)) ^ 2 := by
            field_simp [hdR0, show (d : ℝ) - 1 ≠ 0 by linarith]; ring
          rw [hin, Real.sqrt_sq (by positivity)]
        rw [mul_neg, hprod]; field_simp [hdR0]; ring
      linear_combination (vAlt S) * halg
    · -- `d ≤ -2`: `pair0 ∈ Pset S`, `pair0 ∉ Pset S'`, `vAlt S = fX S pair0 * vAlt S'`!
      have hposS : S.content pair0.1 - S.content pair0.2 = -d := by
        unfold d SkewSYT.axialDist; dsimp [pair0]; ring
      have hnegS' : S'.content pair0.1 - S'.content pair0.2 = d := by
        simp only [SkewSYT.content, SkewSYT.pos, S', skewSwap, Equiv.trans_apply, pair0, adjSwap,
          swap_apply_left, swap_apply_right, d, SkewSYT.axialDist]
      have hmS : pair0 ∈ Pset S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [pair0, Fin.lt_def], by omega⟩
      have hmS' : pair0 ∉ Pset S' := fun hm => by
        have h2 := (Finset.mem_filter.mp hm).2.2; omega
      have hratio : vAlt S = fX S pair0 * vAlt S' := by
        change ∏ p ∈ Pset S, fX S p = fX S pair0 * ∏ p ∈ Pset S', fX S' p
        rw [← Finset.mul_prod_erase (Pset S) (fX S) hmS, ← Finset.erase_eq_of_notMem hmS', hrest_eq]
      rw [hratio]
      have hdR2 : (2 : ℝ) ≤ (-(d : ℝ)) := by exact_mod_cast (show (2 : ℤ) ≤ -d by omega)
      have halg : (((1 : ℝ) / (d : ℝ)) : ℂ) * fX S pair0 + ((offAmp d : ℝ) : ℂ) = -fX S pair0 := by
        dsimp only [fX]
        have heq : (S.content pair0.1 : ℝ) - (S.content pair0.2 : ℝ) = -(d : ℝ) := by exact_mod_cast hposS
        rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_neg, Complex.ofReal_inj, heq]
        unfold offAmp
        let t := -(d : ℝ)
        have ht2 : 2 ≤ t := hdR2
        have h2 : Real.sqrt (1 - 1 / (d : ℝ) ^ 2) =
            (t - 1) / t * Real.sqrt ((t + 1) / (t - 1)) := by
          rw [← Real.sqrt_sq (show 0 ≤ (t - 1) / t by positivity), ← Real.sqrt_mul (by positivity)]
          congr 1; have hd_eq : (d : ℝ) = -t := by linarith
          rw [hd_eq]; field_simp [show t ≠ 0 by linarith, show t - 1 ≠ 0 by linarith]; ring
        rw [h2]; have hd_eq : (d : ℝ) = -t := by linarith
        rw [hd_eq]; field_simp [show t ≠ 0 by linarith]; ring
      linear_combination (vAlt S') * halg

end PieriRules
end YoungPieri
end SecantCubic
