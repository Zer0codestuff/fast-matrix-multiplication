import SecantCubic.CubicProjection
import SecantCubic.ColoredPencil

/-!
# Reserved and physical coordinates in a partially symmetric cubic

An ordering of the three positions gives a slice coordinate. Equality of
coordinates forces equality of the reserved label and of the unordered pair
of physical labels. This also works when the positions are reordered separately
at each nonzero matrix entry.
-/

noncomputable section

namespace SecantCubic

open Finset
open scoped Classical

abbrev Slots (κ : CubicFormat) := Σ c : κ.Color, Fin (κ.mult c)

def slotOrder (κ : CubicFormat) : Fin 3 ≃ Slots κ :=
  Fintype.equivOfCardEq (by simp [Slots, Fintype.card_sigma, κ.sum_mult])

variable {κ : CubicFormat} {d : ℕ}

def sliceIndex (e : Fin 3 ≃ Slots κ) (u v w : Fin d) : SymBasisIdx κ (balancedDim κ d) :=
  fun c => sortTuple (fun j => ![u, v, w] (e.symm ⟨c, j⟩))

theorem pure_sliceIndex (e : Fin 3 ≃ Slots κ) (u v w : Fin d)
    (X : SymFactors κ (balancedDim κ d)) :
    pureTensor X (sliceIndex e u v w) =
      X (e 0).1 u * X (e 1).1 v * X (e 2).1 w := by
  let l := ![u, v, w]
  let g : Slots κ → ℂ := fun s => X s.1 (l (e.symm s))
  have h : pureTensor X (sliceIndex e u v w) = ∏ s : Slots κ, g s := by
    unfold pureTensor
    rw [Fintype.prod_sigma]
    refine prod_congr rfl fun c _ => ?_
    exact Equiv.prod_comp (Tuple.sort (fun j => l (e.symm ⟨c, j⟩)))
      (fun j => g ⟨c, j⟩)
  rw [h, ← Equiv.prod_comp e g, Fin.prod_univ_three]
  simp [g, l, mul_assoc]

theorem exists_color_order {z x y : κ.Color} (h : ColorTriple κ z x y) :
    ∃ e : Fin 3 ≃ Slots κ, (e 0).1 = z ∧ (e 1).1 = x ∧ (e 2).1 = y := by
  let f := ![z, x, y]
  have hc (c : κ.Color) : Fintype.card {i // f i = c} = Fintype.card (Fin (κ.mult c)) := by
    rw [Fintype.card_subtype, Fintype.card_fin, Finset.card_filter, Fin.sum_univ_three]
    have hh := h c
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    split_ifs at * <;> grind
  let E := (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight fun c => Fintype.equivOfCardEq (hc c))
  exact ⟨E, rfl, rfl, rfl⟩

/-- All the same uncolored coordinates occur, detected by setting one to zero. -/
private theorem mem_of_slice_eq {e e' : Fin 3 ≃ Slots κ} {u v w u' v' w' : Fin d}
    (h : sliceIndex e u v w = sliceIndex e' u' v' w') (z : Fin d) :
    (u = z ∨ v = z ∨ w = z) ↔ (u' = z ∨ v' = z ∨ w' = z) := by
  let X : SymFactors κ (balancedDim κ d) := fun _ i => if i = z then 0 else 1
  have he := congrArg (pureTensor X) h
  rw [pure_sliceIndex, pure_sliceIndex] at he
  have h0 := congrArg (fun t : ℂ => t = 0) he
  have hi := Iff.of_eq h0
  simp [X] at hi
  tauto

theorem slice_eq_labels {I Y : Type} {res : I → Fin d} {phys : Y → Fin d}
    (hr : Function.Injective res) (hp : Function.Injective phys)
    (hne : ∀ i p, res i ≠ phys p)
    {e e' : Fin 3 ≃ Slots κ} {i j : I} {p q p' q' : Y}
    (h : sliceIndex e (res i) (phys p) (phys q) =
      sliceIndex e' (res j) (phys p') (phys q')) :
    i = j ∧ ((p = p' ∧ q = q') ∨ (p = q' ∧ q = p')) := by
  have hi := (mem_of_slice_eq h (res i)).mp (.inl rfl)
  have he : i = j := by
    rcases hi with h₁ | h₂ | h₃
    · exact hr h₁.symm
    · exact (hne _ _ h₂.symm).elim
    · exact (hne _ _ h₃.symm).elim
  have phys_iff (a : Y) : (p = a ∨ q = a) ↔ (p' = a ∨ q' = a) := by
    simpa only [hne, false_or, hp.eq_iff] using mem_of_slice_eq h (phys a)
  have h₁ := (phys_iff p).mp (.inl rfl)
  have h₂ := (phys_iff q).mp (.inr rfl)
  have h₃ := (phys_iff p').mpr (.inl rfl)
  have h₄ := (phys_iff q').mpr (.inr rfl)
  exact ⟨he, by grind⟩

/-- Realize arbitrary symmetric slice values, including repeated physical labels. -/
theorem exists_slice_tensor (κ : CubicFormat) {I Y : Type} {res : I → Fin d} {phys : Y → Fin d}
    (hr : Function.Injective res) (hp : Function.Injective phys) (hne : ∀ i p, res i ≠ phys p)
    (Q : I → Y → Y → ℂ) (hs : ∀ i p q, Q i p q = Q i q p) :
    ∃ T : SymTensor κ (balancedDim κ d), ∀ (e : Fin 3 ≃ Slots κ) i p q,
      T (sliceIndex e (res i) (phys p) (phys q)) = Q i p q := by
  let A := (Fin 3 ≃ Slots κ) × I × Y × Y
  let f : A → SymBasisIdx κ (balancedDim κ d) := fun ⟨e, i, p, q⟩ =>
    sliceIndex e (res i) (phys p) (phys q)
  let g : A → ℂ := fun ⟨_, i, p, q⟩ => Q i p q
  have fac : g.FactorsThrough f := by
    rintro ⟨e, i, p, q⟩ ⟨e', j, p', q'⟩ h
    obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := slice_eq_labels hr hp hne
      (e := e) (e' := e') (i := i) (p := p) (q := q) (j := j) (p' := p') (q' := q') h
    · rfl
    · exact hs _ _ _
  exact ⟨Function.extend f g 0, fun e i p q => fac.extend_apply 0 (e, i, p, q)⟩

end SecantCubic
