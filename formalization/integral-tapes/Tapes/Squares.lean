module
public import Tapes.Chain

/-! Commuting squares force the first block of off-diagonal entries to vanish. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

namespace Rows

abbrev First (K : Type) := ℕ → ℕ → Ax → Short K
abbrev Second (K : Type) := ℕ → ℕ → Ax → Bit → Long K

def Chosen (i j : ℕ) (x : Ax) := (i = 0 ∨ x.1 = 1) ∧ (j = 0 ∨ x.2 = 1)

structure Squares (e : First K) (f : Second K) : Prop where
  ec : ∀ i j x, i ≤ 5 → j ≤ 2 → Chosen i j x → e i j x = 0
  fc : ∀ i j x, i ≤ 6 → j ≤ 3 → Chosen i j x → ∀ t, f i j x t = 0
  sq : ∀ i j, i ≤ 5 → j ≤ 2 → ∀ (x y : Ax) (t : Bit),
    f (i+y.1.val) (j+y.2.val) x t + move x t (e i j y) =
    f (i+x.1.val) (j+x.2.val) y t + move y t (e i j x)

namespace Squares
variable {e : First K} {f : Second K} (h : Squares e f)
include h

theorem interior (i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 2) (x : Ax) (t : Bit) :
    f (i+1) (j+1) x t = move (1,1) t (e i j x) := by
  have E := h.sq i j hi hj x (1,1) t
  rw [h.ec i j (1,1) hi hj (by simp [Chosen]),move_zero,add_zero,
    h.fc _ _ (1,1) (by have := bit_le x.1; omega) (by have := bit_le x.2; omega)
      (by simp [Chosen]),zero_add] at E
  exact E

theorem front (i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 2) (x : Ax) :
    f (i+1) (j+1) x 0 = 0 := h.interior i j hi hj x 0

theorem back (i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 2) (x : Ax) :
    f (i+1) (j+1) x 1 = high (e i j x) := h.interior i j hi hj x 1

theorem side (i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 2) (hn : 1 ≤ i) :
    f i j (0,1) 0 = low (e i j (0,1)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have E := h.sq (k+1) j hi hj (0,0) (0,1) 0
  simp only [Fin.val_zero,Fin.val_one,add_zero,h.front k j (by omega) hj,zero_add] at E
  change low (e _ _ (0,1)) = f _ _ (0,1) 0 + 0 at E
  exact (E.trans (add_zero _)).symm

theorem edge (i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 2) :
    f i (j+1) (1,0) 0 + high (e i j (0,1)) = f (i+1) j (0,1) 0 := by
  have E := h.sq i j hi hj (1,0) (0,1) 0
  change _ + high _ = _ + 0 at E
  exact E.trans (add_zero _)

theorem east (i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 2) : e i j (0,1) = 0 := by
  have c : ∀ k, k < 4 → low (e (k+1+1) j (0,1)) = high (e (k+1) j (0,1)) := by
    intro k hk
    have H := h.edge (k+1) j (by omega) hj
    rw [h.front k j (by omega) hj,zero_add,h.side _ _ (by omega) hj (by omega)] at H
    exact H.symm
  cases i with
  | zero => exact h.ec _ _ _ hi hj (by simp [Chosen])
  | succ i => exact chain (w:=fun r => e (r+1) j (0,1)) c i (by omega)

theorem upper (i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 2) (hn : 1 ≤ j) :
    e i j (0,0) = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  refine longer (w:=fun r => e r (j+1) (0,0)) ?_ i hi
  intro k hk
  have E := h.sq (k+1) (j+1) (by omega) hj (0,0) (0,1) 1
  simp only [Fin.val_zero,Fin.val_one,add_zero,h.back k _ (by omega) hj,
    h.back k j (by omega) (by omega),h.east k j (by omega) (by omega),high_zero,zero_add] at E
  change high _ + 0 = low _ at E
  exact ((add_zero _).symm.trans E).symm

theorem origin (i : ℕ) (hi : i ≤ 5) : e i 0 (0,0) = 0 := by
  cases i with
  | zero => exact h.ec _ _ _ hi (by decide) (by simp [Chosen])
  | succ i =>
    have E := h.sq (i+1) 1 hi (by decide) (0,0) (1,0) 1
    change f (i+1+1) (0+1) (0,0) 1 + 0 = f (i+1) (0+1) (1,0) 1 + 0 at E
    rw [add_zero,add_zero,h.back _ _ hi (by decide),h.back _ _ (by omega) (by decide),
      h.ec i 0 (1,0) (by omega) (by decide) (by simp [Chosen]),high_zero] at E
    exact high_inj E

theorem corner (i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 2) : e i j (0,0) = 0 := by
  by_cases hn : j = 0
  · subst j; exact h.origin i hi
  exact h.upper i j hi hj (by omega)

theorem west (i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 2) : e i j (1,0) = 0 := by
  cases j with
  | zero => exact h.ec _ _ _ hi hj (by simp [Chosen])
  | succ j =>
    have E := h.edge i j hi (by omega)
    rw [h.east _ _ hi (by omega),high_zero,add_zero] at E
    have hf : f (i+1) j (0,1) 0 = 0 := by
      cases j with
      | zero =>
        by_cases hl : i+1 ≤ 5
        · rw [h.side _ _ hl (by decide) (by omega),h.east _ _ hl (by decide),low_zero]
        rw [← E]
        obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
        exact h.front i 0 (by omega) (by decide) _
      | succ j => exact h.front _ _ hi (by omega) _
    have H := h.sq i (j+1) hi hj (0,0) (1,0) 0
    change f (i+1) (j+1) (0,0) 0 + low (e i (j+1) (1,0)) =
      f i (j+1) (1,0) 0 + high (e i (j+1) (0,0)) at H
    rw [h.front _ _ hi (by omega),h.corner _ _ hi hj,high_zero,E,hf,zero_add,zero_add] at H
    exact low_inj H

theorem first_zero (i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 2) (x : Ax) : e i j x = 0 := by
  obtain ⟨a,b⟩ := x
  rcases bits a with rfl|rfl <;> rcases bits b with rfl|rfl
  · exact h.corner i j hi hj
  · exact h.east i j hi hj
  · exact h.west i j hi hj
  exact h.ec i j _ hi hj (by simp [Chosen])

end Squares
end Rows
end Tapes.Rect
