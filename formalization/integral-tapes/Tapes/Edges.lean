module
public import Tapes.Squares

/-! After the first block vanishes, every remaining entry is connected to a chosen edge. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

namespace Rows.Squares
variable {e : First K} {f : Second K} (h : Squares e f)
include h

theorem swap (i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 2) (x y : Ax) (t : Bit) :
    f (i+y.1.val) (j+y.2.val) x t = f (i+x.1.val) (j+x.2.val) y t := by
  simpa only [h.first_zero i j hi hj,move_zero,add_zero] using h.sq i j hi hj x y t

theorem inside_zero (i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 2) (x : Ax) (t : Bit) :
    f (i+1) (j+1) x t = 0 := by
  rw [h.interior i j hi hj,h.first_zero i j hi hj,move_zero]

theorem edge_zero (i j : ℕ) (hi : i ≤ 6) (hj : j ≤ 3) (t : Bit) :
    f i j (0,1) t = 0 := by
  cases i with
  | zero => exact h.fc _ _ _ hi hj (by simp [Chosen]) _
  | succ i =>
    cases j with
    | succ j => exact h.inside_zero i j (by omega) (by omega) _ _
    | zero =>
      by_cases hl : i+1 ≤ 5
      · exact (h.swap _ 0 hl (by decide) (0,1) (0,0) t).trans
          (h.inside_zero i 0 (by omega) (by decide) _ _)
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      exact (h.swap (i+1) 0 (by omega) (by decide) (0,1) (1,0) t).trans
        (h.inside_zero i 0 (by omega) (by decide) _ _)

theorem second_zero (i j : ℕ) (hi : i ≤ 6) (hj : j ≤ 3) (x : Ax) (t : Bit) :
    f i j x t = 0 := by
  obtain ⟨a,b⟩ := x
  rcases bits a with rfl|rfl <;> rcases bits b with rfl|rfl
  · cases i with
    | zero =>
      cases j with
      | zero => exact h.fc _ _ _ hi hj (by simp [Chosen]) _
      | succ j =>
        exact (h.swap 0 j (by decide) (by omega) (0,0) (0,1) t).trans
          (h.edge_zero _ _ hi (by omega) _)
    | succ i =>
      cases j with
      | zero =>
        exact (h.swap i 0 (by omega) (by decide) (0,0) (1,0) t).trans
          (h.fc _ _ _ (by simp; omega) (by decide) (by simp [Chosen]) _)
      | succ j => exact h.inside_zero i j (by omega) (by omega) _ _
  · exact h.edge_zero i j hi hj t
  · cases j with
    | zero => exact h.fc _ _ _ hi hj (by simp [Chosen]) _
    | succ j =>
      cases i with
      | zero =>
        exact (h.swap 0 j (by decide) (by omega) (1,0) (0,1) t).trans
          (h.edge_zero _ _ (by decide) (by simp; omega) _)
      | succ i => exact h.inside_zero _ _ (by omega) (by omega) _ _
  exact h.fc _ _ _ hi hj (by simp [Chosen]) _
end Rows.Squares
end Tapes.Rect
