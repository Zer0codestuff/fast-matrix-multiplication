module
public import Tapes.Exceptional

/-! Five consecutive horizontal translates cannot fit in a row of length four. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

namespace Rows

abbrev Short (K : Type) := Fin 4 → K
abbrev Long (K : Type) := Fin 5 → K
variable (v : Short K)

def low : Long K := ![v 0,v 1,v 2,v 3,0]
def high : Long K := ![0,v 0,v 1,v 2,v 3]
def put (x : Bit) := if x = 0 then low v else high v
def move (x : Ax) (t : Bit) (v : Short K) : Long K :=
  if t = x.2 then put v x.1 else 0

theorem low_zero : low (0 : Short K) = 0 := by
  ext i; fin_cases i <;> rfl
theorem high_zero : high (0 : Short K) = 0 := by
  ext i; fin_cases i <;> rfl
theorem move_zero (x : Ax) (t : Bit) : move x t (0 : Short K) = 0 := by
  simp [move,put,low_zero,high_zero]

theorem low_inj {v : Short K} (h : low v = 0) : v = 0 := by
  ext i; have he := congrFun h i.castSucc; fin_cases i <;> exact he
theorem high_inj {v : Short K} (h : high v = 0) : v = 0 := by
  ext i; have he := congrFun h i.succ; fin_cases i <;> exact he

theorem transfer {v w : Short K} (h : low w = high v) :
    w 0 = 0 ∧ w 1 = v 0 ∧ w 2 = v 1 ∧ w 3 = v 2 ∧ v 3 = 0 :=
  ⟨congrFun h 0,congrFun h 1,congrFun h 2,congrFun h 3,(congrFun h 4).symm⟩

theorem chain {w : ℕ → Short K}
    (h : ∀ i, i < 4 → low (w (i+1)) = high (w i)) :
    ∀ i, i ≤ 4 → w i = 0 := by
  have a := transfer (h 0 (by decide))
  have b := transfer (h 1 (by decide))
  have c := transfer (h 2 (by decide))
  have d := transfer (h 3 (by decide))
  have z : w 0 = 0 := by
    ext i
    fin_cases i
    · exact a.2.1.symm.trans (b.2.2.1.symm.trans (c.2.2.2.1.symm.trans d.2.2.2.2))
    · exact a.2.2.1.symm.trans (b.2.2.2.1.symm.trans c.2.2.2.2)
    · exact a.2.2.2.1.symm.trans b.2.2.2.2
    exact a.2.2.2.2
  intro i hi
  induction i with
  | zero => exact z
  | succ i ih =>
    apply low_inj
    rw [h i (by omega),ih (by omega),high_zero]

theorem longer {w : ℕ → Short K}
    (h : ∀ i, i < 5 → low (w (i+1)) = high (w i)) :
    ∀ i, i ≤ 5 → w i = 0 := by
  have c := chain (w:=w) fun i hi => h i (by omega)
  intro i hi
  by_cases he : i ≤ 4
  · exact c _ he
  rw [show i = 5 by omega]
  apply low_inj
  rw [h 4 (by decide),c 4 le_rfl,high_zero]

end Rows
end Tapes.Rect
