import Packed
namespace M3Graph
namespace Ops

private def RowSpec (n c : Nat) (row : List Bool) : Prop :=
  ∀ k ≤ n, row[k]? = some (decide (k ≤ c))

private theorem row_init (n : Nat) :
    RowSpec n 0 (true :: List.replicate n false) := by
  intro k hk
  cases k with
  | zero => rfl
  | succ k =>
    simp [List.getElem?_replicate_of_lt (show k < n by omega)]

private theorem row_step {n c : Nat} {row : List Bool} (h : RowSpec n c row) (x : Bool) :
    RowSpec n (c + if x then 1 else 0) (bool.countStep row x) := by
  intro k hk
  cases k with
  | zero => simp [countStep,bool]
  | succ k =>
    have h0 := h k (by omega)
    have h1 := h (k+1) hk
    simp only [countStep,List.getElem?_cons_succ,List.getElem?_zipWith,List.getElem?_tail,h0,h1]
    cases x <;> simp [bool] <;> omega

private theorem row_fold {n c : Nat} {row : List Bool} (h : RowSpec n c row)
    (L : List β) (p : β → Bool) :
    RowSpec n (c + (L.filter p).length)
      (L.foldl (fun row x => bool.countStep row (p x)) row) := by
  induction L generalizing c row with
  | nil => simpa using h
  | cons x xs ih =>
    rw [List.foldl_cons]
    have hh := ih (row_step h (p x))
    simp only [List.filter_cons] at *
    split
    · rename_i hp
      simpa [hp,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
    · rename_i hp
      simpa [hp] using hh

theorem ge_bool (n : Nat) (L : List β) (p : β → Bool) :
    bool.ge n L p = decide (n ≤ (L.filter p).length) := by
  have h := row_fold (row_init n) L p n (Nat.le_refl n)
  simp only [Nat.zero_add] at h
  unfold ge countRow
  change ((L.foldl (fun row x => bool.countStep row (p x)) (true :: List.replicate n false))[n]?).getD false = _
  simp [h]

theorem le_bool (n : Nat) (L : List β) (p : β → Bool) :
    bool.le n L p = decide ((L.filter p).length ≤ n) := by
  change (!bool.ge (n+1) L p) = _
  rw [ge_bool]
  by_cases h : n+1 ≤ (L.filter p).length <;> simp [h,show ((L.filter p).length ≤ n) ↔ ¬ n+1 ≤ (L.filter p).length by omega]

theorem exactly_bool (n : Nat) (L : List β) (p : β → Bool) :
    bool.exactly n L p = decide ((L.filter p).length = n) := by
  change (bool.ge n L p && bool.le n L p) = _
  rw [ge_bool,le_bool]
  by_cases h : n ≤ (L.filter p).length <;> by_cases h' : (L.filter p).length ≤ n <;> simp [h,h',show ((L.filter p).length = n) ↔ (n ≤ (L.filter p).length ∧ (L.filter p).length ≤ n) by omega]

theorem all_bool (L : List β) (p : β → Bool) :
    bool.all L p = L.all p := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    change (p x && bool.all xs p) = (p x && xs.all p)
    rw [ih]
theorem any_bool (L : List β) (p : β → Bool) :
    bool.any L p = L.any p := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    change (p x || bool.any xs p) = (p x || xs.any p)
    rw [ih]

end Ops
end M3Graph
