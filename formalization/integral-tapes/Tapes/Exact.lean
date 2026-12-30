module
public import Tapes.Lower
public import Tapes.LaurentRank

/-! Exact geometric and Laurent border ranks over every base field. -/
@[expose] public section
noncomputable section
namespace Tapes.Laurent

theorem laurentUpper (K : Type) [Field K] (n : ℕ) (m : Bool)
    (hl : 1 ≤ n) (hu : n ≤ if m then 4 else 7) :
    laurentLE (if m then 3*n-1 else 3*n+1) (mm K n m) := by
  obtain ⟨_,h⟩ := certified n m hl hu
  exact tapeLaurent h (basis K) (basis K) (basis K)

theorem laurentLower (K : Type) [Field K] (n : ℕ) (m : Bool)
    (hl : 1 ≤ n) (hu : n ≤ if m then 4 else 7) {r : ℕ}
    (h : laurentLE r (mm K n m)) : (if m then 3*n-1 else 3*n+1) ≤ r := by
  let j := algebraMap K (AlgebraicClosure K)
  have he : j ∘ mm K n m = mm (AlgebraicClosure K) n m := by
    funext i
    rw [Function.comp_apply,mmEntry _ n m hl hu,mmEntry _ n m hl hu]
    split <;> simp
  have b := h.baseChange j
  rw [he] at b
  exact lower _ _ _ hl hu b

theorem exactLaurent (K : Type) [Field K] (n : ℕ) (m : Bool)
    (hl : 1 ≤ n) (hu : n ≤ if m then 4 else 7) :
    IsLeast {r | laurentLE r (mm K n m)} (if m then 3*n-1 else 3*n+1) :=
  ⟨laurentUpper K n m hl hu,fun _ h => laurentLower K n m hl hu h⟩

/-- Both minima are exact. The first uses the algebraic closure, the second
uses Laurent polynomial coefficients over the supplied field itself. -/
theorem exactRanks (K : Type) [Field K] (n : ℕ) (m : Bool)
    (hl : 1 ≤ n) (hu : n ≤ if m then 4 else 7) :
    IsLeast {r | borderLE r (mm (AlgebraicClosure K) n m)} (if m then 3*n-1 else 3*n+1) ∧
    IsLeast {r | laurentLE r (mm K n m)} (if m then 3*n-1 else 3*n+1) :=
  ⟨exactGeometric K n m hl hu,exactLaurent K n m hl hu⟩

end Tapes.Laurent
