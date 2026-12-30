import SecantQuant.PfaffianPerm

noncomputable section
namespace SecantQuant
open Finset Matrix
open scoped Classical ComplexOrder

/-- Duplicate-row vanishing for skew-symmetric matrices:
if `Sᵀ = -S` and two distinct indices `a < b` satisfy `S a b = 0` and `∀ k, S a k = S b k`,
then `pfaffian S A = 0` for every subset `A` containing both `a` and `b`. -/
theorem pfaffian_eq_zero_of_duplicate_row {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    (hskew : Sᵀ = -S) {a b : Fin N} (hab : a < b)
    (_hdiag : S a b = 0) (hrow : ∀ k, S a k = S b k)
    {A : Finset (Fin N)} (ha : a ∈ A) (hb : b ∈ A) :
    pfaffian S A = 0 := by
  let e := A.orderEmbOfFin (rfl : A.card = A.card)
  have he : Set.range e = (A : Set (Fin N)) := Finset.range_orderEmbOfFin _ _
  have mem (x : Fin N) (hx : x ∈ A) : ∃ t, e t = x := by
    change x ∈ Set.range e
    rw [he]
    exact hx
  obtain ⟨i, hi⟩ := mem a ha
  obtain ⟨j, hj⟩ := mem b hb
  have hn : i ≠ j := fun h => hab.ne (hi.symm.trans ((congrArg e h).trans hj))
  let M := S.submatrix e e
  have hm : Mᵀ = -M := by
    ext x y
    exact congrArg (fun B : Matrix (Fin N) (Fin N) ℂ => B (e x) (e y)) hskew
  have hr (k) : M i k = M j k := by simp [M, hi, hj, hrow]
  let σ := Equiv.swap i j
  have hs (x y) : M (σ x) y = M x y := by
    by_cases h : x = i
    · subst h; simp [σ, hr]
    by_cases h' : x = j
    · subst h'; simp [σ, hr]
    rw [Equiv.swap_apply_of_ne_of_ne h h']
  have flip (x y) : M x y = -M y x := congrArg (fun B : Matrix _ _ ℂ => B y x) hm
  have heq : M.submatrix σ σ = M := by
    ext x y
    rw [submatrix_apply, hs, flip, hs, ← flip]
  have h := pfaffian_submatrix_perm_univ hm σ
  rw [heq, Equiv.Perm.sign_swap hn] at h
  norm_num at h
  have heim : (univ : Finset (Fin A.card)).image e = A := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    exact Set.ext_iff.mp he x
  have hp : pfaffian M univ = pfaffian S A := by
    unfold M
    rw [pfaffian_submatrix_strictMono S e.strictMono, heim]
  rw [← hp]
  linear_combination h / 2
end SecantQuant
