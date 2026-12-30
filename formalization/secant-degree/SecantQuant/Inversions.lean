import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace SecantQuant
open Finset

/-- Count inversions by expanding the sign product over the strict upper triangle. -/
lemma perm_sign_eq_neg_one_pow_inv {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) =
      (-1 : ℂ) ^ (Finset.univ.filter fun p : Fin r × Fin r => p.1 < p.2 ∧ σ p.2 < σ p.1).card := by
  rw [σ.sign_eq_prod_prod_Ioi, Units.coe_prod, Int.cast_prod,
    ← Finset.prod_const, Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Units.coe_prod, Int.cast_prod]
  have hI : Ioi i = univ.filter (i < ·) := by ext; simp
  rw [hI, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with h | h <;> simp [hij, h, h.not_gt]
  · simp [hij]

end SecantQuant
