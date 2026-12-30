import SecantCubic.Polarization
import SecantThreshold.Flattening
import SecantThreshold.Phase
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section

namespace SecantCubic

open Finset Matrix MvPolynomial Filter
open scoped Kronecker

section MonotoneCard

/-- Cardinality of monotone tuples `Fin k -> Fin d` equals `choose (d + k - 1) k` for `d >= 1`,
and in particular for `k = 2` equals `d * (d + 1) / 2`. -/
theorem card_monotoneTuple_two (d : ℕ) :
    Fintype.card (MonotoneTuple d 2) = d * (d + 1) / 2 := by
  let S : Finset (Fin d × Fin d) := univ.filter fun p => p.1 ≤ p.2
  have heq : Fintype.card (MonotoneTuple d 2) = S.card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨f, hf⟩ => ⟨(f 0, f 1), mem_filter.mpr ⟨mem_univ _, hf (by decide)⟩⟩
        invFun := fun ⟨⟨a, b⟩, h⟩ =>
          ⟨![a, b], fun i j hij => by
            fin_cases i <;> fin_cases j <;> simp_all [S]⟩
        left_inv := fun ⟨f, _⟩ => by
          apply Subtype.ext; funext i; fin_cases i <;> rfl
        right_inv := fun ⟨⟨a, b⟩, _⟩ => rfl }
  rw [heq]
  clear heq
  induction d with
  | zero => simp [S]
  | succ d ih =>
    -- Split `S` into pairs with `p.2 < d` (copy of `d`) and pairs with `p.2 = d` (`d + 1` pairs)
    let S_lt := S.filter fun p => p.2.val < d
    let S_eq := S.filter fun p => p.2.val = d
    have hdisj : Disjoint S_lt S_eq := by
      rw [disjoint_filter]; intro p _ h1 h2; omega
    have hunion : S_lt ∪ S_eq = S := by
      ext ⟨a, b⟩
      simp only [S_lt, S_eq, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hb : b.val < d
        · left; exact ⟨h, hb⟩
        · right; exact ⟨h, by omega⟩
    have hcard_lt : S_lt.card = (univ.filter fun p : Fin d × Fin d => p.1 ≤ p.2).card := by
      refine Finset.card_bij (fun p hp =>
        (⟨p.1.val, lt_of_le_of_lt (mem_filter.mp (mem_filter.mp hp).1).2 (mem_filter.mp hp).2⟩,
         ⟨p.2.val, (mem_filter.mp hp).2⟩)) ?_ ?_ ?_
      · intro p hp
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hp).1).2⟩
      · intro p₁ _ p₂ _ h
        ext <;> [exact congrArg (fun q : Fin d × Fin d => q.1.val) h;
                 exact congrArg (fun q : Fin d × Fin d => q.2.val) h]
      · rintro ⟨a, b⟩ hab
        refine ⟨(a.castSucc, b.castSucc), ?_, by ext <;> rfl⟩
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hab).2⟩, b.isLt⟩
    have hcard_eq : S_eq.card = d + 1 := by
      have : S_eq.card = (univ : Finset (Fin (d + 1))).card := by
        refine Finset.card_bij (fun p _ => p.1) (fun _ _ => mem_univ _) ?_ ?_
        · intro p₁ hp₁ p₂ hp₂ h1
          have h2 : p₁.2 = p₂.2 := Fin.ext ((mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm)
          exact Prod.ext h1 h2
        · intro a _
          refine ⟨(a, ⟨d, Nat.lt_succ_self d⟩), ?_, rfl⟩
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Nat.le_of_lt_succ a.isLt⟩, rfl⟩
      simpa using this
    rw [← hunion, card_union_of_disjoint hdisj, hcard_lt, hcard_eq, ih]
    have heven : 2 ∣ d * (d + 1) := Nat.even_mul_succ_self d |>.two_dvd
    obtain ⟨m, hm⟩ := heven
    have hmul : (d + 1) * (d + 1 + 1) = 2 * (m + d + 1) := by linarith
    rw [hm, hmul]
    omega

end MonotoneCard

end SecantCubic
