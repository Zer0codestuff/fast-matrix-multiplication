import SecantCubic.Polarization
import SecantThreshold.Flattening
import SecantThreshold.Phase
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section

namespace SecantCubic

open Finset Matrix MvPolynomial Filter
open scoped Kronecker

section SymmetricKoszul

open SecantThreshold.Koszul

/-- Signed Hodge-star matrix `D : Blade (2*a+1) (a+1) x Blade (2*a+1) a`
mapping `S` to `Sᶜ` with sign `(-1)^(sum_{x in S} x)`. -/
def hodgeMat (a : ℕ) :
    Matrix (Blade (2 * a + 1) (a + 1)) (Blade (2 * a + 1) a) ℂ :=
  Matrix.of fun T S =>
    if T.val = S.valᶜ then (-1 : ℂ) ^ (∑ x ∈ S.val, x.val) else 0

private theorem compl_card_blade (a : ℕ) (S : Blade (2 * a + 1) a) :
    S.valᶜ.card = a + 1 := by
  have := card_compl_add_card S.val
  rw [Fintype.card_fin, S.property] at this
  omega

private theorem compl_card_blade' (a : ℕ) (T : Blade (2 * a + 1) (a + 1)) :
    T.valᶜ.card = a := by
  have := card_compl_add_card T.val
  rw [Fintype.card_fin, T.property] at this
  omega

private def bladeComplL (a : ℕ) (S : Blade (2 * a + 1) a) : Blade (2 * a + 1) (a + 1) :=
  ⟨S.valᶜ, compl_card_blade a S⟩

private def bladeComplR (a : ℕ) (T : Blade (2 * a + 1) (a + 1)) : Blade (2 * a + 1) a :=
  ⟨T.valᶜ, compl_card_blade' a T⟩

theorem hodgeMat_mul_transpose (a : ℕ) :
    hodgeMat a * (hodgeMat a)ᵀ = 1 := by
  ext T₁ T₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (bladeComplR a T₁)]
  · simp only [hodgeMat, of_apply, transpose_apply, bladeComplR, compl_compl, ite_true]
    by_cases h : T₁ = T₂
    · subst h
      simp only [ite_true, ← mul_pow]
      norm_num
    · have hne : T₂.val ≠ T₁.val := fun heq => h (Subtype.ext heq.symm)
      simp [hne, h]
  · intro S _ hS
    have hne : T₁.val ≠ S.valᶜ := fun heq => hS (Subtype.ext (by simp [bladeComplR, heq]))
    simp [hodgeMat, hne]
  · intro hm; exact (hm (mem_univ _)).elim

theorem hodgeMat_transpose_mul (a : ℕ) :
    (hodgeMat a)ᵀ * hodgeMat a = 1 := by
  ext S T
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (bladeComplL a S)]
  · simp only [hodgeMat, of_apply, transpose_apply, bladeComplL, ite_true]
    by_cases h : S = T
    · subst h
      simp only [ite_true, ← mul_pow]
      norm_num
    · have hne : S.valᶜ ≠ T.valᶜ := fun heq => h (Subtype.ext (compl_injective heq))
      simp [hne, h]
  · intro U _ hU
    have hne : U.val ≠ S.valᶜ := fun heq => hU (Subtype.ext heq)
    simp [hodgeMat, hne]
  · intro hm; exact (hm (mem_univ _)).elim

theorem contract_transpose_eq_create (n k : ℕ) (i : Fin n) :
    (contract k i)ᵀ = create k i := by
  ext t s
  simp only [transpose_apply, contract, conjTranspose_apply, create, of_apply]
  split_ifs
  · simp [sgn]
  · simp

theorem create_transpose_eq_contract (n k : ℕ) (i : Fin n) :
    (create k i)ᵀ = contract k i := by
  rw [← contract_transpose_eq_create, transpose_transpose]

/-- Key Hodge conjugation identity (Section 10):
`hodgeMat a * contract a i * hodgeMat a = (-1)^(sum_{x : Fin (2*a+1)} x) • create a i`. -/
theorem hodge_conjugate_contract (a : ℕ) (i : Fin (2 * a + 1)) :
    hodgeMat a * contract a i * hodgeMat a =
      ((-1 : ℂ) ^ (∑ x : Fin (2 * a + 1), x.val)) • create a i := by
  let N : ℕ := ∑ x : Fin (2 * a + 1), x.val
  ext T S
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (bladeComplL a S)]
  · rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (bladeComplR a T)]
    · simp only [hodgeMat, of_apply, bladeComplL, bladeComplR, compl_compl, ite_true]
      -- Now evaluate `contract a i (bladeComplR a T) (bladeComplL a S)`!
      have hcon : contract a i (bladeComplR a T) (bladeComplL a S) =
          create a i (bladeComplL a S) (bladeComplR a T) := by
        rw [← contract_transpose_eq_create]; rfl
      unfold bladeComplR bladeComplL at hcon
      rw [hcon]
      simp only [create, of_apply]
      have hiff : (i ∉ T.valᶜ ∧ S.valᶜ = insert i T.valᶜ) ↔ (i ∉ S.val ∧ T.val = insert i S.val) := by
        constructor
        · rintro ⟨hiT, hSc⟩
          have hiT' : i ∈ T.val := by simpa using hiT
          have hT : T.val = insert i S.val := by
            ext x
            have hx := Finset.ext_iff.mp hSc x
            simp only [mem_compl, mem_insert] at hx
            by_cases hxi : x = i
            · subst hxi; simp [hiT']
            · simp [hxi] at hx ⊢; tauto
          have hiS : i ∉ S.val := by
            have := Finset.ext_iff.mp hSc i
            simp at this
            exact this
          exact ⟨hiS, hT⟩
        · rintro ⟨hiS, hT⟩
          have hiT : i ∉ T.valᶜ := by simp [hT]
          have hSc : S.valᶜ = insert i T.valᶜ := by
            ext x
            simp only [mem_compl, mem_insert, hT]
            by_cases hxi : x = i
            · subst hxi; simp [hiS]
            · simp [hxi]
          exact ⟨hiT, hSc⟩
      by_cases hcond : i ∉ S.val ∧ T.val = insert i S.val
      · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
        -- Sign check: `(-1)^(sum Tᶜ) * sgn i Tᶜ * (-1)^(sum S) = (-1)^N * sgn i S`
        have hsumT : (∑ x ∈ T.valᶜ, x.val) + (∑ x ∈ T.val, x.val) = N := by
          exact Finset.sum_compl_add_sum T.val (fun x : Fin (2 * a + 1) => x.val)
        have hsumIns : ∑ x ∈ T.val, x.val = i.val + ∑ x ∈ S.val, x.val := by
          rw [hcond.2, sum_insert hcond.1]
        have hlt_split : (T.valᶜ.filter (· < i)).card + (S.val.filter (· < i)).card = i.val := by
          have hEq : (T.valᶜ.filter (· < i)) ∪ (S.val.filter (· < i)) = univ.filter (· < i) := by
            ext x
            simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and, hcond.2, mem_insert]
            constructor
            · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
            · intro hx
              by_cases hxS : x ∈ S.val
              · right; exact ⟨hxS, hx⟩
              · left; exact ⟨by push Not; exact ⟨hx.ne, hxS⟩, hx⟩
          have hDisj : Disjoint (T.valᶜ.filter (· < i)) (S.val.filter (· < i)) := by
            rw [disjoint_left]
            intro x hxTc hxS
            have hh := mem_compl.mp (mem_filter.mp hxTc).1
            rw [hcond.2] at hh
            exact hh (mem_insert_of_mem (mem_filter.mp hxS).1)
          rw [← card_union_of_disjoint hDisj, hEq]
          have hcard : (univ.filter fun x : Fin (2 * a + 1) => x < i).card = i.val := by
            have : (univ.filter fun x : Fin (2 * a + 1) => x < i).card = (Finset.range i.val).card := by
              refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
              · intro x hx; exact mem_range.mpr (mem_filter.mp hx).2
              · intro x₁ _ x₂ _ h; exact Fin.ext h
              · intro m hm
                exact ⟨⟨m, lt_trans (mem_range.mp hm) i.isLt⟩,
                  mem_filter.mpr ⟨mem_univ _, mem_range.mp hm⟩, rfl⟩
            simpa using this
          exact hcard
        unfold sgn
        -- Combine powers of `-1`:
        -- LHS exponent: `(sum Tᶜ) + |(Tᶜ)_{<i}| + (sum S)`
        -- RHS exponent: `N + |S_{<i}|`
        -- Check sum of exponents is EVEN:
        -- `(sum Tᶜ + sum S) + |(Tᶜ)_{<i}| + N + |S_{<i}| = (sum Tᶜ + sum T - i) + i + N = 2 * N`!
        have hlhs : (-1 : ℂ) ^ (∑ x ∈ T.valᶜ, x.val) * (-1 : ℂ) ^ (T.valᶜ.filter (· < i)).card *
            (-1 : ℂ) ^ (∑ x ∈ S.val, x.val) =
            (-1 : ℂ) ^ ((∑ x ∈ T.valᶜ, x.val) + (T.valᶜ.filter (· < i)).card + ∑ x ∈ S.val, x.val) := by
          rw [pow_add, pow_add]
        have hrhs : (-1 : ℂ) ^ N * (-1 : ℂ) ^ (S.val.filter (· < i)).card =
            (-1 : ℂ) ^ (N + (S.val.filter (· < i)).card) := by
          rw [pow_add]
        rw [hlhs, hrhs]
        have hpar : ((∑ x ∈ T.valᶜ, x.val) + (T.valᶜ.filter (· < i)).card + ∑ x ∈ S.val, x.val) +
            (N + (S.val.filter (· < i)).card) = 2 * N := by omega
        have hmod : ((∑ x ∈ T.valᶜ, x.val) + (T.valᶜ.filter (· < i)).card + ∑ x ∈ S.val, x.val) % 2 =
            (N + (S.val.filter (· < i)).card) % 2 := by omega
        rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (N + _), hmod]
      · rw [ite_eq_right (mt hiff.mp hcond), ite_eq_right hcond]
        ring
    · intro U _ hU
      have hne : T.val ≠ U.valᶜ := fun heq => hU (Subtype.ext (by simp [bladeComplR, heq]))
      simp [hodgeMat, hne]
    · intro hm; exact (hm (mem_univ _)).elim
  · intro V _ hV
    have hne : V.val ≠ S.valᶜ := fun heq => hV (Subtype.ext heq)
    simp [hodgeMat, hne]
  · intro hm; exact (hm (mem_univ _)).elim

end SymmetricKoszul

end SecantCubic
