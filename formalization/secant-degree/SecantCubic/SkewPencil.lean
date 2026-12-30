import SecantCubic.ColoredPencil
import SecantCubic.WeightedPrefix

noncomputable section

namespace SecantCubic

open Matrix Finset Module SecantThreshold
open scoped Classical ComplexOrder MatrixOrder

section AdmissibleSkewPencils

/-- Coordinate and generator reduction of Theorem B: for `a ≥ 1`, `H_kappa(a)` is attained by
an admissible skew pencil with `n ≤ 8a - 2` and `l ≤ n.choose 2` generators -/
theorem exists_reduced_H_kappa_maximizer (κ : CubicFormat) {a : ℕ} (ha : 1 ≤ a) :
    ∃ P : AdmissibleSkewPencil κ,
      maxRank P.S ≤ 2 * a ∧ compRank P.S = H_kappa κ a ∧
      P.n ≤ 8 * a - 2 ∧ P.l ≤ P.n.choose 2 := by
  obtain ⟨P₀, hP₀_rk, hP₀_comp⟩ := exists_H_kappa_maximizer κ a
  obtain ⟨K, hKcard, hKcomp⟩ := exists_principal_submatrix_compRank P₀.S
  let eK : Fin K.card ≃ ↥K := (Fintype.equivOfCardEq (by simp)).symm
  let n₁ := K.card
  let S₁ (j : Fin P₀.l) : Matrix (Fin n₁) (Fin n₁) ℂ :=
    (principal (P₀.S j) K).submatrix eK eK
  have hS₁_skew : ∀ j, (S₁ j)ᵀ = -S₁ j := fun j => by
    ext r s; exact congrArg (fun M : Matrix (Fin P₀.n) (Fin P₀.n) ℂ => M (eK r).val (eK s).val) (P₀.skew j)
  -- Select a linearly independent subset of the supported generators `S₁`
  obtain ⟨idx, f, hf_inj, hspan, hli⟩ := exists_linearIndependent' ℂ S₁
  let _ : Fintype idx := Fintype.ofInjective f hf_inj
  -- Bound `Fintype.card idx ≤ n₁.choose 2` by mapping skew matrices injectively to strictly upper-triangular entries
  let upperMap : Matrix (Fin n₁) (Fin n₁) ℂ →ₗ[ℂ]
      ({ p : Fin n₁ × Fin n₁ // p.1 < p.2 } → ℂ) :=
    { toFun := fun M p => M p.val.1 p.val.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hli_up : LinearIndependent ℂ (fun i : idx => upperMap (S₁ (f i))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : ∑ i : idx, c i • S₁ (f i) = 0 := by
      have hskew_sum : (∑ i : idx, c i • S₁ (f i))ᵀ = -(∑ i : idx, c i • S₁ (f i)) := by
        simp [transpose_sum, hS₁_skew, sum_neg_distrib]
      let M := ∑ i : idx, c i • S₁ (f i)
      have hup : upperMap M = 0 := by
        unfold M
        simp only [map_sum, map_smul]
        exact hc
      have low (r s : Fin n₁) (h : r < s) : M r s = 0 := congrFun hup ⟨(r, s), h⟩
      have flip (r s : Fin n₁) : M s r = - M r s :=
        congrArg (fun A : Matrix (Fin n₁) (Fin n₁) ℂ => A r s) hskew_sum
      ext r s
      change M r s = 0
      rcases lt_trichotomy r s with hlt | rfl | hgt
      · exact low r s hlt
      · linear_combination (flip r r) / 2
      · rw [flip s r, low s r hgt, neg_zero]
    exact Fintype.linearIndependent_iff.mp hli c h0
  have hcard_upper : Fintype.card { p : Fin n₁ × Fin n₁ // p.1 < p.2 } = n₁.choose 2 := by
    have hbij : (univ.filter fun p : Fin n₁ × Fin n₁ => p.1 < p.2).card =
        (powersetCard 2 (univ : Finset (Fin n₁))).card := by
      refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
      · intro ⟨a, b⟩ h
        have hab : a < b := (mem_filter.mp h).2
        rw [mem_powersetCard]
        exact ⟨subset_univ _, card_pair hab.ne⟩
      · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        have hab₁ : a₁ < b₁ := (mem_filter.mp h₁).2
        have hab₂ : a₂ < b₂ := (mem_filter.mp h₂).2
        have hmem1 : a₁ ∈ ({a₂, b₂} : Finset (Fin n₁)) := heq ▸ mem_insert_self _ _
        have hmem2 : b₁ ∈ ({a₂, b₂} : Finset (Fin n₁)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hmem1 hmem2
        rcases hmem1 with rfl | rfl <;> rcases hmem2 with h | rfl
        · exact (hab₁.ne h.symm).elim
        · rfl
        · subst h; exact (lt_asymm hab₁ hab₂).elim
        · exact (hab₁.ne rfl).elim
      · intro s hs
        rw [mem_powersetCard] at hs
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hs.2
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(b, a), mem_filter.mpr ⟨mem_univ _, hgt⟩, pair_comm b a⟩
    rw [Fintype.card_subtype, hbij, card_powersetCard, card_univ, Fintype.card_fin]
  have hcard_idx : Fintype.card idx ≤ n₁.choose 2 := by
    have hle := hli_up.fintype_card_le_finrank
    rwa [Module.finrank_pi, hcard_upper] at hle
  let eIdx : Fin (Fintype.card idx) ≃ idx := (Fintype.equivOfCardEq (Fintype.card_fin _))
  let P : AdmissibleSkewPencil κ :=
    { n := n₁
      l := Fintype.card idx
      color := fun r => P₀.color (eK r).val
      genColor := fun j => P₀.genColor (f (eIdx j))
      S := fun j => S₁ (f (eIdx j))
      skew := fun j => hS₁_skew (f (eIdx j))
      supported := fun j r s hne => P₀.supported (f (eIdx j)) (eK r).val (eK s).val hne }
  have hP_rk : maxRank P.S ≤ 2 * a := by
    obtain ⟨z, hz⟩ := exists_pencil_maxRank P.S
    rw [← hz]
    let z₀ : Fin P₀.l → ℂ := fun k => ∑ j : Fin P.l, if f (eIdx j) = k then z j else 0
    have hpen : pencil P.S z = (pencil P₀.S z₀).submatrix (fun r => (eK r).val) (fun s => (eK s).val) := by
      ext r s
      simp only [pencil, P, S₁, principal, z₀, submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun j _ => ?_
      simp [ite_mul]
    rw [hpen]
    exact (rank_submatrix_le_of_finite_width _ _ _).trans
      ((pencil_rank_le_maxRank P₀.S z₀).trans hP₀_rk)
  have hP_comp : compRank P.S = H_kappa κ a := by
    apply le_antisymm (compRank_le_H_kappa P hP_rk)
    rw [← hP₀_comp, ← hKcomp]
    have hS1_eq : compRank S₁ = compRank (fun j => principal (P₀.S j) K) := by
      apply le_antisymm
      · exact compRank_submatrix_le (fun j => principal (P₀.S j) K) eK eK eK.injective eK.injective
      · have hb := compRank_submatrix_le S₁ eK.symm eK.symm eK.symm.injective eK.symm.injective
        have heq : (fun j => (S₁ j).submatrix eK.symm eK.symm) = (fun j => principal (P₀.S j) K) := by
          funext j; ext r s; simp [S₁]
        rwa [heq] at hb
    rw [← hS1_eq]
    apply compRank_le_of_span S₁ P.S
    intro j
    have hmem : S₁ j ∈ Submodule.span ℂ (Set.range (S₁ ∘ f)) := by
      rw [hspan]; exact Submodule.subset_span (Set.mem_range_self j)
    have hrng : Set.range (S₁ ∘ f) = Set.range P.S := by
      ext M; constructor
      · rintro ⟨i, rfl⟩; exact ⟨eIdx.symm i, by simp [P]⟩
      · rintro ⟨k, rfl⟩; exact ⟨eIdx k, rfl⟩
    rwa [hrng] at hmem
  have hP_n : P.n ≤ 8 * a - 2 := by
    have hbound := (H_kappa_bounds κ a).2
    have hmin : 1 ≤ min a 2 := le_min ha (by omega)
    dsimp only [P, n₁]
    omega
  exact ⟨P, hP_rk, hP_comp, hP_n, hcard_idx⟩

end AdmissibleSkewPencils

end SecantCubic
