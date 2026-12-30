import SecantEndpoint.CompressionRank
import SecantEndpoint.Envelopes

noncomputable section

open Matrix Module Filter
open scoped BigOperators Classical

namespace SecantEndpoint

section MatrixSpaceMaximum

/-- `l` is achieved as the compression rank of a finite-size complex matrix space of maximum
ordinary rank at most `r`. -/
def AchievableM (r l : ℕ) : Prop :=
  ∃ (m n : ℕ) (L : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)),
    maxRank L ≤ r ∧ compressionRank L = l

theorem achievableM_zero (r : ℕ) : AchievableM r 0 :=
  ⟨0, 0, ⊥, (maxRank_eq_zero_iff _ |>.mpr rfl).le.trans (Nat.zero_le r),
    (compressionRank_eq_zero_iff _).mpr rfl⟩

theorem achievableM_le_two_mul_sub_one {r l : ℕ} (hr : 1 ≤ r) (h : AchievableM r l) :
    l ≤ 2 * r - 1 := by
  obtain ⟨m, n, L, hmax, hcr⟩ := h
  rw [← hcr]
  rcases Nat.eq_zero_or_pos (maxRank L) with h0 | hpos
  · have : compressionRank L = 0 := by
      rw [compressionRank_eq_zero_iff, ← maxRank_eq_zero_iff]; exact h0
    omega
  · have hle := compressionRank_le_two_mul_maxRank_sub_one (maxRank L) hpos L rfl
    omega

theorem achievableM_le_two_mul_sub_two {r l : ℕ} (hr : 3 ≤ r) (h : AchievableM r l) :
    l ≤ 2 * r - 2 := by
  obtain ⟨m, n, L, hmax, hcr⟩ := h
  rw [← hcr]
  rcases (show maxRank L = 0 ∨ maxRank L = 1 ∨ maxRank L = 2 ∨ 3 ≤ maxRank L by omega) with
      h0 | h1 | h2 | h3
  · have : compressionRank L = 0 := by
      rw [compressionRank_eq_zero_iff, ← maxRank_eq_zero_iff]; exact h0
    omega
  · have := compressionRank_eq_one_of_maxRank_eq_one L h1; omega
  · have := compressionRank_le_two_mul_maxRank_sub_one 2 (by omega) L h2; omega
  · have := compressionRank_le_two_mul_maxRank_sub_two (maxRank L) h3 L rfl; omega

theorem achievableM_of_any {I J : Type} [Fintype I] [Fintype J]
    (L : Submodule ℂ (Matrix I J ℂ)) {r : ℕ} (hmax : maxRank L ≤ r) :
    AchievableM r (compressionRank L) := by
  let eI : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let eJ : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let L' := submatrixSpace L eI eJ
  refine ⟨Fintype.card I, Fintype.card J, L', ?_, ?_⟩
  · exact (maxRank_submatrixSpace_le L eI eJ).trans hmax
  · exact compressionRank_submatrixSpace_equiv L eI eJ

theorem achievableM_bddAbove (r : ℕ) : BddAbove {l : ℕ | AchievableM r l} := by
  refine ⟨2 * r, fun l hl => ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain ⟨m, n, L, hmax, hcr⟩ := hl
    have h0 : maxRank L = 0 := Nat.eq_zero_of_le_zero hmax
    have : compressionRank L = 0 := by
      rw [compressionRank_eq_zero_iff, ← maxRank_eq_zero_iff]; exact h0
    omega
  · exact (achievableM_le_two_mul_sub_one hr hl).trans (by omega)

/-- Maximum compression rank `M(r)` of any complex matrix space of max ordinary rank `<= r`. -/
def M (r : ℕ) : ℕ :=
  sSup {l : ℕ | AchievableM r l}

theorem M_spec (r : ℕ) : AchievableM r (M r) :=
  Nat.sSup_mem ⟨0, achievableM_zero r⟩ (achievableM_bddAbove r)

theorem le_M_of_achievableM {r l : ℕ} (h : AchievableM r l) : l ≤ M r :=
  le_csSup (achievableM_bddAbove r) h

theorem le_M_of_space {I J : Type} [Fintype I] [Fintype J]
    (L : Submodule ℂ (Matrix I J ℂ)) {r : ℕ} (hmax : maxRank L ≤ r) :
    compressionRank L ≤ M r :=
  le_M_of_achievableM (achievableM_of_any L hmax)

theorem M_le_two_mul_sub_one {r : ℕ} (hr : 1 ≤ r) : M r ≤ 2 * r - 1 :=
  achievableM_le_two_mul_sub_one hr (M_spec r)

theorem M_le_two_mul_sub_two {r : ℕ} (hr : 3 ≤ r) : M r ≤ 2 * r - 2 :=
  achievableM_le_two_mul_sub_two hr (M_spec r)

theorem self_le_M (r : ℕ) : r ≤ M r := by
  let L : Submodule ℂ (Matrix (Fin r) (Fin r) ℂ) := Submodule.span ℂ {(1 : Matrix (Fin r) (Fin r) ℂ)}
  have hmax : maxRank L ≤ r := by
    rw [maxRank_le_iff]
    intro A _
    exact (Matrix.rank_le_card_height A).trans (by simp)
  have hcr : r ≤ compressionRank L := by
    have h1 : (1 : Matrix (Fin r) (Fin r) ℂ) ∈ L := Submodule.subset_span rfl
    have hrk : (1 : Matrix (Fin r) (Fin r) ℂ).rank = r := by
      simp
    have hle := maxRank_le_compressionRank L
    have h1le : (1 : Matrix (Fin r) (Fin r) ℂ).rank ≤ maxRank L := rank_le_maxRank h1
    omega
  exact hcr.trans (le_M_of_space L hmax)

theorem M_zero : M 0 = 0 := by
  obtain ⟨m, n, L, hmax, hcr⟩ := M_spec 0
  have h0 : maxRank L = 0 := Nat.eq_zero_of_le_zero hmax
  have : compressionRank L = 0 := by
    rw [compressionRank_eq_zero_iff, ← maxRank_eq_zero_iff]; exact h0
  omega

theorem M_one : M 1 = 1 := by
  have hlo := self_le_M 1
  have hhi := M_le_two_mul_sub_one (r := 1) le_rfl
  omega

theorem M_two : M 2 = 3 := by
  have hhi := M_le_two_mul_sub_one (r := 2) (by omega)
  have hlo : 3 ≤ M 2 := by
    obtain ⟨n, bank, L, hs, hc⟩ := Na_spec 1
    rw [Na_one] at hc
    exact hc.ge.trans (le_M_of_space L hs.2.1)
  omega

theorem M_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : M r₁ ≤ M r₂ := by
  obtain ⟨m, n, L, hmax, hcr⟩ := M_spec r₁
  rw [← hcr]
  exact le_M_of_space L (hmax.trans h)

end MatrixSpaceMaximum

section SkewDoubling

private def skewDoubleLM (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ where
  toFun A := fromBlocks 0 A (-Aᵀ) 0
  map_add' A B := by
    rw [transpose_add, neg_add]
    ext (_ | _) (_ | _) <;> simp [fromBlocks]
  map_smul' c A := by
    rw [transpose_smul]
    ext (_ | _) (_ | _) <;> simp [fromBlocks]

/-- Skew doubling `[[0, L], [-L^T, 0]]` on `Fin m ⊕ Fin n`. -/
def skewDouble {m n : ℕ} (L : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)) :
    Submodule ℂ (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) :=
  L.map (skewDoubleLM m n)

theorem skewDouble_skew {m n : ℕ} (L : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ))
    {B : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ} (hB : B ∈ skewDouble L) :
    Bᵀ = -B := by
  obtain ⟨A, _, rfl⟩ := Submodule.mem_map.mp hB
  ext (_ | _) (_ | _) <;> simp [skewDoubleLM, fromBlocks]

theorem skewDouble_maxRank_le {m n : ℕ} (L : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)) :
    maxRank (skewDouble L) ≤ 2 * maxRank L := by
  rw [maxRank_le_iff]
  rintro _ ⟨A, hA, rfl⟩
  change (fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) A (-Aᵀ) 0).rank ≤ 2 * maxRank L
  have hsplit : fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) A (-Aᵀ) 0 =
      fromBlocks 0 A 0 0 + fromBlocks 0 0 (-Aᵀ) 0 := by
    ext (_ | _) (_ | _) <;> simp [fromBlocks]
  rw [hsplit]
  have h1 : (fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) A 0 (0 : Matrix (Fin n) (Fin n) ℂ)).rank ≤
      A.rank := by
    rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin]
    let ι₁ : (Fin m → ℂ) →ₗ[ℂ] (Fin m ⊕ Fin n → ℂ) := {
      toFun := fun x => Sum.elim x 0
      map_add' := fun x y => by ext (_ | _) <;> simp
      map_smul' := fun c x => by ext (_ | _) <;> simp
    }
    have hrg : (fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) A 0
        (0 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin.range ≤ A.mulVecLin.range.map ι₁ := by
      rintro _ ⟨u, rfl⟩
      refine ⟨A *ᵥ (u ∘ Sum.inr), ⟨u ∘ Sum.inr, rfl⟩, ?_⟩
      ext (i | j)
      · simp [ι₁, mulVec, dotProduct, fromBlocks, Fintype.sum_sum_type]
      · simp [ι₁, mulVec, dotProduct, fromBlocks, Fintype.sum_sum_type]
    exact (Submodule.finrank_mono hrg).trans (Submodule.finrank_map_le ι₁ _)
  have h2 : (fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) 0 (-Aᵀ)
      (0 : Matrix (Fin n) (Fin n) ℂ)).rank ≤ A.rank := by
    rw [← finrank_range_mulVecLin, ← rank_transpose, ← finrank_range_mulVecLin]
    let ι₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m ⊕ Fin n → ℂ) := {
      toFun := fun y => Sum.elim 0 y
      map_add' := fun x y => by ext (_ | _) <;> simp
      map_smul' := fun c x => by ext (_ | _) <;> simp
    }
    have hrg : (fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) 0 (-Aᵀ)
        (0 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin.range ≤ Aᵀ.mulVecLin.range.map ι₂ := by
      rintro _ ⟨u, rfl⟩
      refine ⟨Aᵀ *ᵥ (-(u ∘ Sum.inl)), ⟨-(u ∘ Sum.inl), rfl⟩, ?_⟩
      ext (i | j)
      · simp [ι₂, mulVec, dotProduct, fromBlocks, Fintype.sum_sum_type]
      · simp [ι₂, mulVec, dotProduct, fromBlocks, Fintype.sum_sum_type]
    exact (Submodule.finrank_mono hrg).trans (Submodule.finrank_map_le ι₂ _)
  have hadd_aux (B C : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) :
      (B + C).rank ≤ B.rank + C.rank := by
    have h : (B + C).mulVecLin.range ≤ B.mulVecLin.range ⊔ C.mulVecLin.range := by
      rintro _ ⟨x, rfl⟩
      rw [mulVecLin_apply, add_mulVec]
      exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
    have ht := (Submodule.finrank_mono h).trans (Nat.le.intro
      (Submodule.finrank_sup_add_finrank_inf_eq _ _))
    simpa only [finrank_range_mulVecLin] using ht
  have hadd := hadd_aux (fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) A 0 0)
    (fromBlocks 0 0 (-Aᵀ) 0)
  have hAr := rank_le_maxRank hA
  omega

/-- Compression rank of `skewDouble L` equals `2 * compressionRank L` (Section 7). -/
theorem compressionRank_skewDouble {m n : ℕ} (L : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)) :
    compressionRank (skewDouble L) = 2 * compressionRank L := by
  let ι₁ : (Fin m → ℂ) →ₗ[ℂ] (Fin m ⊕ Fin n → ℂ) := {
    toFun := fun x => Sum.elim x 0
    map_add' := fun x y => by ext (_ | _) <;> simp
    map_smul' := fun c x => by ext (_ | _) <;> simp
  }
  let ι₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m ⊕ Fin n → ℂ) := {
    toFun := fun y => Sum.elim 0 y
    map_add' := fun x y => by ext (_ | _) <;> simp
    map_smul' := fun c x => by ext (_ | _) <;> simp
  }
  let π₁ : (Fin m ⊕ Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) := {
    toFun := fun u => u ∘ Sum.inl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  let π₂ : (Fin m ⊕ Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := {
    toFun := fun u => u ∘ Sum.inr
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have hι₁_inj : Function.Injective ι₁ := fun x y h => by
    ext i; simpa [ι₁] using congrFun h (Sum.inl i)
  have hι₂_inj : Function.Injective ι₂ := fun x y h => by
    ext j; simpa [ι₂] using congrFun h (Sum.inr j)
  have hmulVec_eq (A : Matrix (Fin m) (Fin n) ℂ) (u : Fin m ⊕ Fin n → ℂ) :
      skewDoubleLM m n A *ᵥ u = ι₁ (A *ᵥ π₂ u) + ι₂ (-(Aᵀ *ᵥ π₁ u)) := by
    ext (i | j)
    · simp [skewDoubleLM, ι₁, ι₂, π₁, π₂, fromBlocks, mulVec, dotProduct, Fintype.sum_sum_type]
    · simp [skewDoubleLM, ι₁, ι₂, π₁, π₂, fromBlocks, mulVec, dotProduct, Fintype.sum_sum_type]
  -- Exact split `finrank W = finrank (W.comap ι₁) + finrank (W.map π₂)` and symmetrically.
  have hsplit_12 (W : Submodule ℂ (Fin m ⊕ Fin n → ℂ)) :
      finrank ℂ W = finrank ℂ (W.comap ι₁) + finrank ℂ (W.map π₂) := by
    let g := π₂.domRestrict W
    have hnull := LinearMap.finrank_range_add_finrank_ker g
    have hrg : LinearMap.range g = W.map π₂ := by ext y; simp [g, Submodule.mem_map]
    have hker : finrank ℂ (LinearMap.ker g) = finrank ℂ (W.comap ι₁) := by
      let e : W.comap ι₁ ≃ₗ[ℂ] LinearMap.ker g := {
        toFun := fun x => ⟨⟨ι₁ x.1, x.2⟩, by
          show π₂ (ι₁ x.1) = 0; ext j; rfl⟩
        invFun := fun y => ⟨π₁ y.1.1, by
          change ι₁ (π₁ y.1.1) ∈ W
          have hy0 : π₂ y.1.1 = 0 := y.2
          have heq : ι₁ (π₁ y.1.1) = y.1.1 := by
            ext (i | j)
            · rfl
            · simpa [ι₁, π₂] using (congrFun hy0 j).symm
          rw [heq]; exact y.1.2⟩
        map_add' := fun _ _ => by ext (i | j) <;> simp [ι₁]
        map_smul' := fun _ _ => by ext (i | j) <;> simp [ι₁]
        left_inv := fun x => by ext i; rfl
        right_inv := fun y => by
          apply Subtype.ext; apply Subtype.ext
          have hy0 : π₂ y.1.1 = 0 := y.2
          ext (i | j)
          · rfl
          · simpa [ι₁, π₂] using (congrFun hy0 j).symm
      }
      exact e.finrank_eq.symm
    rw [hrg, hker] at hnull
    omega
  have hsplit_21 (W : Submodule ℂ (Fin m ⊕ Fin n → ℂ)) :
      finrank ℂ W = finrank ℂ (W.comap ι₂) + finrank ℂ (W.map π₁) := by
    let g := π₁.domRestrict W
    have hnull := LinearMap.finrank_range_add_finrank_ker g
    have hrg : LinearMap.range g = W.map π₁ := by ext y; simp [g, Submodule.mem_map]
    have hker : finrank ℂ (LinearMap.ker g) = finrank ℂ (W.comap ι₂) := by
      let e : W.comap ι₂ ≃ₗ[ℂ] LinearMap.ker g := {
        toFun := fun y => ⟨⟨ι₂ y.1, y.2⟩, by
          show π₁ (ι₂ y.1) = 0; ext i; rfl⟩
        invFun := fun x => ⟨π₂ x.1.1, by
          change ι₂ (π₂ x.1.1) ∈ W
          have hx0 : π₁ x.1.1 = 0 := x.2
          have heq : ι₂ (π₂ x.1.1) = x.1.1 := by
            ext (i | j)
            · simpa [ι₂, π₁] using (congrFun hx0 i).symm
            · rfl
          rw [heq]; exact x.1.2⟩
        map_add' := fun _ _ => by ext (i | j) <;> simp [ι₂]
        map_smul' := fun _ _ => by ext (i | j) <;> simp [ι₂]
        left_inv := fun y => by ext j; rfl
        right_inv := fun x => by
          apply Subtype.ext; apply Subtype.ext
          have hx0 : π₁ x.1.1 = 0 := x.2
          ext (i | j)
          · simpa [ι₂, π₁] using (congrFun hx0 i).symm
          · rfl
      }
      exact e.finrank_eq.symm
    rw [hrg, hker] at hnull
    omega
  apply le_antisymm
  · -- Upper bound: direct sum of minimizing source spaces for `L^T` and `L`.
    obtain ⟨U₁, hU₁⟩ := exists_compressionRank_eq (transposeSpace L)
    obtain ⟨U₂, hU₂⟩ := exists_compressionRank_eq L
    let U : Submodule ℂ (Fin m ⊕ Fin n → ℂ) := U₁.map ι₁ ⊔ U₂.map ι₂
    have hU_dim : finrank ℂ U = finrank ℂ U₁ + finrank ℂ U₂ := by
      have hdisj : Disjoint (U₁.map ι₁) (U₂.map ι₂) := by
        rw [Submodule.disjoint_def]
        rintro u ⟨x, _, rfl⟩ ⟨y, _, hy⟩
        ext (i | j)
        · simpa [ι₁, ι₂] using (congrFun hy (Sum.inl i)).symm
        · rfl
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (U₁.map ι₁) (U₂.map ι₂)
      rw [hdisj.eq_bot, finrank_bot, add_zero,
        (Submodule.equivMapOfInjective ι₁ hι₁_inj U₁).finrank_eq.symm,
        (Submodule.equivMapOfInjective ι₂ hι₂_inj U₂).finrank_eq.symm] at hsum
      exact hsum
    let V₁ := imageSubspace L U₂
    let V₂ := imageSubspace (transposeSpace L) U₁
    have him_le : imageSubspace (skewDouble L) U ≤ V₁.map ι₁ ⊔ V₂.map ι₂ := by
      rw [imageSubspace_le_iff]
      rintro _ ⟨A, hA, rfl⟩ u hu
      rw [Submodule.mem_sup] at hu
      obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩ := hu
      rw [hmulVec_eq]
      have hπ₂ : π₂ (ι₁ x + ι₂ y) = y := by ext j; simp [ι₁, ι₂, π₂]
      have hπ₁ : π₁ (ι₁ x + ι₂ y) = x := by ext i; simp [ι₁, ι₂, π₁]
      rw [hπ₂, hπ₁]
      refine Submodule.add_mem_sup ?_ ?_
      · exact Submodule.mem_map_of_mem (mulVec_mem_imageSubspace hA hy)
      · refine Submodule.mem_map_of_mem (Submodule.neg_mem _ ?_)
        exact mulVec_mem_imageSubspace (mem_transposeSpace.mpr (by simpa using hA)) hx
    have him_dim : finrank ℂ (imageSubspace (skewDouble L) U) ≤ finrank ℂ V₁ + finrank ℂ V₂ := by
      have h1 := Submodule.finrank_mono him_le
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq (V₁.map ι₁) (V₂.map ι₂)
      have h3 := Submodule.finrank_map_le ι₁ V₁
      have h4 := Submodule.finrank_map_le ι₂ V₂
      omega
    have hcost : compressionCost (skewDouble L) U ≤
        compressionCost (transposeSpace L) U₁ + compressionCost L U₂ := by
      unfold compressionCost
      have hcard : Fintype.card (Fin m ⊕ Fin n) = m + n := by simp
      have hle1 : finrank ℂ U₁ ≤ m := by
        simpa using Submodule.finrank_le U₁
      have hle2 : finrank ℂ U₂ ≤ n := by
        simpa using Submodule.finrank_le U₂
      rw [hcard, hU_dim]
      simp only [Fintype.card_fin]
      unfold V₁ V₂ at him_dim
      omega
    calc compressionRank (skewDouble L)
        ≤ compressionCost (skewDouble L) U := compressionRank_le _ U
      _ ≤ compressionCost (transposeSpace L) U₁ + compressionCost L U₂ := hcost
      _ = compressionRank (transposeSpace L) + compressionRank L := by rw [hU₁, hU₂]
      _ = 2 * compressionRank L := by rw [compressionRank_transpose]; ring
  · -- Lower bound: split any source space `U` into `U.comap ι₁` and `U.map π₂`.
    obtain ⟨U, hU⟩ := exists_compressionRank_eq (skewDouble L)
    let U₁ := U.comap ι₁
    let U₂ := U.map π₂
    let V := imageSubspace (skewDouble L) U
    have hV₁ : imageSubspace (transposeSpace L) U₁ ≤ V.comap ι₂ := by
      rw [imageSubspace_le_iff]
      intro B hB x hx
      rw [mem_transposeSpace] at hB
      change ι₂ (B *ᵥ x) ∈ V
      have hmem : skewDoubleLM m n (-Bᵀ) *ᵥ ι₁ x ∈ V :=
        mulVec_mem_imageSubspace (L := skewDouble L) (U := U) ⟨-Bᵀ, L.neg_mem hB, rfl⟩ hx
      have heq : skewDoubleLM m n (-Bᵀ) *ᵥ ι₁ x = ι₂ (B *ᵥ x) := by
        rw [hmulVec_eq]
        have hπ₂ : π₂ (ι₁ x) = 0 := by ext j; rfl
        have hπ₁ : π₁ (ι₁ x) = x := by ext i; rfl
        rw [hπ₂, hπ₁, mulVec_zero, map_zero, zero_add, transpose_neg, transpose_transpose, neg_mulVec, neg_neg]
      rwa [← heq]
    have hV₂ : imageSubspace L U₂ ≤ V.map π₁ := by
      rw [imageSubspace_le_iff]
      intro A hA y hy
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hy
      refine ⟨skewDoubleLM m n A *ᵥ u,
        mulVec_mem_imageSubspace (L := skewDouble L) (U := U) ⟨A, hA, rfl⟩ hu, ?_⟩
      rw [hmulVec_eq, map_add]
      have h1 : π₁ (ι₁ (A *ᵥ π₂ u)) = A *ᵥ π₂ u := by ext i; rfl
      have h2 : π₁ (ι₂ (-(Aᵀ *ᵥ π₁ u))) = 0 := by ext i; rfl
      rw [h1, h2, add_zero]
    have hU_split := hsplit_12 U
    have hV_split := hsplit_21 V
    have h1 := Submodule.finrank_mono hV₁
    have h2 := Submodule.finrank_mono hV₂
    have hc1 : compressionRank L ≤ compressionCost (transposeSpace L) U₁ := by
      rw [← compressionRank_transpose L]; exact compressionRank_le _ U₁
    have hc2 : compressionRank L ≤ compressionCost L U₂ := compressionRank_le _ U₂
    have hle1 : finrank ℂ U₁ ≤ m := by simpa using Submodule.finrank_le U₁
    have hle2 : finrank ℂ U₂ ≤ n := by simpa using Submodule.finrank_le U₂
    unfold compressionCost at hU hc1 hc2
    simp only [Fintype.card_sum, Fintype.card_fin] at hU hc1 hc2
    change finrank ℂ U = finrank ℂ U₁ + finrank ℂ U₂ at hU_split
    unfold V at hV_split h1 h2
    omega

/-- Skew doubling lower bound `2 * M(r) <= Na(r)` (Section 7). -/
theorem two_mul_M_le_Na (r : ℕ) : 2 * M r ≤ Na r := by
  obtain ⟨m, n, L, hmax, hcr⟩ := M_spec r
  let e : Fin (m + n) ≃ Fin m ⊕ Fin n := finSumFinEquiv.symm
  let bank : Fin (m + n) → Fin 3 := fun i => match e i with | Sum.inl _ => 0 | Sum.inr _ => 1
  let L' : Submodule ℂ (Matrix (Fin (m + n)) (Fin (m + n)) ℂ) :=
    submatrixSpace (skewDouble L) e e
  have h3set : ThreeSetSkew r bank L' := by
    refine ⟨?_, ?_, (L' : Set _), ?_, Submodule.span_eq L'⟩
    · rintro _ ⟨B, hB, rfl⟩
      ext i j
      have hsk := skewDouble_skew L hB
      exact congrArg (fun M => M (e i) (e j)) hsk
    · exact (maxRank_submatrixSpace_le (skewDouble L) e e).trans
        ((skewDouble_maxRank_le L).trans (by omega))
    · rintro _ ⟨_, ⟨A, _, rfl⟩, rfl⟩
      refine ⟨0, 1, by decide, fun i j hij => ?_⟩
      change (skewDoubleLM m n A) (e i) (e j) ≠ 0 at hij
      unfold bank
      cases hei : e i <;> cases hej : e j <;> simp [hei, hej, skewDoubleLM, fromBlocks] at hij ⊢
  have hcr' : compressionRank L' = 2 * M r := by
    rw [compressionRank_submatrixSpace_equiv, compressionRank_skewDouble, hcr]
  rw [← hcr']
  exact le_Na_of_achievable ⟨m + n, bank, L', h3set, rfl⟩

end SkewDoubling

end SecantEndpoint
