import SecantThreshold.SkewRank
import SecantCubic.FullSubstitution
import SecantEndpoint.CompressionRank

/-!
# Compression rank of a family and of its span

The two formulations use the same subspaces. This lets the cubic argument
use the compression bounds and coordinate reductions for three-factor tensors.
-/

noncomputable section

namespace SecantCubic

open Matrix Finset Module SecantThreshold
open scoped Classical ComplexOrder MatrixOrder

section CompressionRank

variable {I J E : Type} [Fintype I] [Fintype J]

/-- Total image of a column subspace `U` under a matrix family `T`. -/
def imageSpan (T : E → Matrix I J ℂ) (U : Submodule ℂ (J → ℂ)) : Submodule ℂ (I → ℂ) :=
  ⨆ e : E, Submodule.map (T e).mulVecLin U

/-- Compression score `n - dim U + dim (sum_e T_e U)` (Eq. 2). -/
def compScore (T : E → Matrix I J ℂ) (U : Submodule ℂ (J → ℂ)) : ℕ :=
  Fintype.card J - finrank ℂ U + finrank ℂ (imageSpan T U)

/-- Compression rank `u(T)` (Eq. 2). -/
def compRank (T : E → Matrix I J ℂ) : ℕ :=
  sInf { k : ℕ | ∃ U : Submodule ℂ (J → ℂ), compScore T U = k }

omit [Fintype I] in
theorem compRank_le (T : E → Matrix I J ℂ) (U : Submodule ℂ (J → ℂ)) :
    compRank T ≤ compScore T U :=
  Nat.sInf_le ⟨U, rfl⟩

omit [Fintype I] in
theorem exists_compRank_minimizer (T : E → Matrix I J ℂ) :
    ∃ U : Submodule ℂ (J → ℂ), compScore T U = compRank T :=
  Nat.sInf_mem (s := Set.range (compScore T)) ⟨compScore T ⊥, ⊥, rfl⟩


omit [Fintype I] in
theorem imageSpan_eq (T : E → Matrix I J ℂ) (U : Submodule ℂ (J → ℂ)) :
    imageSpan T U = SecantEndpoint.imageSubspace (SecantEndpoint.spanSpace T) U := by
  apply le_antisymm
  · refine iSup_le fun e => ?_
    rintro _ ⟨x, hx, rfl⟩
    exact SecantEndpoint.mulVec_mem_imageSubspace (L := SecantEndpoint.spanSpace T) (A := T e) (U := U) (Submodule.subset_span ⟨e, rfl⟩) hx
  · apply SecantEndpoint.imageSubspace_le_iff.mpr
    intro M hM u hu
    induction hM using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e, rfl⟩ := hx
      exact (le_iSup (fun i => U.map (T i).mulVecLin) e) ⟨u, hu, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [Matrix.add_mulVec]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [Matrix.smul_mulVec]
      exact Submodule.smul_mem _ c hx

omit [Fintype I] in
theorem compRank_eq (T : E → Matrix I J ℂ) :
    compRank T = SecantEndpoint.compressionRank (SecantEndpoint.spanSpace T) := by
  have he : compScore T = SecantEndpoint.compressionCost (SecantEndpoint.spanSpace T) := by
    funext U
    unfold compScore SecantEndpoint.compressionCost
    rw [imageSpan_eq T U]
  unfold compRank
  rw [he]
  rfl

omit [Fintype I] in
theorem compRank_le_card_cols (T : E → Matrix I J ℂ) : compRank T ≤ Fintype.card J := by
  rw [compRank_eq]
  exact SecantEndpoint.compressionRank_le_card_cols _

theorem compRank_le_card_rows (T : E → Matrix I J ℂ) : compRank T ≤ Fintype.card I := by
  rw [compRank_eq]
  exact SecantEndpoint.compressionRank_le_card_rows _

omit [Fintype I] in
theorem compRank_zero : compRank (0 : E → Matrix I J ℂ) = 0 := by
  apply Nat.eq_zero_of_le_zero
  have h := compRank_le (0 : E → Matrix I J ℂ) ⊤
  have htop : finrank ℂ (⊤ : Submodule ℂ (J → ℂ)) = Fintype.card J := by
    rw [finrank_top, Module.finrank_pi]
  have him : imageSpan (0 : E → Matrix I J ℂ) ⊤ = ⊥ := by
    rw [eq_bot_iff]
    refine iSup_le fun e => ?_
    rintro _ ⟨x, _, rfl⟩
    simp
  unfold compScore at h
  rw [htop, him, finrank_bot, Nat.sub_self, Nat.add_zero] at h
  exact h

theorem compRank_eq_card_iff_noShrunk {h l : ℕ} (A : Fin l → Matrix (Fin h) (Fin h) ℂ) :
    compRank A = h ↔ NoShrunkSubspace A := by
  constructor
  · intro heq U
    have hle := compRank_le A U
    rw [heq] at hle
    have hU : finrank ℂ U ≤ h := by
      calc finrank ℂ U ≤ finrank ℂ (Fin h → ℂ) := Submodule.finrank_le U
        _ = h := by rw [Module.finrank_pi, Fintype.card_fin]
    unfold compScore at hle
    rw [Fintype.card_fin] at hle
    change finrank ℂ U ≤ finrank ℂ (imageSpan A U)
    omega
  · intro hns
    apply le_antisymm
    · simpa [Fintype.card_fin] using compRank_le_card_cols A
    · obtain ⟨U, hU⟩ := exists_compRank_minimizer A
      rw [← hU]
      unfold compScore
      rw [Fintype.card_fin]
      have hU_le : finrank ℂ U ≤ h := by
        calc finrank ℂ U ≤ finrank ℂ (Fin h → ℂ) := Submodule.finrank_le U
          _ = h := by rw [Module.finrank_pi, Fintype.card_fin]
      have hdim := hns U
      change finrank ℂ U ≤ finrank ℂ (imageSpan A U) at hdim
      omega

omit [Fintype I] [Fintype J] in
theorem spanSpace_submatrix {I' J' : Type} (T : E → Matrix I J ℂ) (r : I' → I) (c : J' → J) :
    SecantEndpoint.spanSpace (fun e => (T e).submatrix r c) =
      SecantEndpoint.submatrixSpace (SecantEndpoint.spanSpace T) r c := by
  unfold SecantEndpoint.submatrixSpace SecantEndpoint.spanSpace
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

theorem compRank_le_of_span {E₁ E₂ : Type} (T₁ : E₁ → Matrix I J ℂ) (T₂ : E₂ → Matrix I J ℂ)
    (hsub : ∀ e₁, T₁ e₁ ∈ Submodule.span ℂ (Set.range T₂)) :
    compRank T₁ ≤ compRank T₂ := by
  rw [compRank_eq, compRank_eq]
  exact SecantEndpoint.compressionRank_mono (Submodule.span_le.mpr (by
    rintro _ ⟨e, rfl⟩; exact hsub e))

theorem compRank_submatrix_le {I' J' : Type} [Fintype I'] [Fintype J']
    (T : E → Matrix I J ℂ) (r : I' → I) (c : J' → J)
    (_hr : Function.Injective r) (_hc : Function.Injective c) :
    compRank (fun e => (T e).submatrix r c) ≤ compRank T := by
  rw [compRank_eq, compRank_eq, spanSpace_submatrix]
  exact SecantEndpoint.compressionRank_submatrixSpace_le _ _ _

theorem frobenius_compRank_bound [DecidableEq I] [DecidableEq J] [Fintype E] (T : E → Matrix I J ℂ) (m : ℝ)
    (hl : ∑ e, T e * (T e)ᴴ ≤ (m : ℂ) • (1 : Matrix I I ℂ))
    (hr : ∑ e, (T e)ᴴ * T e ≤ (m : ℂ) • (1 : Matrix J J ℂ)) :
    (∑ e, T e * (T e)ᴴ).trace.re ≤ m * (compRank T : ℝ) := by
  rw [compRank_eq]
  exact SecantEndpoint.gram_trace_le_compressionRank T m hl hr

theorem exists_square_submatrix_compRank (T : E → Matrix I J ℂ) :
    ∃ (r : Fin (compRank T) → I) (c : Fin (compRank T) → J),
      Function.Injective r ∧ Function.Injective c ∧
      compRank (fun e => (T e).submatrix r c) = compRank T := by
  obtain ⟨s, t, hs, ht, hst⟩ := SecantEndpoint.exists_square_submatrix_compressionRank
    (SecantEndpoint.spanSpace T)
  let es : Fin (compRank T) ≃ s := Fintype.equivOfCardEq (by simp [hs, compRank_eq])
  let et : Fin (compRank T) ≃ t := Fintype.equivOfCardEq (by simp [ht, compRank_eq])
  refine ⟨Subtype.val ∘ es, Subtype.val ∘ et, Subtype.val_injective.comp es.injective,
    Subtype.val_injective.comp et.injective, ?_⟩
  rw [compRank_eq, spanSpace_submatrix, ← SecantEndpoint.submatrixSpace_comp,
    SecantEndpoint.compressionRank_submatrixSpace_equiv _ es et, hst, ← compRank_eq]

theorem exists_principal_submatrix_compRank [DecidableEq I] (S : E → Matrix I I ℂ) :
    ∃ K : Finset I, K.card ≤ 2 * compRank S ∧
      compRank (fun e => principal (S e) K) = compRank S := by
  obtain ⟨K, hK, h⟩ := SecantEndpoint.exists_principal_submatrix_compressionRank
    (SecantEndpoint.spanSpace S)
  refine ⟨K, by rwa [compRank_eq], ?_⟩
  unfold principal
  rw [compRank_eq, compRank_eq, spanSpace_submatrix, h]

end CompressionRank

section MaxRank
variable {I J E : Type} [Fintype I] [Fintype J] [Fintype E]

/-- Maximum ordinary rank of a matrix pencil `z ↦ ∑ e, z e • T e`. -/
def maxRank (T : E → Matrix I J ℂ) : ℕ :=
  Nat.findGreatest (fun r => ∃ z : E → ℂ, (pencil T z).rank = r) (min (Fintype.card I) (Fintype.card J))

theorem pencil_rank_le_maxRank (T : E → Matrix I J ℂ) (z : E → ℂ) :
    (pencil T z).rank ≤ maxRank T :=
  Nat.le_findGreatest
    (le_min (pencil T z).rank_le_card_height (pencil T z).rank_le_card_width)
    ⟨z, rfl⟩

theorem exists_pencil_maxRank (T : E → Matrix I J ℂ) :
    ∃ z : E → ℂ, (pencil T z).rank = maxRank T :=
  Nat.findGreatest_spec
    (P := fun r => ∃ z : E → ℂ, (pencil T z).rank = r)
    (Nat.zero_le _) ⟨0, by simp [pencil]⟩

theorem maxRank_eq (T : E → Matrix I J ℂ) :
    maxRank T = SecantEndpoint.maxRank (SecantEndpoint.spanSpace T) := by
  apply le_antisymm
  · obtain ⟨z, hz⟩ := exists_pencil_maxRank T
    rw [← hz]
    exact SecantEndpoint.rank_le_maxRank (Submodule.sum_mem _ fun e _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩))
  · apply SecantEndpoint.maxRank_le_iff.mpr
    intro A hA
    obtain ⟨y, rfl⟩ : ∃ y : E → ℂ, A = pencil T y := by
      induction hA using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨e, rfl⟩ := hx
        refine ⟨Pi.single e 1, ?_⟩
        simp [pencil, Pi.single_apply]
      | zero => exact ⟨0, by simp [pencil]⟩
      | add x y _ _ hx hy =>
        obtain ⟨yx, rfl⟩ := hx
        obtain ⟨yy, rfl⟩ := hy
        exact ⟨yx + yy, by simp [pencil, add_smul, Finset.sum_add_distrib]⟩
      | smul c x _ hx =>
        obtain ⟨yx, rfl⟩ := hx
        exact ⟨c • yx, by simp [pencil, Finset.smul_sum, smul_smul]⟩
    exact pencil_rank_le_maxRank T y

theorem maxRank_eq_zero_iff (T : E → Matrix I J ℂ) : maxRank T = 0 ↔ T = 0 := by
  rw [maxRank_eq, SecantEndpoint.maxRank_eq_zero_iff, SecantEndpoint.spanSpace,
    Submodule.span_eq_bot]
  constructor
  · intro h
    funext e
    exact h _ ⟨e, rfl⟩
  · rintro rfl _ ⟨_, rfl⟩
    rfl

theorem compRank_le_two_mul_sub_one (r : ℕ) (T : E → Matrix I J ℂ)
    (hr : maxRank T = r) (h1 : 1 ≤ r) : compRank T ≤ 2 * r - 1 := by
  rw [compRank_eq]
  exact SecantEndpoint.compressionRank_le_two_mul_maxRank_sub_one r h1 _
    ((maxRank_eq T).symm.trans hr)

theorem compRank_le_two_mul_sub_two (r : ℕ) (T : E → Matrix I J ℂ)
    (hr : maxRank T = r) (h3 : 3 ≤ r) : compRank T ≤ 2 * r - 2 := by
  rw [compRank_eq]
  exact SecantEndpoint.compressionRank_le_two_mul_maxRank_sub_two r h3 _
    ((maxRank_eq T).symm.trans hr)

end MaxRank

end SecantCubic
