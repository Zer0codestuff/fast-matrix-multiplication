import SecantQuant.GramBinet
import SecantQuant.GramLower
import SecantQuant.Prefix
import SecantQuant.PfaffianExp

noncomputable section
namespace SecantQuant
open Finset Matrix
open scoped Classical ComplexOrder

/-- Section 4 Eq. (10), full quantitative Pfaffian volume bound (unconditional):
for any skew-symmetric `S : Matrix (Fin N) (Fin N) ℂ`, subset `J : Finset (Fin N)` of size `r`,
and threshold `τ >= 0` such that the rows of `S` indexed by `J` (in increasing order) each have
`L^2` distance at least `τ` from the span of earlier rows in `J`,
`τ^(2r) <= 2^r * (sum_{J ⊆ A, |A| <= 2r} |pfaffian S A|^2) * exp (||S||_F^2 / 2)`. -/
theorem pfaffian_volume_bound {N r : ℕ} {S : Matrix (Fin N) (Fin N) ℂ} (hS : Sᵀ = -S)
    {J : Finset (Fin N)} (hJ : J.card = r) {τ : ℝ} (hτ : 0 ≤ τ)
    (hdist : ∀ (k : Fin r) (c : Fin k.val → ℂ),
      τ ^ 2 ≤ ∑ j : Fin N,
        ‖S (J.orderEmbOfFin hJ k) j -
          ∑ a : Fin k.val, c a * S (J.orderEmbOfFin hJ ⟨a.val, lt_trans a.isLt k.isLt⟩) j‖ ^ 2) :
    τ ^ (2 * r) ≤
      (2 : ℝ) ^ r *
        (∑ A ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun A => J ⊆ A ∧ A.card ≤ 2 * r),
          ‖pfaffian S A‖ ^ 2) *
        Real.exp ((∑ i : Fin N, ∑ j : Fin N, ‖S i j‖ ^ 2) / 2) := by
  let B : Matrix (Fin r) (Fin N) ℂ := S.submatrix (J.orderEmbOfFin hJ) id
  have hgram : τ ^ (2 * r) ≤ (B * Bᴴ).det.re := gram_det_ge_of_orth_dist B hτ hdist
  have hcb : (B * Bᴴ).det.re =
      ∑ I : {I : Finset (Fin N) // I.card = r},
        ‖(S.submatrix (J.orderEmbOfFin hJ) (I.1.orderEmbOfFin I.2)).det‖ ^ 2 := by
    have h := congrArg Complex.re (cauchy_binet_gram B)
    rw [Complex.re_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [B, Matrix.submatrix_submatrix, Function.id_comp, Function.comp_id,
      Complex.ofReal_re]
  -- Bound each ‖det S[J, I]‖^2 using bordered_det_pfaffian + Cauchy-Schwarz
  have hI_bound : ∀ I : {I : Finset (Fin N) // I.card = r},
      ‖(S.submatrix (J.orderEmbOfFin hJ) (I.1.orderEmbOfFin I.2)).det‖ ^ 2 ≤
        (2 : ℝ) ^ r * ∑ L ∈ (I.1 \ J).powerset,
          ‖pfaffian S (J ∪ L)‖ ^ 2 * ‖pfaffian S (I.1 \ L)‖ ^ 2 := by
    intro I
    obtain ⟨sgn, hsgn, hdet⟩ := bordered_det_pfaffian hS hJ I.2
    rw [hdet]
    have htri : ‖∑ L ∈ (I.1 \ J).powerset, sgn L * pfaffian S (J ∪ L) * pfaffian S (I.1 \ L)‖ ≤
        ∑ L ∈ (I.1 \ J).powerset, ‖pfaffian S (J ∪ L)‖ * ‖pfaffian S (I.1 \ L)‖ := by
      calc
        ‖∑ L ∈ (I.1 \ J).powerset, sgn L * pfaffian S (J ∪ L) * pfaffian S (I.1 \ L)‖
            ≤ ∑ L ∈ (I.1 \ J).powerset, ‖sgn L * pfaffian S (J ∪ L) * pfaffian S (I.1 \ L)‖ :=
          norm_sum_le _ _
        _ = ∑ L ∈ (I.1 \ J).powerset, ‖pfaffian S (J ∪ L)‖ * ‖pfaffian S (I.1 \ L)‖ := by
          refine Finset.sum_congr rfl fun L _ => by
            rw [norm_mul, norm_mul, hsgn L, one_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (I.1 \ J).powerset
      (fun _ => (1 : ℝ)) (fun L => ‖pfaffian S (J ∪ L)‖ * ‖pfaffian S (I.1 \ L)‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, mul_pow] at hcs
    have hcard_le : ((I.1 \ J).powerset.card : ℝ) ≤ (2 : ℝ) ^ r := by
      rw [Finset.card_powerset]
      have hle : (I.1 \ J).card ≤ r := (Finset.card_le_card Finset.sdiff_subset).trans_eq I.2
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hle
    calc
      ‖∑ L ∈ (I.1 \ J).powerset, sgn L * pfaffian S (J ∪ L) * pfaffian S (I.1 \ L)‖ ^ 2
          ≤ (∑ L ∈ (I.1 \ J).powerset, ‖pfaffian S (J ∪ L)‖ * ‖pfaffian S (I.1 \ L)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ ((I.1 \ J).powerset.card : ℝ) *
            ∑ L ∈ (I.1 \ J).powerset, ‖pfaffian S (J ∪ L)‖ ^ 2 * ‖pfaffian S (I.1 \ L)‖ ^ 2 := hcs
      _ ≤ (2 : ℝ) ^ r *
            ∑ L ∈ (I.1 \ J).powerset, ‖pfaffian S (J ∪ L)‖ ^ 2 * ‖pfaffian S (I.1 \ L)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcard_le
          (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  -- Sum over all I with |I| = r; map (I, L) ↦ (J ∪ L, I \ L) is injective into target product!
  set Sup : Finset (Finset (Fin N)) :=
    (Finset.univ : Finset (Finset (Fin N))).filter (fun A => J ⊆ A ∧ A.card ≤ 2 * r)
  have hdouble :
      ∑ I : {I : Finset (Fin N) // I.card = r},
        ∑ L ∈ (I.1 \ J).powerset, ‖pfaffian S (J ∪ L)‖ ^ 2 * ‖pfaffian S (I.1 \ L)‖ ^ 2 ≤
      (∑ A ∈ Sup, ‖pfaffian S A‖ ^ 2) * (∑ K : Finset (Fin N), ‖pfaffian S K‖ ^ 2) := by
    let P : Finset (Σ _I : {I : Finset (Fin N) // I.card = r}, Finset (Fin N)) :=
      Finset.univ.sigma fun I : {I : Finset (Fin N) // I.card = r} => (I.1 \ J).powerset
    have hLHS : ∑ I : {I : Finset (Fin N) // I.card = r},
        ∑ L ∈ (I.1 \ J).powerset, ‖pfaffian S (J ∪ L)‖ ^ 2 * ‖pfaffian S (I.1 \ L)‖ ^ 2 =
        ∑ p ∈ P, ‖pfaffian S (J ∪ p.2)‖ ^ 2 * ‖pfaffian S (p.1.1 \ p.2)‖ ^ 2 :=
      (Finset.sum_sigma Finset.univ (fun I : {I : Finset (Fin N) // I.card = r} => (I.1 \ J).powerset)
        (fun p => ‖pfaffian S (J ∪ p.2)‖ ^ 2 * ‖pfaffian S (p.1.1 \ p.2)‖ ^ 2)).symm
    have hRHS : (∑ A ∈ Sup, ‖pfaffian S A‖ ^ 2) * (∑ K : Finset (Fin N), ‖pfaffian S K‖ ^ 2) =
        ∑ q ∈ Sup ×ˢ (Finset.univ : Finset (Finset (Fin N))),
          ‖pfaffian S q.1‖ ^ 2 * ‖pfaffian S q.2‖ ^ 2 := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ => Finset.mul_sum _ _ _
    rw [hLHS, hRHS]
    let φ : (Σ _I : {I : Finset (Fin N) // I.card = r}, Finset (Fin N)) →
        Finset (Fin N) × Finset (Fin N) :=
      fun p => (J ∪ p.2, p.1.1 \ p.2)
    have hmaps : ∀ p ∈ P, φ p ∈ Sup ×ˢ (Finset.univ : Finset (Finset (Fin N))) := by
      intro ⟨I, L⟩ hp
      simp only [P, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powerset] at hp
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.subset_union_left, ?_⟩, Finset.mem_univ _⟩
      have hLcard : L.card ≤ r :=
        (Finset.card_le_card (hp.trans Finset.sdiff_subset)).trans_eq I.2
      calc
        (J ∪ L).card ≤ J.card + L.card := Finset.card_union_le J L
        _ ≤ r + r := by omega
        _ = 2 * r := by omega
    have hinj : Set.InjOn φ P := by
      intro ⟨I₁, L₁⟩ hp₁ ⟨I₂, L₂⟩ hp₂ hEq
      rw [Finset.mem_coe] at hp₁ hp₂
      simp only [P, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powerset] at hp₁ hp₂
      rcases Prod.mk.inj hEq with ⟨hA, hK⟩
      have hdisj₁ : Disjoint J L₁ :=
        Finset.disjoint_left.mpr fun x hxJ hxL => (Finset.mem_sdiff.mp (hp₁ hxL)).2 hxJ
      have hdisj₂ : Disjoint J L₂ :=
        Finset.disjoint_left.mpr fun x hxJ hxL => (Finset.mem_sdiff.mp (hp₂ hxL)).2 hxJ
      have hLeq : L₁ = L₂ := by
        rw [← Finset.union_sdiff_cancel_left hdisj₁, hA, Finset.union_sdiff_cancel_left hdisj₂]
      subst hLeq
      have hIeq : I₁.1 = I₂.1 := by
        have hsub1 : L₁ ⊆ I₁.1 := hp₁.trans Finset.sdiff_subset
        have hsub2 : L₁ ⊆ I₂.1 := hp₂.trans Finset.sdiff_subset
        rw [← Finset.union_sdiff_of_subset hsub1, hK, Finset.union_sdiff_of_subset hsub2]
      exact Sigma.ext (Subtype.ext hIeq) HEq.rfl
    calc
      ∑ p ∈ P, ‖pfaffian S (J ∪ p.2)‖ ^ 2 * ‖pfaffian S (p.1.1 \ p.2)‖ ^ 2
          = ∑ q ∈ P.image φ, ‖pfaffian S q.1‖ ^ 2 * ‖pfaffian S q.2‖ ^ 2 := by
            rw [Finset.sum_image hinj]
      _ ≤ ∑ q ∈ Sup ×ˢ (Finset.univ : Finset (Finset (Fin N))),
            ‖pfaffian S q.1‖ ^ 2 * ‖pfaffian S q.2‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    τ ^ (2 * r) ≤ (B * Bᴴ).det.re := hgram
    _ = ∑ I : {I : Finset (Fin N) // I.card = r},
          ‖(S.submatrix (J.orderEmbOfFin hJ) (I.1.orderEmbOfFin I.2)).det‖ ^ 2 := hcb
    _ ≤ ∑ I : {I : Finset (Fin N) // I.card = r},
          (2 : ℝ) ^ r * ∑ L ∈ (I.1 \ J).powerset,
            ‖pfaffian S (J ∪ L)‖ ^ 2 * ‖pfaffian S (I.1 \ L)‖ ^ 2 :=
        Finset.sum_le_sum fun I _ => hI_bound I
    _ = (2 : ℝ) ^ r * ∑ I : {I : Finset (Fin N) // I.card = r},
          ∑ L ∈ (I.1 \ J).powerset, ‖pfaffian S (J ∪ L)‖ ^ 2 * ‖pfaffian S (I.1 \ L)‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 : ℝ) ^ r * ((∑ A ∈ Sup, ‖pfaffian S A‖ ^ 2) *
          (∑ K : Finset (Fin N), ‖pfaffian S K‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hdouble (by positivity)
    _ ≤ (2 : ℝ) ^ r * ((∑ A ∈ Sup, ‖pfaffian S A‖ ^ 2) *
          Real.exp ((∑ i : Fin N, ∑ j : Fin N, ‖S i j‖ ^ 2) / 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sum_sq_pfaffian_le_exp hS)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (by positivity)
    _ = (2 : ℝ) ^ r * (∑ A ∈ Sup, ‖pfaffian S A‖ ^ 2) *
          Real.exp ((∑ i : Fin N, ∑ j : Fin N, ‖S i j‖ ^ 2) / 2) := by ring

end SecantQuant
