import SecantEndpoint.ScaleBasic

noncomputable section
namespace SecantEndpoint
open Matrix Finset Module SecantDegree SecantThreshold Filter Topology
open scoped Classical ComplexOrder MatrixOrder

section CongruenceScaling
variable {n : ℕ} {E : Type} [Fintype E]
/-- Frobenius norm invariance under unitary congruence `U * M * Uᵀ`. -/
private theorem frobenius_unitary_congruence (U M : Matrix (Fin n) (Fin n) ℂ)
    (hU : Uᴴ * U = 1) :
    ((U * M * Uᵀ) * (U * M * Uᵀ)ᴴ).trace = (M * Mᴴ).trace := by
  have hUt : Uᵀ * (Uᵀ)ᴴ = 1 := by
    rw [show (Uᵀ)ᴴ = (Uᴴ)ᵀ by rfl, ← Matrix.transpose_mul, hU, Matrix.transpose_one]
  calc ((U * M * Uᵀ) * (U * M * Uᵀ)ᴴ).trace
      = (U * M * (Uᵀ * (Uᵀ)ᴴ) * Mᴴ * Uᴴ).trace := by
        simp [conjTranspose_mul, Matrix.mul_assoc]
    _ = (U * M * Mᴴ * Uᴴ).trace := by rw [hUt, Matrix.mul_one]
    _ = ((Uᴴ * U) * (M * Mᴴ)).trace := by
        rw [trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = (M * Mᴴ).trace := by rw [hU, Matrix.one_mul]


set_option maxHeartbeats 900000 in
/-- Uniform lower bound on the constrained potential, with the rank deficit
as the slope in the logarithmic radius. -/
theorem scalePotential_lower (bank : Fin n → Fin 3) (A : E → Matrix (Fin n) (Fin n) ℂ)
    (hl_pos : 0 < compressionRank (spanSpace A)) :
    ∃ C : ℝ, ∀ (t : ℝ), 1 ≤ t → ∀ g : Matrix (Fin n) (Fin n) ℂ,
      IsUnit g → IsBlockDiag bank g → gᴴ * g ≤ ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) →
      -C - 2 * ((n - compressionRank (spanSpace A) : ℕ) : ℝ) * Real.log t ≤ scalePotential A g := by
  set l := compressionRank (spanSpace A)
  -- Step 1: Compactness on the block-unitary group yields uniform delta > 0 for matchings of size l!
  let Ublk : Set (Matrix (Fin n) (Fin n) ℂ) := {V | IsBlockDiag bank V ∧ Vᴴ * V = 1}
  have hUblk_compact : IsCompact Ublk := compact_block_unitaries bank
  have hUblk_ne : Ublk.Nonempty := ⟨1, isBlockDiag_one bank, by simp⟩
  -- For each size-l matching M, h_M(V) = min_{(i,j) in M} max_{e in E} |(V A_e V^T)_{ij}|.
  let MatchL : Finset (Finset (Fin n × Fin n)) :=
    (Finset.univ : Finset (Fin n × Fin n)).powerset.filter fun M =>
      M.card = l ∧ (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) ∧ (∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q)
  have hMatchL_ne : MatchL.Nonempty := by
    obtain ⟨M, hM, hMcard⟩ := exists_support_matching_of_compressionRank (spanSpace A)
    exact ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      hMcard, hM.2.1, hM.2.2⟩⟩
  have hE_ne : Nonempty E := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hbot : spanSpace A = ⊥ := by
      unfold spanSpace
      rw [Set.range_eq_empty, Submodule.span_empty]
    have := (compressionRank_eq_zero_iff (spanSpace A)).mpr hbot
    omega
  let maxEntry (V : Matrix (Fin n) (Fin n) ℂ) (p : Fin n × Fin n) : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun e : E => ‖(V * A e * Vᵀ) p.1 p.2‖
  let hMatch (V : Matrix (Fin n) (Fin n) ℂ) (M : Finset (Fin n × Fin n)) : ℝ :=
    if hne : M.Nonempty then M.inf' hne (maxEntry V) else 0
  let hBest (V : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
    MatchL.sup' hMatchL_ne (hMatch V)
  have hBest_cont : Continuous hBest := by
    refine Continuous.finset_sup'_apply (f := fun M V => hMatch V M) hMatchL_ne fun M _ => ?_
    by_cases hM : M.Nonempty
    · simp only [hMatch, dite_eq_left hM]
      refine Continuous.finset_inf'_apply (f := fun p V => maxEntry V p) hM fun p _ => ?_
      refine Continuous.finset_sup'_apply
        (f := fun e (V : Matrix (Fin n) (Fin n) ℂ) => ‖(V * A e * Vᵀ) p.1 p.2‖)
        univ_nonempty fun e _ => ?_
      exact (((continuous_id.mul continuous_const).mul continuous_id.matrix_transpose).matrix_elem p.1 p.2).norm
    · simp only [hMatch, dite_eq_right hM]
      exact continuous_const
  have hBest_pos : ∀ V ∈ Ublk, 0 < hBest V := by
    intro V hV
    have hVunit : IsUnit V := Matrix.isUnit_iff_isUnit_det _ |>.mpr (by
      have hd := congrArg Matrix.det hV.2
      rw [det_mul, det_conjTranspose, det_one] at hd
      exact isUnit_iff_ne_zero.mpr fun hz => by rw [hz, mul_zero] at hd; exact zero_ne_one hd)
    have hVtunit : IsUnit Vᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hVunit)
    let LV := mulSpace V (spanSpace A) Vᵀ
    have hLV_cr : compressionRank LV = l :=
      compressionRank_mulSpace_units hVunit.unit (spanSpace A) hVtunit.unit
    obtain ⟨M, hM, hMcard⟩ := exists_support_matching_of_compressionRank LV
    rw [hLV_cr] at hMcard
    have hM_mem : M ∈ MatchL := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hMcard, hM.2.1, hM.2.2⟩
    have hM_ne : M.Nonempty := Finset.card_pos.mp (by omega)
    refine lt_of_lt_of_le ?_ (Finset.le_sup' (hMatch V) hM_mem)
    simp only [hMatch, hM_ne, ↓reduceDIte]
    rw [Finset.lt_inf'_iff]
    intro p hp
    obtain ⟨B, hB, hBne⟩ := hM.1 p hp
    -- Since B ∈ mulSpace V (spanSpace A) Vᵀ, some generator V * A e * Vᵀ has nonzero (p.1, p.2) entry!
    have hex_e : ∃ e : E, (V * A e * Vᵀ) p.1 p.2 ≠ 0 := by
      by_contra! hall
      apply hBne
      obtain ⟨M₀, hM₀, rfl⟩ := Submodule.mem_map.mp hB
      change (V * M₀ * Vᵀ) p.1 p.2 = 0
      clear hB hBne
      induction hM₀ using Submodule.span_induction with
      | mem x hx => obtain ⟨e, rfl⟩ := hx; exact hall e
      | zero => simp
      | add x y _ _ hx hy =>
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, hx, hy, add_zero]
      | smul c x _ hx =>
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, hx, mul_zero]
    obtain ⟨e, he⟩ := hex_e
    exact lt_of_lt_of_le (norm_pos_iff.mpr he) (Finset.le_sup' (fun e : E => ‖(V * A e * Vᵀ) p.1 p.2‖) (Finset.mem_univ e))
  obtain ⟨V₀, hV₀_mem, hV₀_min⟩ := hUblk_compact.exists_isMinOn hUblk_ne hBest_cont.continuousOn
  set δ : ℝ := hBest V₀
  have hδ_pos : 0 < δ := hBest_pos V₀ hV₀_mem
  -- Step 2: Equation (17) lower bound F(g) >= -C - 2 * (n - l) * log t whenever gᴴ g <= t^2 • 1!
  have hl_le_n : l ≤ n := by
    have := compressionRank_le_card_cols (spanSpace A)
    simpa [Fintype.card_fin] using this
  let C_lb : ℝ := (l : ℝ) * |1 / 2 + Real.log δ| + 1
  have hF_lower : ∀ (t : ℝ), 1 ≤ t → ∀ g : Matrix (Fin n) (Fin n) ℂ,
      IsUnit g → IsBlockDiag bank g → gᴴ * g ≤ ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) →
      -C_lb - 2 * ((n - l : ℕ) : ℝ) * Real.log t ≤ scalePotential A g := by
    intro t ht g hunit hblk hcap
    obtain ⟨U, V, s, _, hV_blk, hU_unit, hV_unit, hs_pos, rfl⟩ := exists_block_svd hblk hunit
    have hV_mem : V ∈ Ublk := ⟨hV_blk, hV_unit⟩
    have hV_ge : δ ≤ hBest V := hV₀_min hV_mem
    obtain ⟨M, hM_mem, hM_eq⟩ := Finset.exists_mem_eq_sup' hMatchL_ne (hMatch V)
    have hM_card : M.card = l := (Finset.mem_filter.mp hM_mem).2.1
    have hM_inj1 := (Finset.mem_filter.mp hM_mem).2.2.1
    have hM_inj2 := (Finset.mem_filter.mp hM_mem).2.2.2
    have hM_ne : M.Nonempty := Finset.card_pos.mp (by omega)
    have hM_delta : ∀ p ∈ M, δ ≤ maxEntry V p := fun p hp => by
      have h1 : hMatch V M = hBest V := hM_eq.symm
      rw [← h1] at hV_ge
      simp only [hMatch, hM_ne, ↓reduceDIte] at hV_ge
      exact hV_ge.trans (Finset.inf'_le _ hp)
    -- Every singular value satisfies s_i <= t (from gᴴ g <= t^2 • 1).
    have hs_le_t : ∀ i : Fin n, s i ≤ t := by
      intro i
      let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun k => (s k : ℂ)
      have hgg : (U * D * V)ᴴ * (U * D * V) = Vᴴ * Matrix.diagonal (fun k => ((s k ^ 2 : ℝ) : ℂ)) * V := by
        have hDh : Dᴴ = D := by
          unfold D
          rw [diagonal_conjTranspose]
          congr 1
        have hDD : D * D = Matrix.diagonal (fun k => ((s k ^ 2 : ℝ) : ℂ)) := by
          simp only [D, Matrix.diagonal_mul_diagonal, sq, Complex.ofReal_mul]
        calc (U * D * V)ᴴ * (U * D * V)
            = Vᴴ * Dᴴ * (Uᴴ * U) * D * V := by simp [conjTranspose_mul, Matrix.mul_assoc]
          _ = Vᴴ * (D * D) * V := by rw [hU_unit, Matrix.mul_one, hDh]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [hDD]
      have hconj := ((Matrix.le_iff.mp hcap).mul_mul_conjTranspose_same V).diag_nonneg (i := i)
      rw [hgg] at hconj
      have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV_unit
      have hsimp : V * (((t ^ 2 : ℝ) : ℂ) • 1 - Vᴴ * Matrix.diagonal (fun k => ((s k ^ 2 : ℝ) : ℂ)) * V) * Vᴴ =
          ((t ^ 2 : ℝ) : ℂ) • 1 - Matrix.diagonal (fun k => ((s k ^ 2 : ℝ) : ℂ)) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hV']
        simp only [← Matrix.mul_assoc, hV', Matrix.one_mul]
        rw [Matrix.mul_assoc, hV', Matrix.mul_one]
      rw [hsimp] at hconj
      have hre := (Complex.nonneg_iff.mp hconj).1
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, diagonal_apply_eq,
        smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at hre
      have hsq : s i ^ 2 ≤ t ^ 2 := by linarith
      nlinarith [hs_pos i]
    -- Compute |det(U * D * V)| = prod s_i!
    have hdet_norm : ‖(U * Matrix.diagonal (fun k => (s k : ℂ)) * V).det‖ = ∏ i : Fin n, s i := by
      have hnormU : ‖U.det‖ = 1 := by
        have h := congrArg Matrix.det hU_unit
        rw [det_mul, det_conjTranspose, det_one] at h
        have hh := congrArg norm h
        rw [norm_mul, norm_star, norm_one] at hh
        nlinarith only [hh, norm_nonneg U.det]
      have hnormV : ‖V.det‖ = 1 := by
        have h := congrArg Matrix.det hV_unit
        rw [det_mul, det_conjTranspose, det_one] at h
        have hh := congrArg norm h
        rw [norm_mul, norm_star, norm_one] at hh
        nlinarith only [hh, norm_nonneg V.det]
      rw [det_mul, det_mul, norm_mul, norm_mul, hnormU, hnormV, one_mul, mul_one, det_diagonal,
        norm_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (hs_pos i).le]
    -- Lower bound the Frobenius trace by sum_{(i,j) in M} δ^2 * (s i * s j)^2!
    have htr_ge : ∑ p ∈ M, δ ^ 2 * (s p.1 * s p.2) ^ 2 ≤
        (density (fun e => (U * Matrix.diagonal (fun k => (s k : ℂ)) * V) * A e *
          (U * Matrix.diagonal (fun k => (s k : ℂ)) * V)ᵀ)).trace.re := by
      let D := Matrix.diagonal (fun k : Fin n => (s k : ℂ))
      have hterm (e : E) :
          (((U * D * V) * A e * (U * D * V)ᵀ) * ((U * D * V) * A e * (U * D * V)ᵀ)ᴴ).trace =
          ((D * (V * A e * Vᵀ) * D) * (D * (V * A e * Vᵀ) * D)ᴴ).trace := by
        have hassoc : (U * D * V) * A e * (U * D * V)ᵀ = U * (D * (V * A e * Vᵀ) * D) * Uᵀ := by
          simp only [D, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
        rw [hassoc, frobenius_unitary_congruence U _ hU_unit]
      have htr_eq : (density (fun e => (U * D * V) * A e * (U * D * V)ᵀ)).trace.re =
          ∑ p : Fin n × Fin n, (s p.1 * s p.2) ^ 2 * ∑ e : E, ‖(V * A e * Vᵀ) p.1 p.2‖ ^ 2 := by
        unfold density
        rw [trace_sum, Complex.re_sum]
        simp_rw [hterm]
        have hsingle (e : E) :
            ((D * (V * A e * Vᵀ) * D) * (D * (V * A e * Vᵀ) * D)ᴴ).trace.re =
            ∑ p : Fin n × Fin n, (s p.1 * s p.2) ^ 2 * ‖(V * A e * Vᵀ) p.1 p.2‖ ^ 2 := by
          rw [Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [D, diagonal_mul, mul_diagonal, conjTranspose_apply, star_mul,
            Complex.star_def, Complex.conj_ofReal]
          have h1 : (s i : ℂ) * (V * A e * Vᵀ) i j * (s j : ℂ) *
              ((s j : ℂ) * ((starRingEnd ℂ) ((V * A e * Vᵀ) i j) * (s i : ℂ))) =
              (((s i * s j) ^ 2 * ‖(V * A e * Vᵀ) i j‖ ^ 2 : ℝ) : ℂ) := by
            have hns : (V * A e * Vᵀ) i j * (starRingEnd ℂ) ((V * A e * Vᵀ) i j) =
                ((‖(V * A e * Vᵀ) i j‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast at hns ⊢
            linear_combination ((s i : ℂ) ^ 2 * (s j : ℂ) ^ 2) * hns
          rw [h1, Complex.ofReal_re]
        simp_rw [hsingle]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
      rw [htr_eq]
      calc ∑ p ∈ M, δ ^ 2 * (s p.1 * s p.2) ^ 2
          ≤ ∑ p ∈ M, (s p.1 * s p.2) ^ 2 * ∑ e : E, ‖(V * A e * Vᵀ) p.1 p.2‖ ^ 2 := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨e₀, _, he₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
              (fun e : E => ‖(V * A e * Vᵀ) p.1 p.2‖)
            have hge := hM_delta p hp
            unfold maxEntry at hge
            rw [he₀] at hge
            have hsq : δ ^ 2 ≤ ∑ e : E, ‖(V * A e * Vᵀ) p.1 p.2‖ ^ 2 := by
              calc δ ^ 2 ≤ ‖(V * A e₀ * Vᵀ) p.1 p.2‖ ^ 2 := pow_le_pow_left₀ hδ_pos.le hge 2
                _ ≤ ∑ e : E, ‖(V * A e * Vᵀ) p.1 p.2‖ ^ 2 :=
                    Finset.single_le_sum (f := fun e => ‖(V * A e * Vᵀ) p.1 p.2‖ ^ 2)
                      (fun e _ => sq_nonneg _) (Finset.mem_univ e₀)
            rw [mul_comm (δ ^ 2)]
            exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ ≤ ∑ p : Fin n × Fin n, (s p.1 * s p.2) ^ 2 * ∑ e : E, ‖(V * A e * Vᵀ) p.1 p.2‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ M) fun p _ _ =>
              mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun e _ => sq_nonneg _)
    -- Split 2 log |det g| = sum_i log s_i + sum_j log s_j along matched vs unmatched coordinates!
    let R_M : Finset (Fin n) := M.image Prod.fst
    let C_M : Finset (Fin n) := M.image Prod.snd
    have hRM_card : R_M.card = l := by
      rw [Finset.card_image_of_injOn (fun p hp q hq h => hM_inj1 p hp q hq h), hM_card]
    have hCM_card : C_M.card = l := by
      rw [Finset.card_image_of_injOn (fun p hp q hq h => hM_inj2 p hp q hq h), hM_card]
    have hlog_det : 2 * Real.log ‖(U * Matrix.diagonal (fun k => (s k : ℂ)) * V).det‖ =
        (∑ p ∈ M, Real.log (s p.1 * s p.2)) +
        (∑ i ∈ Finset.univ \ R_M, Real.log (s i)) + (∑ j ∈ Finset.univ \ C_M, Real.log (s j)) := by
      rw [hdet_norm, Real.log_prod (fun i _ => (hs_pos i).ne')]
      have h1 : ∑ i : Fin n, Real.log (s i) = (∑ i ∈ R_M, Real.log (s i)) + ∑ i ∈ Finset.univ \ R_M, Real.log (s i) :=
        (Finset.sum_sdiff (Finset.subset_univ R_M)).symm.trans (add_comm _ _)
      have h2 : ∑ j : Fin n, Real.log (s j) = (∑ j ∈ C_M, Real.log (s j)) + ∑ j ∈ Finset.univ \ C_M, Real.log (s j) :=
        (Finset.sum_sdiff (Finset.subset_univ C_M)).symm.trans (add_comm _ _)
      have hR_sum : ∑ i ∈ R_M, Real.log (s i) = ∑ p ∈ M, Real.log (s p.1) :=
        Finset.sum_image (fun p hp q hq h => hM_inj1 p hp q hq h)
      have hC_sum : ∑ j ∈ C_M, Real.log (s j) = ∑ p ∈ M, Real.log (s p.2) :=
        Finset.sum_image (fun p hp q hq h => hM_inj2 p hp q hq h)
      have hM_sum : ∑ p ∈ M, Real.log (s p.1 * s p.2) =
          (∑ p ∈ M, Real.log (s p.1)) + ∑ p ∈ M, Real.log (s p.2) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => Real.log_mul (hs_pos p.1).ne' (hs_pos p.2).ne'
      linarith
    have hunm1 : ∑ i ∈ Finset.univ \ R_M, Real.log (s i) ≤ ((n - l : ℕ) : ℝ) * Real.log t := by
      calc ∑ i ∈ Finset.univ \ R_M, Real.log (s i)
          ≤ ∑ _i ∈ Finset.univ \ R_M, Real.log t :=
            Finset.sum_le_sum fun i _ => Real.log_le_log (hs_pos i) (hs_le_t i)
        _ = ((n - l : ℕ) : ℝ) * Real.log t := by
            rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ R_M), Finset.card_univ,
              Fintype.card_fin, hRM_card, nsmul_eq_mul]
    have hunm2 : ∑ j ∈ Finset.univ \ C_M, Real.log (s j) ≤ ((n - l : ℕ) : ℝ) * Real.log t := by
      calc ∑ j ∈ Finset.univ \ C_M, Real.log (s j)
          ≤ ∑ _j ∈ Finset.univ \ C_M, Real.log t :=
            Finset.sum_le_sum fun j _ => Real.log_le_log (hs_pos j) (hs_le_t j)
        _ = ((n - l : ℕ) : ℝ) * Real.log t := by
            rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ C_M), Finset.card_univ,
              Fintype.card_fin, hCM_card, nsmul_eq_mul]
    -- Each matched term satisfies (δ^2 / 2) x^2 - log x >= 1/2 + log δ (since log y <= y - 1 for y = δ^2 x^2)!
    have hmatched : ∑ p ∈ M, ((1 / 2 : ℝ) * (δ ^ 2 * (s p.1 * s p.2) ^ 2) - Real.log (s p.1 * s p.2)) ≥
        (l : ℝ) * (1 / 2 + Real.log δ) := by
      calc (l : ℝ) * (1 / 2 + Real.log δ)
          = ∑ _p ∈ M, (1 / 2 + Real.log δ) := by rw [Finset.sum_const, hM_card, nsmul_eq_mul]
        _ ≤ ∑ p ∈ M, ((1 / 2 : ℝ) * (δ ^ 2 * (s p.1 * s p.2) ^ 2) - Real.log (s p.1 * s p.2)) := by
            refine Finset.sum_le_sum fun p _ => ?_
            set x := s p.1 * s p.2
            have hx : 0 < x := mul_pos (hs_pos p.1) (hs_pos p.2)
            have hy : 0 < δ ^ 2 * x ^ 2 := by positivity
            have hlog := Real.log_le_sub_one_of_pos hy
            have hlog_eq : Real.log (δ ^ 2 * x ^ 2) = 2 * Real.log δ + 2 * Real.log x := by
              rw [Real.log_mul (pow_pos hδ_pos 2).ne' (pow_pos hx 2).ne', Real.log_pow, Real.log_pow]
              push_cast; ring
            linarith only [hlog, hlog_eq]
    have hClb : -(C_lb) ≤ (l : ℝ) * (1 / 2 + Real.log δ) := by
      unfold C_lb
      have habs : -(l : ℝ) * |1 / 2 + Real.log δ| ≤ (l : ℝ) * (1 / 2 + Real.log δ) := by
        simpa only [neg_mul, mul_neg] using
          mul_le_mul_of_nonneg_left (neg_abs_le (1 / 2 + Real.log δ)) (Nat.cast_nonneg (α := ℝ) l)
      linarith only [habs]
    unfold scalePotential
    rw [hlog_det]
    have hcomb : (1 / 2 : ℝ) * ∑ p ∈ M, δ ^ 2 * (s p.1 * s p.2) ^ 2 - ∑ p ∈ M, Real.log (s p.1 * s p.2) =
        ∑ p ∈ M, ((1 / 2 : ℝ) * (δ ^ 2 * (s p.1 * s p.2) ^ 2) - Real.log (s p.1 * s p.2)) := by
      rw [Finset.mul_sum, Finset.sum_sub_distrib]
    linarith only [hClb, hcomb, htr_ge, hmatched, hunm1, hunm2]
  exact ⟨C_lb, hF_lower⟩

end CongruenceScaling
end SecantEndpoint
