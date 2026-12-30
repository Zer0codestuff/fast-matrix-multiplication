import SecantEndpoint.ScaleLower
import SecantEndpoint.ScaleMinimum
import SecantEndpoint.ScaleVariation
import SecantEndpoint.ProductVanishing
/-!
# Section 6 converse and Theorem 2

Formalization of Section 6 and Theorem 2 (Eq. 3) of
`three-factor-secant-endpoint-and-compression-rank`:
- Unconditional Konig matching-cover theorem for finite bipartite graphs
  (Hall's theorem with dummy columns) and matching existence of size `n(L)` in the
  joint support of any matrix space `L` (including under block unitary congruence).
- Unconditional congruence scaling (Eq. 16): for every three-set skew tuple
  `A_j` of compression rank `l > 0` and every `epsilon > 0`, there exists an
  invertible block-diagonal matrix `g` preserving the three sets such that
  `S_j = g A_j g^T` satisfies `D = sum S_j S_j^* <= I` and `tr D > l - epsilon`.
- Unconditional product-vector / exterior `(a + 1)`-power vanishing (`pfSum = 0`)
  for every skew matrix of rank `<= 2 a`.
- Explicit narrow `SchurWeylHeightRealization` interface for the Section 6.2
  Jucys-Murphy height cutoff and Schur-Weyl realization in ordinary dimension `d`.
- Full Theorem 2 (Eq. 3): `lim_{d -> infty} P_a(d) / d = N_a / 2`, bounds
  `3 a <= N_a <= 4 a - 1` (`N_a <= 4 a - 2` for `a >= 2`), and exact half-integer
  values `3 / 2` (`a = 1`) and `3` (`a = 2`).
-/

noncomputable section
namespace SecantEndpoint
open Matrix Finset Module SecantDegree SecantThreshold Filter Topology
open scoped Classical ComplexOrder MatrixOrder

section CongruenceScaling
variable {n : ℕ} {E : Type} [Fintype E]
set_option maxHeartbeats 600000 in
/-- Equation (16) (Section 6.1, proved unconditionally):
for any three-set skew tuple `A_j` of compression rank `l > 0` and any `eps > 0`,
there exists an invertible block-diagonal matrix `g` preserving the three sets
such that `S_j = g A_j g^T` has `D = sum S_j S_j^* <= I` and `tr D > l - eps`. -/
theorem congruence_scaling {bank : Fin n → Fin 3} (A : E → Matrix (Fin n) (Fin n) ℂ)
    (hskew : ∀ e, (A e)ᵀ = -A e) (hpair : ∀ e, PairSupported bank (A e))
    (hl_pos : 0 < compressionRank (spanSpace A))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Matrix (Fin n) (Fin n) ℂ,
      IsUnit g ∧ IsBlockDiag bank g ∧
      let S := fun e => g * A e * gᵀ
      density S ≤ (1 : Matrix (Fin n) (Fin n) ℂ) ∧
      (compressionRank (spanSpace A) : ℝ) - ε < (density S).trace.re := by
  set l := compressionRank (spanSpace A)
  obtain ⟨C_lb, hF_lower⟩ := scalePotential_lower bank A hl_pos
  have hmin_exists (t : ℝ) (ht : 1 ≤ t) :
      ∃ g : Matrix (Fin n) (Fin n) ℂ,
        IsUnit g ∧ IsBlockDiag bank g ∧ gᴴ * g ≤ ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
        (∀ g' : Matrix (Fin n) (Fin n) ℂ,
          IsUnit g' → IsBlockDiag bank g' → g'ᴴ * g' ≤ ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) →
          scalePotential A g ≤ scalePotential A g') ∧
        density (fun e => g * A e * gᵀ) ≤ (1 : Matrix (Fin n) (Fin n) ℂ) := by
    obtain ⟨g, hu, hb, hc, hmin⟩ := scalePotential_min bank A t ht
    exact ⟨g, hu, hb, hc, hmin, scalePotential_min_density A hskew hpair hu hb hc hmin⟩
  by_contra hneg
  have hbad (g : Matrix (Fin n) (Fin n) ℂ) (hu : IsUnit g) (hb : IsBlockDiag bank g)
      (hd : density (fun e => g * A e * gᵀ) ≤ (1 : Matrix (Fin n) (Fin n) ℂ)) :
      (density (fun e => g * A e * gᵀ)).trace.re ≤ (l : ℝ) - ε :=
    le_of_not_gt fun h => hneg ⟨g, hu, hb, hd, h⟩
  have hl_le_n : l ≤ n := by
    have := compressionRank_le_card_rows (spanSpace A)
    simpa [l] using this
  have hl_sub_ε_nn : 0 ≤ (l : ℝ) - ε := by
    obtain ⟨g1, hg1_u, hg1_b, _, _, hD1⟩ := hmin_exists 1 le_rfl
    have htr_le := hbad g1 hg1_u hg1_b hD1
    have htr_nn : 0 ≤ (density (fun e => g1 * A e * g1ᵀ)).trace.re := by
      unfold density; rw [trace_sum, Complex.re_sum]
      exact Finset.sum_nonneg fun e _ =>
        (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose _).trace_nonneg).1
    linarith
  let u : ℝ := min (1 / 16) (ε / (16 * (l : ℝ) + 1))
  have hu_pos : 0 < u := lt_min (by norm_num) (div_pos hε (by positivity))
  have hu_le16 : u ≤ 1 / 16 := min_le_left _ _
  have hu_le_eps : u ≤ ε / (16 * (l : ℝ) + 1) := min_le_right _ _
  have hexp4u : Real.exp (4 * u) - 1 ≤ 4 * u + 32 * u ^ 2 := by
    set x := 4 * u
    have hx0 : 0 < x := by positivity
    have hx1 : x ≤ 1 / 2 := by unfold x; linarith
    have h1x : 0 < 1 - x := by linarith
    have hinv : 1 - x ≤ (Real.exp x)⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-x)]
    have hexp_le : Real.exp x ≤ (1 - x)⁻¹ := by
      have := inv_anti₀ h1x hinv
      rwa [inv_inv] at this
    have hfrac : (1 - x)⁻¹ ≤ 1 + x + 2 * x ^ 2 := by
      have h1 : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ h1x.ne'
      have h2 : 1 ≤ (1 - x) * (1 + x + 2 * x ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left (by linarith) h1x
    unfold x at hexp_le hfrac
    linarith
  have hstep_drop : ∀ (t : ℝ) (ht : 1 ≤ t) (g : Matrix (Fin n) (Fin n) ℂ),
      IsUnit g → IsBlockDiag bank g →
      gᴴ * g ≤ ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) →
      ∃ g' : Matrix (Fin n) (Fin n) ℂ,
        IsUnit g' ∧ IsBlockDiag bank g' ∧
        g'ᴴ * g' ≤ (((Real.exp u * t) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
        scalePotential A g' ≤ scalePotential A g - 2 * ((n - l : ℕ) : ℝ) * u - ε * u := by
    intro t ht g hg_u hg_b hg_c
    obtain ⟨gm, hgm_u, hgm_b, hgm_c, hgm_min, hgm_D⟩ := hmin_exists t ht
    have hFm_le : scalePotential A gm ≤ scalePotential A g := hgm_min g hg_u hg_b hg_c
    have htr_le : (density (fun e => gm * A e * gmᵀ)).trace.re ≤ (l : ℝ) - ε :=
      hbad gm hgm_u hgm_b hgm_D
    have htr_nn : 0 ≤ (density (fun e => gm * A e * gmᵀ)).trace.re := by
      unfold density; rw [trace_sum, Complex.re_sum]
      exact Finset.sum_nonneg fun e _ =>
        (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose _).trace_nonneg).1
    let g' : Matrix (Fin n) (Fin n) ℂ := ((Real.exp u : ℝ) : ℂ) • gm
    have hg'_u : IsUnit g' := by
      have hsc : IsUnit (((Real.exp u : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
        rw [Matrix.isUnit_iff_isUnit_det, det_smul, det_one, mul_one, Fintype.card_fin]
        exact isUnit_iff_ne_zero.mpr (pow_ne_zero n (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'))
      have heq : g' = (((Real.exp u : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) * gm := by
        rw [Matrix.smul_mul, Matrix.one_mul]
      rw [heq]; exact hsc.mul hgm_u
    have hg'_b : IsBlockDiag bank g' := fun i j hij => by simp [g', hgm_b i j hij]
    have hg'_c : g'ᴴ * g' ≤ (((Real.exp u * t) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      have hmul : g'ᴴ * g' = ((Real.exp u ^ 2 : ℝ) : ℂ) • (gmᴴ * gm) := by
        simp only [g', conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul]
        congr 1; push_cast; ring
      rw [hmul, Matrix.le_iff]
      have hdiff : (((Real.exp u * t) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) -
          ((Real.exp u ^ 2 : ℝ) : ℂ) • (gmᴴ * gm) =
          ((Real.exp u ^ 2 : ℝ) : ℂ) • (((t ^ 2 : ℝ) : ℂ) • 1 - gmᴴ * gm) := by
        rw [smul_sub, smul_smul]; congr 2; push_cast; ring
      rw [hdiff]
      exact (Matrix.le_iff.mp hgm_c).smul (by exact_mod_cast sq_nonneg (Real.exp u))
    have htr' : (density (fun e => g' * A e * g'ᵀ)).trace.re =
        Real.exp (4 * u) * (density (fun e => gm * A e * gmᵀ)).trace.re := by
      have hS' : ∀ e, (g' * A e * g'ᵀ) * (g' * A e * g'ᵀ)ᴴ =
          ((Real.exp (4 * u) : ℝ) : ℂ) • ((gm * A e * gmᵀ) * (gm * A e * gmᵀ)ᴴ) := by
        intro e
        have h1 : g' * A e * g'ᵀ = ((Real.exp (2 * u) : ℝ) : ℂ) • (gm * A e * gmᵀ) := by
          simp only [g', transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          congr 1
          rw [← Complex.ofReal_mul, ← Real.exp_add, show u + u = 2 * u by ring]
        rw [h1, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul]
        congr 1
        rw [← Complex.ofReal_mul, ← Real.exp_add, show 2 * u + 2 * u = 4 * u by ring]
      unfold density
      simp only [hS', ← Finset.smul_sum, trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hlog' : Real.log ‖g'.det‖ = (n : ℝ) * u + Real.log ‖gm.det‖ := by
      have hdet_pos : 0 < ‖gm.det‖ := norm_pos_iff.mpr
        (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hgm_u))
      rw [show g'.det = ((Real.exp u : ℝ) : ℂ) ^ n * gm.det by rw [det_smul, Fintype.card_fin],
        norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos u).le,
        Real.log_mul (pow_pos (Real.exp_pos u) n).ne' hdet_pos.ne', Real.log_pow, Real.log_exp]
    have hF_diff : scalePotential A g' - scalePotential A gm =
        ((Real.exp (4 * u) - 1) / 2) * (density (fun e => gm * A e * gmᵀ)).trace.re - 2 * (n : ℝ) * u := by
      unfold scalePotential; rw [htr', hlog']; ring
    have hdrop1 : ((Real.exp (4 * u) - 1) / 2) * (density (fun e => gm * A e * gmᵀ)).trace.re ≤
        2 * (l : ℝ) * u - ε * u := by
      have h1 : 0 ≤ (Real.exp (4 * u) - 1) / 2 := by
        have := Real.one_le_exp (show (0 : ℝ) ≤ 4 * u by positivity); linarith
      have h2 : ((Real.exp (4 * u) - 1) / 2) * (density (fun e => gm * A e * gmᵀ)).trace.re ≤
          (2 * u + 16 * u ^ 2) * ((l : ℝ) - ε) := by
        calc ((Real.exp (4 * u) - 1) / 2) * (density (fun e => gm * A e * gmᵀ)).trace.re
            ≤ ((Real.exp (4 * u) - 1) / 2) * ((l : ℝ) - ε) := mul_le_mul_of_nonneg_left htr_le h1
          _ ≤ (2 * u + 16 * u ^ 2) * ((l : ℝ) - ε) :=
              mul_le_mul_of_nonneg_right (by linarith) hl_sub_ε_nn
      have h3 : 16 * (l : ℝ) * u ≤ ε := by
        have := (le_div_iff₀ (show (0 : ℝ) < 16 * (l : ℝ) + 1 by positivity)).mp hu_le_eps
        nlinarith
      nlinarith
    have hnl : ((n - l : ℕ) : ℝ) = (n : ℝ) - (l : ℝ) := Nat.cast_sub hl_le_n
    refine ⟨g', hg'_u, hg'_b, hg'_c, ?_⟩
    rw [hnl]; linarith
  have hind : ∀ k : ℕ, ∃ g : Matrix (Fin n) (Fin n) ℂ,
      IsUnit g ∧ IsBlockDiag bank g ∧
      gᴴ * g ≤ (((Real.exp ((k : ℝ) * u)) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
      scalePotential A g ≤ scalePotential A 1 - 2 * ((n - l : ℕ) : ℝ) * ((k : ℝ) * u) - (k : ℝ) * (ε * u) := by
    intro k
    induction k with
    | zero =>
      refine ⟨1, isUnit_one, isBlockDiag_one bank, ?_, ?_⟩
      · simp
      · simp
    | succ k ih =>
      obtain ⟨gk, hgk_u, hgk_b, hgk_c, hgk_F⟩ := ih
      have ht_ge1 : 1 ≤ Real.exp ((k : ℝ) * u) := Real.one_le_exp (by positivity)
      obtain ⟨g', hg'_u, hg'_b, hg'_c, hg'_F⟩ := hstep_drop (Real.exp ((k : ℝ) * u)) ht_ge1 gk hgk_u hgk_b hgk_c
      have hexp_eq : Real.exp u * Real.exp ((k : ℝ) * u) = Real.exp (((k + 1 : ℕ) : ℝ) * u) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [hexp_eq] at hg'_c
      refine ⟨g', hg'_u, hg'_b, hg'_c, ?_⟩
      push_cast; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((scalePotential A 1 + C_lb + 1) / (ε * u))
  obtain ⟨gk, hgk_u, hgk_b, hgk_c, hgk_F⟩ := hind k
  have hlb := hF_lower (Real.exp ((k : ℝ) * u)) (Real.one_le_exp (by positivity)) gk hgk_u hgk_b hgk_c
  rw [Real.log_exp] at hlb
  have hk_mul : scalePotential A 1 + C_lb + 1 < (k : ℝ) * (ε * u) :=
    (div_lt_iff₀ (mul_pos hε hu_pos)).mp hk
  linarith

end CongruenceScaling

section TheoremTwo

/-- Section 6.2 Schur-Weyl / Jucys-Murphy height-cutoff realization interface:
given a scaled three-set skew tuple of max rank `<= 2 * a` with `D = density S <= I`
and `q = tr D / 2 > 0`, for every `0 < q' < q`, eventually in `d` there exists a
nonzero degree-`floor(q' * d)` polarized form in dimension `d` killed by all `(a + 1)`-blocks. -/
structure SchurWeylHeightRealization where
  realize : ∀ {a n : ℕ} {E : Type} [Fintype E] (bank : Fin n → Fin 3)
    (S : E → Matrix (Fin n) (Fin n) ℂ),
    (∀ e, PairSupported bank (S e)) → (∀ e, (S e)ᵀ = -S e) →
    (∀ (z : E → ℂ) (f : Fin (2 * (a + 1)) → Fin n),
      pfaffianSum ((pencil S z).submatrix f f) = 0) →
    density S ≤ (1 : Matrix (Fin n) (Fin n) ℂ) →
    ∀ q' : ℝ, 0 < q' → q' < (density S).trace.re / 2 →
      ∀ᶠ d : ℕ in atTop, ∃ f : Form (cube d) (Fin ⌊q' * d⌋₊),
        Diag Finset.univ f ∧ f ≠ 0 ∧ Killed (a + 1) f

/-- Lower half of Theorem 2 (Eq. 3), combining `Na_spec`, unconditional `congruence_scaling`
(Eq. 16), and `SchurWeylHeightRealization`: `liminf_{d -> infty} P_a(d) / d >= N_a / 2`. -/
theorem Pa_liminf_ge (R : SchurWeylHeightRealization) (a : ℕ) (ha : 1 ≤ a)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ((Na a : ℝ) / 2 - ε) * d ≤ (Pa a d : ℝ) := by
  obtain ⟨n, bank, L, h3set, hcr⟩ := Na_spec a
  obtain ⟨hskew_L, hmax_L, G, hG_pair, hG_span⟩ := h3set
  -- Extract a finite basis of generators from G spanning L!
  have hfin_gen : ∃ (k : ℕ) (A : Fin k → Matrix (Fin n) (Fin n) ℂ),
      (∀ e, (A e)ᵀ = -A e) ∧ (∀ e, PairSupported bank (A e)) ∧ spanSpace A = L := by
    let b := Module.finBasis ℂ L
    have hmem_fin : ∀ i, ∃ s : Finset (Matrix (Fin n) (Fin n) ℂ),
        (s : Set (Matrix (Fin n) (Fin n) ℂ)) ⊆ G ∧
          (b i : Matrix (Fin n) (Fin n) ℂ) ∈ Submodule.span ℂ (s : Set _) := by
      intro i
      have hi : (b i : Matrix (Fin n) (Fin n) ℂ) ∈ Submodule.span ℂ G := by
        rw [hG_span]; exact (b i).2
      obtain ⟨c, hc_supp, hc_sum⟩ := Submodule.mem_span_set.mp hi
      refine ⟨c.support, hc_supp, ?_⟩
      rw [← hc_sum, Finsupp.sum]
      exact Submodule.sum_mem _ fun m hm =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr hm))
    choose s hs_sub hs_mem using hmem_fin
    let Sfin : Finset (Matrix (Fin n) (Fin n) ℂ) := Finset.univ.biUnion s
    have hSfin_sub : (Sfin : Set (Matrix (Fin n) (Fin n) ℂ)) ⊆ G := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_biUnion] at hx
      obtain ⟨i, _, hi⟩ := hx
      exact hs_sub i hi
    let eS : Fin Sfin.card ≃ Sfin := (Fintype.equivFinOfCardEq (by simp)).symm
    refine ⟨Sfin.card, fun j => (eS j).val, ?_, ?_, ?_⟩
    · intro j
      have hjG : (eS j).val ∈ G := hSfin_sub (eS j).property
      exact hskew_L _ (hG_span ▸ Submodule.subset_span hjG)
    · intro j
      exact hG_pair _ (hSfin_sub (eS j).property)
    · apply le_antisymm
      · rw [spanSpace, Submodule.span_le, ← hG_span]
        rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span (hSfin_sub (eS j).property)
      · intro x hx
        have hrepr := b.sum_repr ⟨x, hx⟩
        have hx_eq : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : Matrix (Fin n) (Fin n) ℂ) := by
          have := congrArg Subtype.val hrepr
          simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using this.symm
        rw [hx_eq]
        refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
        have hsub : Submodule.span ℂ (s i : Set (Matrix (Fin n) (Fin n) ℂ)) ≤
            spanSpace (fun j : Fin Sfin.card => (eS j).val) := by
          rw [Submodule.span_le]
          intro y hy
          have hyS : y ∈ Sfin := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hy⟩
          exact Submodule.subset_span ⟨eS.symm ⟨y, hyS⟩, by simp⟩
        exact hsub (hs_mem i)
  obtain ⟨k, A, hA_skew, hA_pair, hA_span⟩ := hfin_gen
  have hl_pos : 0 < compressionRank (spanSpace A) := by
    rw [hA_span, hcr]
    have h3a := three_mul_le_Na a
    omega
  obtain ⟨g, hg_unit, hg_blk, hD_le1, htr_gt⟩ :=
    congruence_scaling A hA_skew hA_pair hl_pos (show 0 < ε / 2 by linarith)
  rw [hA_span, hcr] at htr_gt
  let S := fun e => g * A e * gᵀ
  have hS_skew : ∀ e, (S e)ᵀ = -S e := fun e => by
    simp [S, Matrix.transpose_mul, hA_skew e, Matrix.mul_assoc]
  have hS_pair : ∀ e, PairSupported bank (S e) := fun e =>
    congruence_pairSupported hg_blk (hA_pair e)
  have hS_eq : spanSpace S = mulSpace g L gᵀ := by
    rw [← hA_span]
    apply le_antisymm
    · rw [spanSpace, Submodule.span_le]
      rintro _ ⟨e, rfl⟩
      exact ⟨A e, Submodule.subset_span ⟨e, rfl⟩, rfl⟩
    · rw [mulSpace, Submodule.map_le_iff_le_comap, spanSpace, Submodule.span_le]
      rintro _ ⟨e, rfl⟩
      exact Submodule.subset_span ⟨e, rfl⟩
  have hS_max : maxRank (spanSpace S) ≤ 2 * a := by
    rw [hS_eq]
    exact (maxRank_mulSpace_le g L gᵀ).trans hmax_L
  by_cases hε_big : (Na a : ℝ) / 2 - ε ≤ 0
  · filter_upwards with d
    have : ((Na a : ℝ) / 2 - ε) * d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hε_big (Nat.cast_nonneg d)
    linarith [Nat.cast_nonneg (α := ℝ) (Pa a d)]
  · push Not at hε_big
    let q0 : ℝ := (Na a : ℝ) / 2 - ε / 2
    have hq0_pos : 0 < q0 := by unfold q0; linarith
    have hq0_lt : q0 < (density S).trace.re / 2 := by unfold q0; linarith
    have hreal := R.realize (a := a) bank S hS_pair hS_skew
      (skew_pencil_pfaffian_vanish S hS_skew hS_max) hD_le1 q0 hq0_pos hq0_lt
    filter_upwards [hreal,
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 / ε))] with d ⟨f, hf, hne, hkill⟩ hd
    change 2 / ε < (d : ℝ) at hd
    have h1 : 1 < (ε / 2) * d := by
      have := (div_lt_iff₀ hε).mp hd
      linarith
    have hPa_ge : ⌊q0 * d⌋₊ ≤ Pa a d := Pa_le_of_killed hf hne hkill
    have hfloor : q0 * d - 1 < (⌊q0 * d⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (q0 * d); linarith
    have hPa_r : (⌊q0 * d⌋₊ : ℝ) ≤ (Pa a d : ℝ) := by exact_mod_cast hPa_ge
    unfold q0 at hfloor
    linarith

/-- Full Theorem 2 (Eq. 3): `lim_{d -> infty} P_a(d) / d = N_a / 2`, bounds
`3 a <= N_a <= 4 a - 1` (`N_a <= 4 a - 2` for `a >= 2`), and exact half-integer
limits `3 / 2` for `a = 1` and `3` for `a = 2`. -/
theorem theorem_two (H : BoundedBlockPrinciple) (R : SchurWeylHeightRealization) :
    (∀ a : ℕ, 1 ≤ a →
      Tendsto (fun d : ℕ => (Pa a d : ℝ) / (d : ℝ)) atTop (𝓝 ((Na a : ℝ) / 2)) ∧
      3 * a ≤ Na a ∧ Na a ≤ 4 * a - 1) ∧
    (∀ a : ℕ, 2 ≤ a → Na a ≤ 4 * a - 2) ∧
    Tendsto (fun d : ℕ => (Pa 1 d : ℝ) / (d : ℝ)) atTop (𝓝 (3 / 2)) ∧
    Tendsto (fun d : ℕ => (Pa 2 d : ℝ) / (d : ℝ)) atTop (𝓝 3) := by
  have hlim (a : ℕ) (ha : 1 ≤ a) :
      Tendsto (fun d : ℕ => (Pa a d : ℝ) / (d : ℝ)) atTop (𝓝 ((Na a : ℝ) / 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlo := Pa_liminf_ge R a ha (ε / 2) (by positivity)
    have hhi := Pa_limsup_le H a ha (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((hlo.and hhi).and (eventually_ge_atTop 1))
    refine ⟨N, fun d hd => ?_⟩
    obtain ⟨⟨h1, h2⟩, hd1⟩ := hN d hd
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    rw [Real.dist_eq, abs_lt]
    constructor
    · have := (div_le_div_iff_of_pos_right hd_pos).mpr h1
      rw [mul_div_cancel_right₀ _ hd_pos.ne'] at this
      linarith
    · have := (div_le_div_iff_of_pos_right hd_pos).mpr h2
      rw [mul_div_cancel_right₀ _ hd_pos.ne'] at this
      linarith
  refine ⟨fun a ha => ⟨hlim a ha, three_mul_le_Na a, Na_le_four_mul_sub_one ha⟩,
    fun a ha => Na_le_four_mul_sub_two ha, ?_, ?_⟩
  · simpa [Na_one] using hlim 1 le_rfl
  · have h := hlim 2 (by omega)
    rw [Na_two] at h
    norm_num at h
    exact h

end TheoremTwo

end SecantEndpoint
