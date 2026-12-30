import SecantCubic.CyclicField
import SecantCubic.DivisionElimination

/-!
# Cyclic Division Algebras and Divisibility of Matrix Blow-Up Rank

Self-contained unconditional algebraic proof that for every finite family of `h x h` complex
matrices `A_1, ..., A_l` and every `t >= 1`, the maximum rank of the `t`-fold Kronecker blow-up
`max_{Z_j in M_t(C)} rank(sum_j A_j ⊗ Z_j)` is divisible by `t`.

This is the key divisibility step for our completely unconditional algebraic proof of the
Section 9 Full Substitution Lemma (`FullSubstitution.lean`).
-/

noncomputable section

namespace SecantCubic

open Finset Matrix MvPolynomial
open scoped Kronecker Classical

open SecantCubic.Cyclic

/-- A nonzero multivariate polynomial over `RatField2` cannot vanish on all points with
coordinates in `ιℂ '' Set.univ`. -/
private theorem exists_complex_eval_ne_zero {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ RatField2) (hP : P ≠ 0) :
    ∃ x : σ → ℂ, eval (ιℂ ∘ x) P ≠ 0 := by
  by_contra! h
  apply hP
  apply MvPolynomial.funext_set (fun _ => Set.range ιℂ)
    (fun _ => Set.infinite_range_of_injective ιℂ_injective)
  intro x hx
  choose y hy using (show ∀ i, ∃ a : ℂ, ιℂ a = x i from fun i => hx i (Set.mem_univ _))
  have he : ιℂ ∘ y = x := funext hy
  rw [← he, h y, map_zero]

/-- Kronecker blow-up of a matrix space `A : Fin l -> Matrix (Fin h) (Fin h) ℂ` by
`Z : Fin l -> Matrix (Fin t) (Fin t) ℂ`. -/
def blowup {h l t : ℕ} (A : Fin l → Matrix (Fin h) (Fin h) ℂ)
    (Z : Fin l → Matrix (Fin t) (Fin t) ℂ) : Matrix (Fin h × Fin t) (Fin h × Fin t) ℂ :=
  ∑ j : Fin l, A j ⊗ₖ Z j

/-- Maximum achievable rank of the `t`-fold Kronecker blow-up of `A`. -/
def maxBlowupRank {h l : ℕ} (A : Fin l → Matrix (Fin h) (Fin h) ℂ) (t : ℕ) : ℕ :=
  Nat.findGreatest (fun r => ∃ Z : Fin l → Matrix (Fin t) (Fin t) ℂ, (blowup A Z).rank = r) (h * t)

theorem blowup_rank_le_max {h l t : ℕ} (A : Fin l → Matrix (Fin h) (Fin h) ℂ)
    (Z : Fin l → Matrix (Fin t) (Fin t) ℂ) :
    (blowup A Z).rank ≤ maxBlowupRank A t :=
  Nat.le_findGreatest
    ((blowup A Z).rank_le_card_height.trans (by simp [Fintype.card_prod]))
    ⟨Z, rfl⟩

theorem exists_blowup_maxRank {h l t : ℕ} (A : Fin l → Matrix (Fin h) (Fin h) ℂ) :
    ∃ Z : Fin l → Matrix (Fin t) (Fin t) ℂ, (blowup A Z).rank = maxBlowupRank A t :=
  Nat.findGreatest_spec (P := fun r => ∃ Z : Fin l → Matrix (Fin t) (Fin t) ℂ, (blowup A Z).rank = r)
    (Nat.zero_le (h * t)) ⟨0, by simp [blowup]⟩

/-- Block expansion of a matrix over `CyclicDiv t ht` to `Matrix (Fin h × Fin t) (Fin h × Fin t) RatField2`. -/
private def blockExpand {h t : ℕ} {ht : 1 ≤ t} (M : Matrix (Fin h) (Fin h) (CyclicDiv t ht)) :
    Matrix (Fin h × Fin t) (Fin h × Fin t) RatField2 :=
  Matrix.of fun r s => (M r.1 s.1).1 r.2 s.2

private theorem blockExpand_mul {h t : ℕ} {ht : 1 ≤ t}
    (M N : Matrix (Fin h) (Fin h) (CyclicDiv t ht)) :
    letI : DivisionRing (CyclicDiv t ht) := cyclicDivRing t ht
    blockExpand (M * N) = blockExpand M * blockExpand N := by
  let _ : DivisionRing (CyclicDiv t ht) := cyclicDivRing t ht
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [blockExpand, of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  -- `((M * N) i₁ j₁).1 = ∑ k₁, (M i₁ k₁).1 * (N k₁ j₁).1`
  have hval : ((M * N) i₁ j₁).1 = ∑ k₁ : Fin h, (M i₁ k₁).1 * (N k₁ j₁).1 := by
    change (∑ k₁ : Fin h, M i₁ k₁ * N k₁ j₁).1 = _
    -- Prove by `Finset.induction_on` that `(∑ k, f k).1 = ∑ k, (f k).1`
    have hsum_val : ∀ (s : Finset (Fin h)) (f : Fin h → CyclicDiv t ht),
        (∑ k ∈ s, f k).1 = ∑ k ∈ s, (f k).1 := by
      intro s f
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert a s ha ih =>
        rw [sum_insert ha, sum_insert ha]
        exact congrArg ((f a).1 + ·) ih
    rw [hsum_val]
    rfl
  erw [hval, Matrix.sum_apply]
  refine sum_congr rfl fun k₁ _ => by rw [Matrix.mul_apply]

private theorem blockExpand_one {h t : ℕ} {ht : 1 ≤ t} :
    letI : DivisionRing (CyclicDiv t ht) := cyclicDivRing t ht
    blockExpand (1 : Matrix (Fin h) (Fin h) (CyclicDiv t ht)) = 1 := by
  let _ : DivisionRing (CyclicDiv t ht) := cyclicDivRing t ht
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [blockExpand, of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i₁ = j₁
  · subst h1
    simp [Matrix.one_apply]
  · simp [h1]

set_option maxHeartbeats 800000 in
/-- Key Divisibility Theorem: for every matrix tuple `A : Fin l -> Matrix (Fin h) (Fin h) ℂ`
and every `t >= 1`, `t` divides `maxBlowupRank A t`! -/
theorem maxBlowupRank_dvd {h l t : ℕ} (ht : 1 ≤ t) (A : Fin l → Matrix (Fin h) (Fin h) ℂ) :
    t ∣ maxBlowupRank A t := by
  let _ : DivisionRing (CyclicDiv t ht) := cyclicDivRing t ht
  let r := maxBlowupRank A t
  obtain ⟨Z₀, hZ₀⟩ := exists_blowup_maxRank (t := t) A
  obtain ⟨rows, cols, hdet₀⟩ := SecantThreshold.rank_minor (blowup A Z₀)
  -- Express the `(rows, cols)` minor of `∑ j, A j ⊗ (∑ a b, c_{j, a, b} B_{a, b})` as a polynomial over `RatField2`!
  let M_poly : Matrix (Fin h × Fin t) (Fin h × Fin t) (MvPolynomial (Fin l × Fin t × Fin t) RatField2) :=
    Matrix.of fun p q =>
      ∑ j : Fin l, C (ιℂ (A j p.1 q.1)) *
        ∑ ab : Fin t × Fin t, X (j, ab) * C (Bmat t ab.1 ab.2 p.2 q.2)
  let P_det : MvPolynomial (Fin l × Fin t × Fin t) RatField2 := (M_poly.submatrix rows cols).det
  -- Show `P_det ≠ 0` by evaluating at the `Bmat`-coordinates of `(Z₀ j).map ιℂ`!
  have hP_ne : P_det ≠ 0 := by
    have hex_coord : ∀ j : Fin l, ∃ c : Fin t × Fin t → RatField2,
        (Z₀ j).map ιℂ = ∑ ab : Fin t × Fin t, c ab • Bmat t ab.1 ab.2 := by
      intro j
      have hmem : (Z₀ j).map ιℂ ∈ Submodule.span RatField2
          (Set.range (fun p : Fin t × Fin t => Bmat t p.1 p.2)) := by
        rw [Bmat_span_eq_top ht]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      exact ⟨c, hc.symm⟩
    choose c₀ hc₀ using hex_coord
    intro h0
    have hev := congrArg (eval fun p : Fin l × Fin t × Fin t => c₀ p.1 p.2) h0
    rw [map_zero] at hev
    have hmat : M_poly.map (eval fun p : Fin l × Fin t × Fin t => c₀ p.1 p.2) =
        (blowup A Z₀).map ιℂ := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [Matrix.map_apply, M_poly, of_apply, map_sum, map_mul, eval_C, eval_X,
        blowup, Matrix.sum_apply, kronecker_apply]
      refine sum_congr rfl fun j _ => ?_
      have hj := congrArg (fun M : Matrix (Fin t) (Fin t) RatField2 => M i₂ j₂) (hc₀ j)
      simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hj
      rw [hj]
    have hdet_eq : eval (fun p : Fin l × Fin t × Fin t => c₀ p.1 p.2) P_det =
        ιℂ (((blowup A Z₀).submatrix rows cols).det) := by
      unfold P_det
      rw [RingHom.map_det_submatrix, hmat, ← RingHom.map_det_submatrix]
    rw [hdet_eq] at hev
    have hzero : ((blowup A Z₀).submatrix rows cols).det = 0 :=
      ιℂ_injective (by rw [map_zero]; exact hev)
    exact hdet₀ hzero
  -- By `exists_complex_eval_ne_zero`, find complex scalars `c : Fin l x Fin t x Fin t -> ℂ` where `P_det ≠ 0`!
  obtain ⟨c, hc⟩ := exists_complex_eval_ne_zero P_det hP_ne
  -- Build the corresponding matrix `M_D : Matrix (Fin h) (Fin h) (CyclicDiv t ht)`!
  -- Each `Z_j = ∑ ab, ιℂ (c (j, ab)) • Bmat t ab.1 ab.2` lies in `CyclicDiv t ht` because `ιℂ x = powLift t ht (ιℂ x)`!
  have hpow_const : ∀ z : ℂ, powLift t ht (ιℂ z) = ιℂ z := fun z => by
    unfold ιℂ
    rw [RingHom.comp_apply, powLift_apply_num ht]
    congr 1
    simp [powSubst, algebraMap_eq]
  let Z_D (j : Fin l) : CyclicDiv t ht :=
    ⟨∑ ab : Fin t × Fin t, ιℂ (c (j, ab)) • Bmat t ab.1 ab.2,
     fun ab => ιℂ (c (j, ab)), by unfold cyclicEmbed; simp_rw [hpow_const]⟩
  let scaleD (z : ℂ) : CyclicDiv t ht :=
    ⟨(ιℂ z) • 1, Pi.single (⟨0, ht⟩, ⟨0, ht⟩) (ιℂ z), by
      unfold cyclicEmbed
      rw [Finset.sum_eq_single (⟨0, ht⟩, ⟨0, ht⟩)]
      · simp [hpow_const, Bmat_zero_zero ht]
      · intro p _ hp; simp [Pi.single_eq_of_ne hp]
      · intro hm; exact (hm (mem_univ _)).elim⟩
  let M_D : Matrix (Fin h) (Fin h) (CyclicDiv t ht) :=
    Matrix.of fun i k => ∑ j : Fin l, scaleD (A j i k) * Z_D j
  -- Show `blockExpand M_D` equals `M_poly.map (eval (ιℂ ∘ c))`!
  have hM_D_exp : blockExpand M_D = M_poly.map (eval (ιℂ ∘ c)) := by
    ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩
    simp only [blockExpand, M_D, of_apply, Matrix.map_apply, M_poly, map_sum, map_mul, eval_C, eval_X,
      Function.comp_apply]
    have hsum_val : ∀ (s : Finset (Fin l)) (f : Fin l → CyclicDiv t ht),
        (∑ j ∈ s, f j).1 = ∑ j ∈ s, (f j).1 := by
      intro s f
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert a s ha ih =>
        rw [sum_insert ha, sum_insert ha]; exact congrArg ((f a).1 + ·) ih
    rw [hsum_val, Matrix.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    change ((scaleD (A j i₁ k₁)).1 * (Z_D j).1) i₂ k₂ = _
    simp only [scaleD, Z_D, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul]
  -- Apply Gaussian elimination over `CyclicDiv t ht`!
  obtain ⟨s, P_D, Q_D, hsh, _, hP_unit, hQ_unit, hdiag⟩ := divisionRing_gaussian_elim h h M_D
  -- Compute `(blockExpand M_D).rank = s * t`!
  have hP_exp_unit : IsUnit (blockExpand P_D) := by
    obtain ⟨u, rfl⟩ := hP_unit
    refine ⟨⟨blockExpand u.val, blockExpand (u⁻¹).val, ?_, ?_⟩, rfl⟩
    · erw [← blockExpand_mul, Units.mul_inv, blockExpand_one]
    · erw [← blockExpand_mul, Units.inv_mul, blockExpand_one]
  have hQ_exp_unit : IsUnit (blockExpand Q_D) := by
    obtain ⟨u, rfl⟩ := hQ_unit
    refine ⟨⟨blockExpand u.val, blockExpand (u⁻¹).val, ?_, ?_⟩, rfl⟩
    · erw [← blockExpand_mul, Units.mul_inv, blockExpand_one]
    · erw [← blockExpand_mul, Units.inv_mul, blockExpand_one]
  have hblock_diag : blockExpand (P_D * M_D * Q_D) =
      Matrix.diagonal fun p : Fin h × Fin t => if p.1.val < s then (1 : RatField2) else 0 := by
    erw [hdiag]
    ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩
    simp only [blockExpand, of_apply, Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases h1 : i₁.val = k₁.val ∧ i₁.val < s
    · rw [ite_eq_left h1]
      have hik : i₁ = k₁ := Fin.ext h1.1
      subst hik
      change ((1 : CyclicDiv t ht).1) i₂ k₂ = _
      simp [h1.2, Matrix.one_apply]
    · rw [ite_eq_right h1]
      change ((0 : CyclicDiv t ht).1) i₂ k₂ = _
      by_cases h2 : i₁ = k₁
      · subst h2
        have hlt : ¬ i₁.val < s := fun h => h1 ⟨rfl, h⟩
        simp [hlt]
      · simp [h2]
  have hrank_eq : (blockExpand M_D).rank = s * t := by
    -- Multiplying on left and right by units preserves rank!
    have hmul_eq : blockExpand P_D * blockExpand M_D * blockExpand Q_D =
        Matrix.diagonal fun p : Fin h × Fin t => if p.1.val < s then (1 : RatField2) else 0 := by
      rw [← blockExpand_mul, ← blockExpand_mul, hblock_diag]
    have hrank_diag : (Matrix.diagonal fun p : Fin h × Fin t =>
        if p.1.val < s then (1 : RatField2) else 0).rank = s * t := by
      rw [Matrix.rank_diagonal]
      have hfilt : (univ.filter fun p : Fin h × Fin t =>
          (if p.1.val < s then (1 : RatField2) else 0) ≠ 0) =
          (univ.filter fun i : Fin h => i.val < s) ×ˢ (univ : Finset (Fin t)) := by
        ext ⟨i, k⟩; simp
      rw [Fintype.card_subtype, hfilt, card_product, card_univ, Fintype.card_fin]
      congr 1
      have hcard : (univ.filter fun i : Fin h => i.val < s).card = (Finset.range s).card := by
        refine Finset.card_bij (fun i _ => i.val) (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, lt_of_lt_of_le (mem_range.mp hm) hsh⟩,
            mem_filter.mpr ⟨mem_univ _, mem_range.mp hm⟩, rfl⟩)
      simpa using hcard
    have hr1 : (blockExpand P_D * blockExpand M_D * blockExpand Q_D).rank = (blockExpand M_D).rank := by
      obtain ⟨uP, huP⟩ := hP_exp_unit
      obtain ⟨uQ, huQ⟩ := hQ_exp_unit
      have hle1 : (blockExpand P_D * blockExpand M_D * blockExpand Q_D).rank ≤ (blockExpand M_D).rank :=
        (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
      have hle2 : (blockExpand M_D).rank ≤ (blockExpand P_D * blockExpand M_D * blockExpand Q_D).rank := by
        have hback : (uP⁻¹ : _) * (blockExpand P_D * blockExpand M_D * blockExpand Q_D) * (uQ⁻¹ : _) =
            blockExpand M_D := by
          rw [← huP, ← huQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
            Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
        conv_lhs => rw [← hback]
        exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
      exact le_antisymm hle1 hle2
    rw [← hr1, hmul_eq, hrank_diag]
  -- Step A: `r <= s * t` (since the `r x r` minor of `blockExpand M_D` is nonzero!)
  have hr_le : r ≤ s * t := by
    rw [← hrank_eq]
    have hdet_ne : ((blockExpand M_D).submatrix rows cols).det ≠ 0 := by
      rw [hM_D_exp, ← RingHom.map_det_submatrix]
      exact hc
    have hrk := rank_of_det_ne_zero hdet_ne
    rw [Fintype.card_fin] at hrk
    exact (hZ₀.symm.trans hrk.symm).le.trans (rank_submatrix_le_of_finite_width _ _ _)
  -- Step B: `s * t <= r` (specialize `(u, v) ∈ ℂ^2` in the polynomial matrix `M_poly_uv`!)
  have hst_le : s * t ≤ r := by
    let M_uv : Matrix (Fin h × Fin t) (Fin h × Fin t) RatPoly2 :=
      Matrix.of fun p q =>
        ∑ j : Fin l, C (A j p.1 q.1) *
          ∑ ab : Fin t × Fin t, C (c (j, ab)) * Bpoly t ab.1 ab.2 p.2 q.2
    have hM_uv : M_uv.map ι₂ = blockExpand M_D := by
      rw [hM_D_exp]
      ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩
      simp only [Matrix.map_apply, M_uv, M_poly, of_apply, map_sum, map_mul, eval_C, eval_X,
        Function.comp_apply, Bmat, ιℂ, RingHom.comp_apply]
    -- Since `(M_uv.map ι₂).rank = s * t`, pick an `(s * t) x (s * t)` minor of `M_uv.map ι₂` with nonzero det!
    obtain ⟨K, f, hf, hs, hi⟩ := exists_linearIndependent' RatField2 (blockExpand M_D).row
    letI := Fintype.ofInjective f hf
    let eR := Fintype.equivOfCardEq (α := Fin (s * t)) (β := K)
      (by rw [Fintype.card_fin, ← hrank_eq, ← (blockExpand M_D).finrank_span_range_row,
        ← hs, finrank_span_eq_card hi])
    let r' : Fin (s * t) → Fin h × Fin t := f ∘ eR
    let B' := (blockExpand M_D).submatrix r' id
    have hB'_rank : B'.rank = Fintype.card (Fin (s * t)) :=
      LinearIndependent.rank_matrix (M := B') (hi.comp eR eR.injective)
    obtain ⟨L', g, hg, ht', hj⟩ := exists_linearIndependent' RatField2 B'.col
    letI := Fintype.ofInjective g hg
    let eC := Fintype.equivOfCardEq (α := Fin (s * t)) (β := L')
      (by rw [← hB'_rank, ← B'.finrank_span_range_col, ← ht', finrank_span_eq_card hj])
    let c' : Fin (s * t) → Fin h × Fin t := g ∘ eC
    have hdet'_ne : ((blockExpand M_D).submatrix r' c').det ≠ 0 :=
      isUnit_iff_ne_zero.mp (((isUnit_iff_isUnit_det _).mp
        (mulVec_injective_iff_isUnit.mp (mulVec_injective_iff.mpr (hj.comp eC eC.injective)))))
    let q_det : RatPoly2 := (M_uv.submatrix r' c').det
    have hq_ne : q_det ≠ 0 := by
      intro h0
      apply hdet'_ne
      rw [← hM_uv, ← RingHom.map_det_submatrix]
      change ι₂ q_det = 0
      rw [h0, map_zero]
    -- Since `q_det ≠ 0`, pick `uv : Fin 2 -> ℂ` where `eval uv q_det ≠ 0`!
    have hex_uv : ∃ uv : Fin 2 → ℂ, eval uv q_det ≠ 0 := by
      by_contra hall; push Not at hall
      exact hq_ne (MvPolynomial.funext fun uv => by rw [hall uv, map_zero])
    obtain ⟨uv, huv⟩ := hex_uv
    let Z' : Fin l → Matrix (Fin t) (Fin t) ℂ := fun j =>
      ∑ ab : Fin t × Fin t, c (j, ab) • (Bpoly t ab.1 ab.2).map (eval uv)
    have hblow_eq : blowup A Z' = M_uv.map (eval uv) := by
      ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩
      simp only [blowup, Z', Matrix.sum_apply, kronecker_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.map_apply, M_uv, of_apply, map_sum, map_mul, eval_C]
    have hdet_spec : ((blowup A Z').submatrix r' c').det ≠ 0 := by
      rw [hblow_eq, ← RingHom.map_det_submatrix]
      exact huv
    have hrk' := rank_of_det_ne_zero hdet_spec
    rw [Fintype.card_fin] at hrk'
    exact hrk'.symm.le.trans ((rank_submatrix_le_of_finite_width _ _ _).trans (blowup_rank_le_max A Z'))
  have heq : maxBlowupRank A t = s * t := le_antisymm hr_le hst_le
  exact ⟨s, by rw [heq, mul_comm]⟩


end SecantCubic
