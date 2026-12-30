import SecantEndpoint.SkewDouble
/-!
# Transfer to Matrix Spaces and Sharp Side of the Endpoint (Section 7)

This module formalizes Section 7 of the manuscript unconditionally:
- `M r`, the maximum compression rank of a complex matrix space of maximum ordinary rank at most `r`,
  with upper bounds `M r <= 2 * r - 1` (`r >= 1`) and `M r <= 2 * r - 2` (`r >= 3`), plus exact
  values `M 0 = 0`, `M 1 = 1`, `M 2 = 3`.
- Skew doubling (`2 * M r <= Na r`): passing from any `m x n` matrix space `L` to the
  `(m + n) x (m + n)` two-bank skew space `[[0, L], [-L^T, 0]]` doubles both max ordinary rank
  and compression rank.
- The Derksen-Makam exterior family (`wedgeMat j`): the `(2j+1)`-dimensional pencil
  `z |-> (z /\ -)` from `Lambda^j C^{2j+1}` to `Lambda^{j+1} C^{2j+1}` has max ordinary rank at
  most `choose (2j) j` and compression rank `choose (2j+1) j`, proving
  `M (choose (2j) j) >= choose (2j+1) j` and `M r / r -> 2` along the exterior subsequence.
- The transfer threshold `R_thresh c = min {r >= 1 | M(r) / r > c}`, finite for every `c < 2`,
  and the quantitative Eq. (18) price-transfer lower bound
  `((c - c') / (2 - c')) * R_thresh c' <= K` for `0 < c' < c < 2`.
-/

noncomputable section

open Matrix Module Filter
open scoped BigOperators Classical

namespace SecantEndpoint

section DerksenMakamExterior

open SecantThreshold.Koszul
open scoped MatrixOrder ComplexOrder
/-- Subsets of `Fin (2*j + 1)` of size `k`. -/
abbrev SubsetFin (j k : ℕ) := {S : Finset (Fin (2 * j + 1)) // S.card = k}

/-- Exterior sign `(-1)^{|{x in S | x < k}|}` for inserting `k` into `S`. -/
def extSign {j : ℕ} (S : Finset (Fin (2 * j + 1))) (k : Fin (2 * j + 1)) : ℂ :=
  ((-1 : ℂ) ^ (S.filter fun x => x < k).card)

/-- Matrix of exterior multiplication `z /\ -` from `Lambda^j C^{2j+1}` to `Lambda^{j+1} C^{2j+1}`. -/
def wedgeMat (j : ℕ) (z : Fin (2 * j + 1) → ℂ) :
    Matrix (SubsetFin j (j + 1)) (SubsetFin j j) ℂ :=
  wedge j z

theorem wedgeMat_linear (j : ℕ) (z : Fin (2 * j + 1) → ℂ) :
    wedgeMat j z = ∑ k : Fin (2 * j + 1), z k • wedgeMat j (Pi.single k 1) := by
  simp [wedgeMat, wedge, Pi.single_apply, ite_smul]
/-- Coordinate generators `e_k /\ -` of the Derksen-Makam exterior space. -/
def wedgeGen (j : ℕ) (k : Fin (2 * j + 1)) :
    Matrix (SubsetFin j (j + 1)) (SubsetFin j j) ℂ :=
  wedgeMat j (Pi.single k 1)

theorem wedgeGen_apply_eq (j : ℕ) (k : Fin (2 * j + 1))
    (T : SubsetFin j (j + 1)) (S : SubsetFin j j) :
    wedgeGen j k T S =
      if k ∈ T.1 ∧ S.1 = T.1.erase k then extSign S.1 k else 0 := by
  have hw : wedgeGen j k = create j k := by
    simp [wedgeGen, wedgeMat, wedge, Pi.single_apply, ite_smul]
  rw [hw, create, Matrix.of_apply]
  have hi : (k ∉ S.val ∧ T.val = insert k S.val) ↔
      (k ∈ T.val ∧ S.val = T.val.erase k) := by
    constructor
    · rintro ⟨hk, hT⟩
      rw [hT, Finset.erase_insert hk]
      exact ⟨Finset.mem_insert_self _ _, rfl⟩
    · rintro ⟨hk, hS⟩
      rw [hS, Finset.insert_erase hk]
      exact ⟨Finset.notMem_erase _ _, rfl⟩
  rw [if_congr hi (by rfl) (by rfl)]
  rfl

private theorem wedgeGen_eq_create (j : ℕ) (k : Fin (2 * j + 1)) :
    wedgeGen j k = create j k := by
  simp [wedgeGen, wedgeMat, wedge, Pi.single_apply, ite_smul]
theorem wedgeGen_norm_sq (j : ℕ) (k : Fin (2 * j + 1))
    (T : SubsetFin j (j + 1)) (S : SubsetFin j j) :
    ‖wedgeGen j k T S‖ ^ 2 = if k ∈ T.1 ∧ S.1 = T.1.erase k then 1 else 0 := by
  rw [wedgeGen_apply_eq]
  split_ifs
  · simp [extSign]
  · simp

theorem wedgeGen_rowGram (j : ℕ) :
    ∑ k : Fin (2 * j + 1), wedgeGen j k * (wedgeGen j k)ᴴ =
      ((j + 1 : ℕ) : ℂ) • (1 : Matrix (SubsetFin j (j + 1)) (SubsetFin j (j + 1)) ℂ) := by
  simp_rw [wedgeGen_eq_create]
  exact degree_sum _ _
theorem wedgeGen_colGram (j : ℕ) :
    ∑ k : Fin (2 * j + 1), (wedgeGen j k)ᴴ * wedgeGen j k =
      ((j + 1 : ℕ) : ℂ) • (1 : Matrix (SubsetFin j j) (SubsetFin j j) ℂ) := by
  simp_rw [wedgeGen_eq_create]
  cases j with
  | zero =>
    have hcard : Fintype.card (Blade (2 * 0 + 1) 1) = 1 := by rw [blade_card]; decide
    ext S T
    have hs : S.val = ∅ := Finset.card_eq_zero.mp S.property
    have ht : T.val = ∅ := Finset.card_eq_zero.mp T.property
    have heq : S = T := Subtype.ext (hs.trans ht.symm)
    have htop : ∀ u : Blade (2 * 0 + 1) 1, u.val = Finset.univ := by
      intro u
      apply Finset.eq_univ_of_card
      simpa using u.property
    have hone (i : Fin (2 * 0 + 1)) (u : Blade (2 * 0 + 1) 1) :
        create 0 i u S = 1 := by
      have hi : ({i} : Finset (Fin (2 * 0 + 1))) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simp)
      simp [create, hs, htop, hi, sgn]
    subst T
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hone,
      star_one, one_mul, Finset.sum_const, Finset.card_univ, hcard, Fintype.card_fin,
      Matrix.smul_apply, Matrix.one_apply_eq]
    norm_num
  | succ k =>
    let n := 2 * (k + 1) + 1
    have heq := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ)
      rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => car (k := k) i i)
    simp only [Finset.sum_add_distrib, ite_true, degree_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at heq
    change ∑ i : Fin n, contract (k + 1) i * create (k + 1) i = _
    apply add_right_cancel (b := ((k + 1 : ℕ) : ℂ) • (1 : Matrix (Blade n (k+1)) _ ℂ))
    rw [heq, ← add_smul]
    rw [← Nat.cast_add, Nat.cast_smul_eq_nsmul, ← nsmul_eq_mul]
    exact congrArg (fun m : ℕ => m • (1 : Matrix (Blade n (k+1)) _ ℂ))
      (show n = k + 1 + 1 + (k + 1) by omega)
/-- Exterior pencil rank bound: `rank(z /\ -) <= choose (2j) j` for every `z : C^{2j+1}`. -/
theorem wedgeMat_rank_le (j : ℕ) (z : Fin (2 * j + 1) → ℂ) :
    (wedgeMat j z).rank ≤ (2 * j).choose j := by
  simpa only [wedgeMat, Nat.add_sub_cancel] using wedge_rank j z
/-- Derksen-Makam exterior family lower bound:
`M (choose (2j) j) >= choose (2j + 1) j` (Section 7). -/
theorem derksen_makam_exterior_lower (j : ℕ) :
    (2 * j + 1).choose j ≤ M ((2 * j).choose j) := by
  let L := spanSpace (wedgeGen j)
  have hmax : maxRank L ≤ (2 * j).choose j := by
    rw [maxRank_le_iff]
    intro A hA
    -- Every element of `spanSpace (wedgeGen j)` has the form `wedgeMat j z`.
    have hex : ∃ z : Fin (2 * j + 1) → ℂ, A = wedgeMat j z := by
      induction hA using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        exact ⟨Pi.single k 1, rfl⟩
      | zero =>
        exact ⟨0, by simp [wedgeMat, wedge]⟩
      | add x y _ _ hx hy =>
        obtain ⟨z₁, rfl⟩ := hx
        obtain ⟨z₂, rfl⟩ := hy
        refine ⟨z₁ + z₂, ?_⟩
        simp only [wedgeMat, wedge, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      | smul a x _ hx =>
        obtain ⟨z, rfl⟩ := hx
        refine ⟨a • z, ?_⟩
        simp only [wedgeMat, wedge, Pi.smul_apply, Finset.smul_sum, smul_smul, smul_eq_mul]
    obtain ⟨z, rfl⟩ := hex
    exact wedgeMat_rank_le j z
  have hcr : (2 * j + 1).choose j ≤ compressionRank L := by
    have hrow : ∑ k : Fin (2 * j + 1), wedgeGen j k * (wedgeGen j k)ᴴ ≤
        ((j + 1 : ℝ) : ℂ) • (1 : Matrix (SubsetFin j (j + 1)) (SubsetFin j (j + 1)) ℂ) := by
      rw [wedgeGen_rowGram]; norm_cast
    have hcol : ∑ k : Fin (2 * j + 1), (wedgeGen j k)ᴴ * wedgeGen j k ≤
        ((j + 1 : ℝ) : ℂ) • (1 : Matrix (SubsetFin j j) (SubsetFin j j) ℂ) := by
      rw [wedgeGen_colGram]; norm_cast
    have htr := gram_trace_le_compressionRank (wedgeGen j) (j + 1 : ℝ) hrow hcol
    have hcard : Fintype.card (SubsetFin j (j + 1)) = (2 * j + 1).choose j := by
      rw [blade_card]
      have h := Nat.choose_symm (show j ≤ 2 * j + 1 by omega)
      rwa [show 2 * j + 1 - j = j + 1 by omega] at h
    rw [wedgeGen_rowGram, trace_smul, trace_one, hcard, smul_eq_mul] at htr
    have hpos : (0 : ℝ) < (j + 1 : ℝ) := by positivity
    have hle_r : ((2 * j + 1).choose j : ℝ) ≤ (compressionRank L : ℝ) := by
      apply le_of_mul_le_mul_left _ hpos
      simpa [Complex.mul_re, L] using htr
    exact_mod_cast hle_r
  exact hcr.trans (le_M_of_space L hmax)

/-- For every `c < 2`, there exists `r >= 1` with `M(r) / r > c` (Section 7). -/
theorem exists_M_ratio_gt {c : ℝ} (hc : c < 2) :
    ∃ r : ℕ, 1 ≤ r ∧ c < (M r : ℝ) / (r : ℝ) := by
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / (2 - c))
  let r := (2 * j).choose j
  have hr_pos : 1 ≤ r := Nat.choose_pos (by omega)
  have hr_rpos : (0 : ℝ) < r := by exact_mod_cast hr_pos
  have hDM := derksen_makam_exterior_lower j
  have hchoose_id : (j + 1) * (2 * j + 1).choose j = (2 * j + 1) * (2 * j).choose j := by
    have h1 := Nat.add_one_mul_choose_eq (2 * j) j
    have h2 : (2 * j + 1).choose (j + 1) = (2 * j + 1).choose j := by
      have := Nat.choose_symm (show j ≤ 2 * j + 1 by omega)
      rw [show 2 * j + 1 - j = j + 1 by omega] at this
      exact this
    rw [← h2]
    have h3 : (2 * j + 1) * (2 * j).choose j = (2 * j + 1).choose (j + 1) * (j + 1) := by
      simpa [Nat.succ_eq_add_one] using h1
    linarith
  have hratio : ((2 * j + 1).choose j : ℝ) / (r : ℝ) = 2 - 1 / ((j : ℝ) + 1) := by
    have hcast : ((j : ℝ) + 1) * ((2 * j + 1).choose j : ℝ) = (2 * (j : ℝ) + 1) * (r : ℝ) := by
      exact_mod_cast hchoose_id
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hr_rpos.ne', hj1]
    linarith
  have hle : ((2 * j + 1).choose j : ℝ) / (r : ℝ) ≤ (M r : ℝ) / (r : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hDM) hr_rpos.le
  have hgap : 1 / ((j : ℝ) + 1) < 2 - c := by
    have h1 : 1 / (2 - c) < (j : ℝ) + 1 := by linarith
    have h2 := (div_lt_iff₀ (show 0 < 2 - c by linarith)).mp h1
    exact (div_lt_iff₀ (show (0 : ℝ) < (j : ℝ) + 1 by positivity)).mpr (by linarith)
  refine ⟨r, hr_pos, ?_⟩
  linarith

end DerksenMakamExterior

section TransferThreshold

/-- Threshold rank `R(c) = min {r >= 1 | M(r) / r > c}` (Section 7). -/
def R_thresh (c : ℝ) : ℕ :=
  sInf {r : ℕ | 1 ≤ r ∧ c < (M r : ℝ) / (r : ℝ)}

theorem R_thresh_spec {c : ℝ} (hc : c < 2) :
    1 ≤ R_thresh c ∧ c < (M (R_thresh c) : ℝ) / (R_thresh c : ℝ) :=
  Nat.sInf_mem (s := {r : ℕ | 1 ≤ r ∧ c < (M r : ℝ) / (r : ℝ)}) (exists_M_ratio_gt hc)

theorem R_thresh_le {c : ℝ} {r : ℕ} (hr : 1 ≤ r) (hgt : c < (M r : ℝ) / (r : ℝ)) :
    R_thresh c ≤ r :=
  Nat.sInf_le ⟨hr, hgt⟩

theorem M_ratio_le_of_lt_R_thresh {c : ℝ} {r : ℕ} (hr : 1 ≤ r) (hlt : r < R_thresh c) :
    (M r : ℝ) / (r : ℝ) ≤ c := by
  by_contra! hgt
  exact hlt.not_ge (R_thresh_le hr hgt)

/-- Strengthened matrix-space transfer term `r / M(r) + lam * ceil(r / 2)` (Section 7). -/
def cTransferTerm (lam : ℝ) (r : ℕ) : ℝ :=
  (r : ℝ) / (M r : ℝ) + lam * (((r + 1) / 2 : ℕ) : ℝ)

/-- Strengthened matrix-space transfer price constant
`C^M_lam = inf_{r >= 1} (r / M(r) + lam * ceil(r / 2))` (Section 7). -/
def cTransferLam (lam : ℝ) : ℝ :=
  ⨅ r : {r : ℕ // 1 ≤ r}, cTransferTerm lam r.val

theorem cTransferTerm_ge_half {lam : ℝ} (hlam : 0 ≤ lam) {r : ℕ} (hr : 1 ≤ r) :
    1 / 2 ≤ cTransferTerm lam r := by
  unfold cTransferTerm
  have hM_pos : (0 : ℝ) < M r := by exact_mod_cast (show 1 ≤ M r by have := self_le_M r; omega)
  have hM_le : (M r : ℝ) ≤ 2 * (r : ℝ) := by
    exact_mod_cast (M_le_two_mul_sub_one hr).trans (by omega)
  have h1 : 1 / 2 ≤ (r : ℝ) / (M r : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hM_pos]; linarith
  have h2 : 0 ≤ lam * (((r + 1) / 2 : ℕ) : ℝ) := by positivity
  linarith

/-- Eq. (18) price-transfer key estimate (Section 7): for `0 < c' < 2` and
`lam = (2 - c') / (c' * R(c'))`, every `r >= 1` satisfies `1 / c' <= cTransferTerm lam r`,
so `(1 + lam * K) / C^M_lam <= c' + (2 - c') * K / R(c')`. -/
theorem eq18_transfer_price_bound {c' : ℝ} (hc'0 : 0 < c') (hc'2 : c' < 2) :
    let R := R_thresh c'
    let lam := (2 - c') / (c' * (R : ℝ))
    1 / c' ≤ cTransferLam lam ∧
      ∀ K : ℝ, 0 ≤ K → (1 + lam * K) / cTransferLam lam ≤ c' + (2 - c') * K / (R : ℝ) := by
  intro R lam
  have hR_pos : 1 ≤ R := (R_thresh_spec hc'2).1
  have hR_rpos : (0 : ℝ) < R := by exact_mod_cast hR_pos
  have hlam_pos : 0 < lam := div_pos (by linarith) (mul_pos hc'0 hR_rpos)
  have hterm_ge : ∀ r : {r : ℕ // 1 ≤ r}, 1 / c' ≤ cTransferTerm lam r.val := by
    rintro ⟨r, hr⟩
    have hr_rpos : (0 : ℝ) < r := by exact_mod_cast hr
    have hM_pos : (0 : ℝ) < M r := by exact_mod_cast (show 1 ≤ M r by have := self_le_M r; omega)
    by_cases hlt : r < R
    · have hratio := M_ratio_le_of_lt_R_thresh hr hlt
      have hinv : 1 / c' ≤ (r : ℝ) / (M r : ℝ) := by
        have h1 : (M r : ℝ) ≤ c' * (r : ℝ) := (div_le_iff₀ hr_rpos).mp hratio
        rw [div_le_div_iff₀ hc'0 hM_pos]; linarith
      have h2 : 0 ≤ lam * (((r + 1) / 2 : ℕ) : ℝ) := by positivity
      unfold cTransferTerm; linarith
    · push Not at hlt
      have hM_le : (M r : ℝ) ≤ 2 * (r : ℝ) := by
        exact_mod_cast (M_le_two_mul_sub_one hr).trans (by omega)
      have h1 : 1 / 2 ≤ (r : ℝ) / (M r : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hM_pos]; linarith
      have hceil : (R : ℝ) / 2 ≤ (((r + 1) / 2 : ℕ) : ℝ) := by
        have hnat : R ≤ 2 * ((r + 1) / 2) := by omega
        have hcast : (R : ℝ) ≤ 2 * (((r + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have h2 : lam * ((R : ℝ) / 2) ≤ lam * (((r + 1) / 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hceil hlam_pos.le
      have h3 : 1 / 2 + lam * ((R : ℝ) / 2) = 1 / c' := by
        dsimp only [lam]; field_simp [hc'0.ne', hR_rpos.ne']; ring
      unfold cTransferTerm; linarith
  have : Nonempty {r : ℕ // 1 ≤ r} := ⟨⟨1, le_rfl⟩⟩
  have hC_ge : 1 / c' ≤ cTransferLam lam :=
    le_ciInf hterm_ge
  have hC_pos : 0 < cTransferLam lam := lt_of_lt_of_le (div_pos one_pos hc'0) hC_ge
  refine ⟨hC_ge, fun K hK => ?_⟩
  have hnum_nn : 0 ≤ 1 + lam * K := by positivity
  calc (1 + lam * K) / cTransferLam lam
      ≤ (1 + lam * K) / (1 / c') :=
        div_le_div_of_nonneg_left hnum_nn (div_pos one_pos hc'0) hC_ge
    _ = c' + (2 - c') * K / (R : ℝ) := by
        dsimp only [lam]; field_simp [hc'0.ne', hR_rpos.ne']

/-- Quantitative Eq. (18) lower bound: if a limiting degree coefficient `K >= 0` satisfies the
matrix-space transfer envelope `c <= (1 + lam * K) / C^M_lam` at `lam = (2 - c') / (c' * R(c'))`,
then `((c - c') / (2 - c')) * R(c') <= K`. -/
theorem eq18_lower_bound {c c' K : ℝ} (hc'0 : 0 < c') (hc'2 : c' < 2) (hK : 0 ≤ K)
    (henv : c ≤ (1 + ((2 - c') / (c' * (R_thresh c' : ℝ))) * K) /
      cTransferLam ((2 - c') / (c' * (R_thresh c' : ℝ)))) :
    ((c - c') / (2 - c')) * (R_thresh c' : ℝ) ≤ K := by
  have hR_pos : (0 : ℝ) < (R_thresh c' : ℝ) := by exact_mod_cast (R_thresh_spec hc'2).1
  have hbd := (eq18_transfer_price_bound hc'0 hc'2).2 K hK
  have hle : c ≤ c' + (2 - c') * K / (R_thresh c' : ℝ) := henv.trans hbd
  have h1 : (c - c') * (R_thresh c' : ℝ) ≤ (2 - c') * K := by
    have := (le_div_iff₀ hR_pos).mp (show c - c' ≤ (2 - c') * K / (R_thresh c' : ℝ) by linarith)
    linarith
  have h2 : (c - c') / (2 - c') * (R_thresh c' : ℝ) = ((c - c') * (R_thresh c' : ℝ)) / (2 - c') := by
    ring
  rw [h2, div_le_iff₀ (show 0 < 2 - c' by linarith)]
  linarith

/-- Specialization of Eq. (18) at `c = 2 - delta`, `c' = 2 - 2 * delta` (`0 < delta < 1`):
`R(2 - 2 * delta) / 2 <= K`. -/
theorem eq18_endpoint_scaling {δ K : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hK : 0 ≤ K)
    (henv : 2 - δ ≤ (1 + ((2 - (2 - 2 * δ)) / ((2 - 2 * δ) * (R_thresh (2 - 2 * δ) : ℝ))) * K) /
      cTransferLam ((2 - (2 - 2 * δ)) / ((2 - 2 * δ) * (R_thresh (2 - 2 * δ) : ℝ)))) :
    (R_thresh (2 - 2 * δ) : ℝ) / 2 ≤ K := by
  have h := eq18_lower_bound (c := 2 - δ) (c' := 2 - 2 * δ) (by linarith) (by linarith) hK henv
  have heq : ((2 - δ - (2 - 2 * δ)) / (2 - (2 - 2 * δ))) * (R_thresh (2 - 2 * δ) : ℝ) =
      (R_thresh (2 - 2 * δ) : ℝ) / 2 := by
    field_simp [hδ0.ne']; ring
  linarith

end TransferThreshold

end SecantEndpoint
