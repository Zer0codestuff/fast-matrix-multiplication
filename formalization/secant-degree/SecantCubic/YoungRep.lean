import SecantCubic.YoungOrthogonal

/-!
# Irreducibility, Schur Orthogonality, Completeness, and Spectral Identities for `S_N`

Builds on `YoungOrthogonal` to prove the complete finite-dimensional representation theory
of `Perm (Fin N)` over `ℂ` needed in Sections 3-8, with zero external axioms:
- `yMatN`: reindexed unitary representation of `Perm (Fin N)` on `SYT μ.1` for `μ : YDiag N`
- Schur's lemma (`intertwiner_eq_zero`, `intertwiner_eq_smul_one`)
- Matrix-coefficient orthogonality (`yMatN_orthogonality`)
- Branching dimension identity `∑_{μ : YDiag N} |SYT μ|² = N!` via `DU - UD = I`
- Orthonormal completeness of matrix coefficients and matrix units `matrixUnit`
- Orthogonal central idempotents `centralIdem` summing to `1` on every complex `S_N`-module
- Height bound (Fact B): `centralIdem ≠ 0` on `(Fin N → Fin d) → ℂ` implies `height μ ≤ d`
- Reverse embedding (Fact C): `height μ ≤ d` implies `V^μ` embeds equivariantly into
  `(Fin N → Fin d) → ℂ`
- Exact star-square matrix identity `∑_t J_t² = (3 * contentSqSum μ - N.choose 2) • 1`
- Subset star-sum operator norm bound `‖∑_{r ∈ R} (r j)‖ ≤ max(height μ, width μ)`
-/

noncomputable section

namespace SecantCubic

open Finset Equiv Matrix YD CoxeterPerm YoungOrth
open scoped Classical ComplexConjugate

namespace YoungRep

/-! ## Reindexed representation for `μ : YDiag N` -/

/-- Reindex a permutation on `Fin N` to `Fin μ.1.cells.card` via `μ.2`. -/
def permCongr {N : ℕ} (μ : YDiag N) (σ : Perm (Fin N)) : Perm (Fin μ.1.cells.card) :=
  (finCongr μ.2).trans (σ.trans (finCongr μ.2.symm))

theorem permCongr_one {N : ℕ} (μ : YDiag N) : permCongr μ 1 = 1 := by
  apply Equiv.ext; intro k; simp [permCongr]

theorem permCongr_mul {N : ℕ} (μ : YDiag N) (σ τ : Perm (Fin N)) :
    permCongr μ (σ * τ) = permCongr μ σ * permCongr μ τ := by
  apply Equiv.ext; intro k; simp [permCongr, Perm.mul_apply]

theorem permCongr_inv {N : ℕ} (μ : YDiag N) (σ : Perm (Fin N)) :
    permCongr μ σ⁻¹ = (permCongr μ σ)⁻¹ := by
  apply Equiv.ext; intro k; simp [permCongr]

theorem permCongr_swap {N : ℕ} (μ : YDiag N) (a b : Fin N) :
    permCongr μ (Equiv.swap a b) = Equiv.swap (finCongr μ.2.symm a) (finCongr μ.2.symm b) := by
  apply Equiv.ext; intro k
  simp only [permCongr, Equiv.trans_apply]
  by_cases h1 : k = finCongr μ.2.symm a
  · rw [h1]; simp
  · by_cases h2 : k = finCongr μ.2.symm b
    · rw [h2]; simp
    · have ha : finCongr μ.2 k ≠ a := fun h => h1 (by rw [← h]; simp)
      have hb : finCongr μ.2 k ≠ b := fun h => h2 (by rw [← h]; simp)
      rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp

/-- Unitary matrix `yMatN μ σ` representing `σ : Perm (Fin N)` on `SYT μ.1`. -/
def yMatN {N : ℕ} (μ : YDiag N) (σ : Perm (Fin N)) : Matrix (SYT μ.1) (SYT μ.1) ℂ :=
  yMat μ.1 (permCongr μ σ)

theorem yMatN_one {N : ℕ} (μ : YDiag N) : yMatN μ 1 = 1 := by
  unfold yMatN; rw [permCongr_one, yMat_one]

theorem yMatN_mul {N : ℕ} (μ : YDiag N) (σ τ : Perm (Fin N)) :
    yMatN μ (σ * τ) = yMatN μ σ * yMatN μ τ := by
  unfold yMatN; rw [permCongr_mul, yMat_mul]

theorem yMatN_inv {N : ℕ} (μ : YDiag N) (σ : Perm (Fin N)) :
    yMatN μ σ⁻¹ = (yMatN μ σ)ᴴ := by
  unfold yMatN; rw [permCongr_inv, yMat_inv]

theorem yMatN_unitary_left {N : ℕ} (μ : YDiag N) (σ : Perm (Fin N)) :
    (yMatN μ σ)ᴴ * yMatN μ σ = 1 := by
  rw [← yMatN_inv, ← yMatN_mul, inv_mul_cancel, yMatN_one]

theorem yMatN_unitary_right {N : ℕ} (μ : YDiag N) (σ : Perm (Fin N)) :
    yMatN μ σ * (yMatN μ σ)ᴴ = 1 := by
  rw [← yMatN_inv, ← yMatN_mul, mul_inv_cancel, yMatN_one]

/-- Character `χ_μ(σ) = tr(yMatN μ σ)`. -/
def charN {N : ℕ} (μ : YDiag N) (σ : Perm (Fin N)) : ℂ :=
  (yMatN μ σ).trace

theorem charN_conj {N : ℕ} (μ : YDiag N) (σ : Perm (Fin N)) :
    conj (charN μ σ) = charN μ σ⁻¹ := by
  unfold charN
  rw [yMatN_inv, Matrix.trace_conjTranspose, RCLike.star_def]

theorem charN_conj_perm {N : ℕ} (μ : YDiag N) (τ σ : Perm (Fin N)) :
    charN μ (τ * σ * τ⁻¹) = charN μ σ := by
  unfold charN
  rw [yMatN_mul, yMatN_mul, Matrix.trace_mul_cycle, ← yMatN_mul, inv_mul_cancel, yMatN_one,
    Matrix.one_mul]

/-! ## Schur's Lemma and Matrix-Coefficient Orthogonality -/

/-- Any intertwiner between distinct irreducibles `μ ≠ ν` is zero. -/
theorem intertwiner_eq_zero {N : ℕ} {μ ν : YDiag N} (hne : μ ≠ ν)
    (A : Matrix (SYT μ.1) (SYT ν.1) ℂ)
    (hint : ∀ σ : Perm (Fin N), yMatN μ σ * A = A * yMatN ν σ) :
    A = 0 := by
  ext T U
  simp only [Matrix.zero_apply]
  have hjm : ∀ k : Fin N,
      (T.content (finCongr μ.2.symm k) : ℂ) * A T U =
      A T U * (U.content (finCongr ν.2.symm k) : ℂ) := by
    intro k
    have hsum : (∑ j : Fin k.val, yMatN μ (Equiv.swap ⟨j.val, by omega⟩ k)) * A =
        A * (∑ j : Fin k.val, yMatN ν (Equiv.swap ⟨j.val, by omega⟩ k)) := by
      rw [Matrix.sum_mul, Matrix.mul_sum]
      exact Finset.sum_congr rfl fun j _ => hint _
    have hL : (∑ j : Fin k.val, yMatN μ (Equiv.swap ⟨j.val, by omega⟩ k)) =
        jmMat μ.1 k.val (by rw [μ.2]; exact k.isLt) := by
      unfold yMatN jmMat
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [permCongr_swap]; rfl
    have hR : (∑ j : Fin k.val, yMatN ν (Equiv.swap ⟨j.val, by omega⟩ k)) =
        jmMat ν.1 k.val (by rw [ν.2]; exact k.isLt) := by
      unfold yMatN jmMat
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [permCongr_swap]; rfl
    rw [hL, hR, jmMat_eq_diagonal, jmMat_eq_diagonal] at hsum
    have hent := congrArg (fun M => M T U) hsum
    have hμk : (⟨k.val, by rw [μ.2]; exact k.isLt⟩ : Fin μ.1.cells.card) = finCongr μ.2.symm k :=
      Fin.ext rfl
    have hνk : (⟨k.val, by rw [ν.2]; exact k.isLt⟩ : Fin ν.1.cells.card) = finCongr ν.2.symm k :=
      Fin.ext rfl
    simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal, hμk, hνk] using hent
  by_contra hA0
  have hceq : ∀ k : Fin N, T.content (finCongr μ.2.symm k) = U.content (finCongr ν.2.symm k) := by
    intro k
    have hk := hjm k
    have hc : (T.content (finCongr μ.2.symm k) : ℂ) = (U.content (finCongr ν.2.symm k) : ℂ) := by
      apply mul_right_cancel₀ hA0
      rw [hk, mul_comm]
    exact Int.cast_injective hc
  exact hne (content_vector_injective T U hceq).1

/-- Any self-intertwiner of `yMatN μ` is a scalar multiple of the identity matrix. -/
theorem intertwiner_eq_smul_one {N : ℕ} (μ : YDiag N)
    (A : Matrix (SYT μ.1) (SYT μ.1) ℂ)
    (hint : ∀ σ : Perm (Fin N), yMatN μ σ * A = A * yMatN μ σ) :
    ∃ c : ℂ, A = c • (1 : Matrix (SYT μ.1) (SYT μ.1) ℂ) := by
  have hjm : ∀ k : Fin N, ∀ T U : SYT μ.1,
      (T.content (finCongr μ.2.symm k) : ℂ) * A T U =
      A T U * (U.content (finCongr μ.2.symm k) : ℂ) := by
    intro k T U
    have hsum : (∑ j : Fin k.val, yMatN μ (Equiv.swap ⟨j.val, by omega⟩ k)) * A =
        A * (∑ j : Fin k.val, yMatN μ (Equiv.swap ⟨j.val, by omega⟩ k)) := by
      rw [Matrix.sum_mul, Matrix.mul_sum]
      exact Finset.sum_congr rfl fun j _ => hint _
    have hL : (∑ j : Fin k.val, yMatN μ (Equiv.swap ⟨j.val, by omega⟩ k)) =
        jmMat μ.1 k.val (by rw [μ.2]; exact k.isLt) := by
      unfold yMatN jmMat
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [permCongr_swap]; rfl
    rw [hL, jmMat_eq_diagonal] at hsum
    have hent := congrArg (fun M => M T U) hsum
    have hμk : (⟨k.val, by rw [μ.2]; exact k.isLt⟩ : Fin μ.1.cells.card) = finCongr μ.2.symm k :=
      Fin.ext rfl
    simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal, hμk] using hent
  -- First, `A` is diagonal!
  have hdiag : ∀ T U : SYT μ.1, T ≠ U → A T U = 0 := by
    intro T U hTU
    by_contra hA0
    have hceq : ∀ k : Fin N, T.content (finCongr μ.2.symm k) = U.content (finCongr μ.2.symm k) := by
      intro k
      have hc : (T.content (finCongr μ.2.symm k) : ℂ) = (U.content (finCongr μ.2.symm k) : ℂ) := by
        apply mul_right_cancel₀ hA0
        rw [hjm k T U, mul_comm]
      exact Int.cast_injective hc
    have hpos := (content_vector_injective T U hceq).2
    apply hTU
    apply SYT.ext; apply Equiv.ext; intro k
    exact Subtype.ext (by simpa [SYT.pos] using hpos (finCongr μ.2 k))
  -- Second, `A T T = A (rowMajorSYT μ.1) (rowMajorSYT μ.1)` by bubble-sort induction on `lexInv T`!
  let c := A (rowMajorSYT μ.1) (rowMajorSYT μ.1)
  have hconst : ∀ T : SYT μ.1, A T T = c := by
    intro T
    induction hn : lexInv T using Nat.strong_induction_on generalizing T with
    | ind n ih =>
      by_cases hT : T = rowMajorSYT μ.1
      · subst hT; rfl
      · obtain ⟨i, hi, hge, hdec⟩ := exists_swap_dec_lexInv hT
        let S := T.swapAdj i hi hge
        have hS := ih (lexInv S) (by dsimp only [S]; omega) S rfl
        -- Commutation with `adjMat μ.1 i hi` at `(T, S)` gives `offAmp(d) * A S S = A T T * offAmp(d)`!
        have hadj : adjMat μ.1 i hi * A = A * adjMat μ.1 i hi := by
          have h1 := hint (adjSwap i (by rw [← μ.2]; exact hi))
          have h2 : yMatN μ (adjSwap i (by rw [← μ.2]; exact hi)) = adjMat μ.1 i hi := by
            unfold yMatN adjSwap
            rw [permCongr_swap]
            exact yMat_adjSwap μ.1 i hi
          rwa [h2] at h1
        have hent := congrArg (fun M => M T S) hadj
        rw [Matrix.mul_apply, Matrix.mul_apply] at hent
        rw [Finset.sum_eq_single S (fun V _ hVS => by rw [hdiag V S hVS, mul_zero])
            (fun hn => (hn (Finset.mem_univ S)).elim),
          Finset.sum_eq_single T (fun V _ hVT => by rw [hdiag T V (Ne.symm hVT), zero_mul])
            (fun hn => (hn (Finset.mem_univ T)).elim)] at hent
        rw [adjMat_apply_swap μ.1 i hi T hge] at hent
        have hoff : ((offAmp (T.axialDist i hi) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (offAmp_pos hge).ne'
        have heq : A T T = A S S := by
          apply mul_right_cancel₀ hoff
          rw [mul_comm _ (A S S)] at hent
          exact hent.symm
        exact heq.trans hS
  refine ⟨c, ?_⟩
  ext T U
  by_cases hTU : T = U
  · subst hTU; simp [hconst T]
  · simp [hTU, hdiag T U hTU]

/-- Exact Schur orthogonality of matrix coefficients across all diagrams `μ, ν : YDiag N`. -/
theorem yMatN_orthogonality {N : ℕ} (μ ν : YDiag N)
    (T₁ T₂ : SYT μ.1) (U₁ U₂ : SYT ν.1) :
    ∑ σ : Perm (Fin N), yMatN μ σ T₁ T₂ * conj (yMatN ν σ U₁ U₂) =
      if h : μ = ν then
        if T₁ = h ▸ U₁ ∧ T₂ = h ▸ U₂ then
          ((N.factorial : ℂ) / (Fintype.card (SYT μ.1) : ℂ))
        else 0
      else 0 := by
  let X : Matrix (SYT μ.1) (SYT ν.1) ℂ := Matrix.single T₂ U₂ (1 : ℂ)
  let A : Matrix (SYT μ.1) (SYT ν.1) ℂ :=
    ∑ σ : Perm (Fin N), yMatN μ σ * X * (yMatN ν σ)ᴴ
  have hA_ent : A T₁ U₁ = ∑ σ : Perm (Fin N), yMatN μ σ T₁ T₂ * conj (yMatN ν σ U₁ U₂) := by
    unfold A
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Matrix.mul_apply]
    have hmul : ∀ V : SYT ν.1, (yMatN μ σ * X) T₁ V = if V = U₂ then yMatN μ σ T₁ T₂ else 0 := by
      intro V
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single T₂]
      · by_cases hV : V = U₂
        · subst hV; simp [X]
        · simp [X, hV, Ne.symm hV]
      · intro W _ hW; simp [X, Ne.symm hW]
      · intro hn; exact (hn (Finset.mem_univ _)).elim
    simp_rw [hmul]
    rw [Finset.sum_eq_single U₂ (fun V _ hV => by simp [hV]) (fun hn => (hn (Finset.mem_univ _)).elim)]
    simp [Matrix.conjTranspose_apply, RCLike.star_def]
  have hint : ∀ τ : Perm (Fin N), yMatN μ τ * A = A * yMatN ν τ := by
    intro τ
    unfold A
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft τ)
      (fun σ => yMatN μ τ * (yMatN μ σ * X * (yMatN ν σ)ᴴ))
      (fun σ => yMatN μ σ * X * (yMatN ν σ)ᴴ * yMatN ν τ) fun σ => ?_
    change yMatN μ τ * (yMatN μ σ * X * (yMatN ν σ)ᴴ) =
      yMatN μ (τ * σ) * X * (yMatN ν (τ * σ))ᴴ * yMatN ν τ
    rw [yMatN_mul μ τ σ, yMatN_mul ν τ σ, Matrix.conjTranspose_mul]
    calc
      yMatN μ τ * (yMatN μ σ * X * (yMatN ν σ)ᴴ)
          = yMatN μ τ * (yMatN μ σ * X * ((yMatN ν σ)ᴴ * ((yMatN ν τ)ᴴ * yMatN ν τ))) := by
            rw [yMatN_unitary_left ν τ, Matrix.mul_one]
      _ = yMatN μ τ * yMatN μ σ * X * ((yMatN ν σ)ᴴ * (yMatN ν τ)ᴴ) * yMatN ν τ := by
            rw [Matrix.mul_assoc (yMatN μ τ), Matrix.mul_assoc (yMatN μ τ),
              Matrix.mul_assoc (yMatN μ τ), Matrix.mul_assoc (yMatN μ σ * X),
              Matrix.mul_assoc (yMatN ν σ)ᴴ]
  rw [← hA_ent]
  by_cases hμν : μ = ν
  · subst hμν
    rw [dif_pos rfl]
    obtain ⟨c, hc⟩ := intertwiner_eq_smul_one μ A hint
    have htr : A.trace = (N.factorial : ℂ) * (if T₂ = U₂ then 1 else 0) := by
      unfold A
      rw [Matrix.trace_sum]
      have hterm : ∀ σ : Perm (Fin N), (yMatN μ σ * X * (yMatN μ σ)ᴴ).trace =
          if T₂ = U₂ then 1 else 0 := by
        intro σ
        rw [Matrix.trace_mul_cycle, yMatN_unitary_left, Matrix.one_mul, Matrix.trace]
        rw [Finset.sum_eq_single T₂]
        · simp [X, Matrix.single_apply, eq_comm]
        · intro W _ hW; simp [X, Ne.symm hW]
        · intro hn; exact (hn (Finset.mem_univ _)).elim
      rw [Finset.sum_congr rfl fun σ _ => hterm σ, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    have htr2 : A.trace = c * (Fintype.card (SYT μ.1) : ℂ) := by
      rw [hc, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_comm]
    have hcard_ne : (Fintype.card (SYT μ.1) : ℂ) ≠ 0 := by
      refine Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨rowMajorSYT μ.1⟩).ne'
    have hc_val : c = if T₂ = U₂ then (N.factorial : ℂ) / (Fintype.card (SYT μ.1) : ℂ) else 0 := by
      by_cases h2 : T₂ = U₂
      · rw [if_pos h2] at htr ⊢
        rw [mul_one] at htr
        exact eq_div_of_mul_eq hcard_ne (htr2.symm.trans htr)
      · rw [if_neg h2] at htr ⊢
        rw [mul_zero] at htr
        exact (mul_eq_zero.mp (htr2.symm.trans htr)).resolve_right hcard_ne
    rw [hc, Matrix.smul_apply, smul_eq_mul, hc_val]
    by_cases h1 : T₁ = U₁ <;> by_cases h2 : T₂ = U₂ <;> simp [h1, h2, Matrix.one_apply]
  · rw [dif_neg hμν, intertwiner_eq_zero hμν A hint, Matrix.zero_apply]

/-! ## Branching identity `∑_{μ : YDiag N} |SYT μ|^2 = N!` via `DU - UD = I` -/

/-- The last box `T.pos (Fin.last N)` of a tableau of size `N + 1` is a removable corner. -/
theorem last_isRemovable {N : ℕ} {γ : YDiag (N + 1)} (T : SYT γ.1) :
    IsRemovable γ.1 (T.pos (finCongr γ.2.symm (Fin.last N))) := by
  let lastK := finCongr γ.2.symm (Fin.last N)
  refine ⟨T.pos_mem lastK, ?_, ?_⟩
  · intro hdown
    let j := T.toEquiv.symm ⟨((T.pos lastK).1 + 1, (T.pos lastK).2), (YoungDiagram.mem_cells _).mpr hdown⟩
    have hj : T.pos j = ((T.pos lastK).1 + 1, (T.pos lastK).2) := by dsimp only [j, SYT.pos]; simp
    have hlt : lastK < j := T.pos_col_mono (by rw [hj]) (by rw [hj]; dsimp; omega)
    have h1 := Fin.lt_def.mp hlt
    have h2 : lastK.val = N := by simp [lastK]
    have h3 : j.val < N + 1 := by have hjlt := j.isLt; have hγ := γ.2; omega
    omega
  · intro hright
    let j := T.toEquiv.symm ⟨((T.pos lastK).1, (T.pos lastK).2 + 1), (YoungDiagram.mem_cells _).mpr hright⟩
    have hj : T.pos j = ((T.pos lastK).1, (T.pos lastK).2 + 1) := by dsimp only [j, SYT.pos]; simp
    have hlt : lastK < j := T.pos_row_mono (by rw [hj]) (by rw [hj]; dsimp; omega)
    have h1 := Fin.lt_def.mp hlt
    have h2 : lastK.val = N := by simp [lastK]
    have h3 : j.val < N + 1 := by have hjlt := j.isLt; have hγ := γ.2; omega
    omega

private def branchingToPair {N : ℕ} (γ : YDiag (N + 1)) (T : SYT γ.1) :
    Σ μ : { μ : YDiag N // Covers μ.1 γ.1 }, SYT μ.1.1 :=
  let x := T.pos (finCongr γ.2.symm (Fin.last N))
  let hx := last_isRemovable T
  let μ0 := remCell γ.1 x hx
  have hcard : μ0.cells.card = N := by
    have hrc : μ0.cells.card + 1 = γ.1.cells.card := remCell_card hx
    have hγ := γ.2; omega
  let μ : YDiag N := ⟨μ0, hcard⟩
  have hcov : Covers μ.1 γ.1 := ⟨remCell_le hx, by rw [γ.2, hcard]⟩
  let emb : Fin μ.1.cells.card → ↥μ.1.cells := fun k =>
    ⟨T.pos ⟨k.val, by have hk := k.isLt; have hγ := γ.2; omega⟩, by
      change T.pos _ ∈ γ.1.cells.erase x
      refine Finset.mem_erase.mpr ⟨?_, (YoungDiagram.mem_cells _).mpr (T.pos_mem _)⟩
      intro heq
      have := congrArg Fin.val (T.pos_injective heq)
      have hlt := k.isLt
      simp only [finCongr_apply, Fin.val_cast, Fin.val_last] at this
      omega⟩
  have hbij : Function.Bijective emb :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro a b hab
      have hsub : (emb a).1 = (emb b).1 := congrArg Subtype.val hab
      exact Fin.ext (by simpa using congrArg Fin.val (T.pos_injective hsub)), by simp⟩
  ⟨⟨μ, hcov⟩,
    { toEquiv := Equiv.ofBijective emb hbij
      row_mono := fun {a b} hr hc => by
        have ha' : a.val < γ.1.cells.card := by have := a.isLt; have := hcard; have := γ.2; change a.val < μ0.cells.card at *; omega
        have hb' : b.val < γ.1.cells.card := by have := b.isLt; have := hcard; have := γ.2; change b.val < μ0.cells.card at *; omega
        have hr' : (T.pos ⟨a.val, ha'⟩).1 = (T.pos ⟨b.val, hb'⟩).1 := hr
        have hc' : (T.pos ⟨a.val, ha'⟩).2 < (T.pos ⟨b.val, hb'⟩).2 := hc
        exact Fin.lt_def.mpr (Fin.lt_def.mp (T.pos_row_mono hr' hc'))
      col_mono := fun {a b} hc hr => by
        have ha' : a.val < γ.1.cells.card := by have := a.isLt; have := hcard; have := γ.2; change a.val < μ0.cells.card at *; omega
        have hb' : b.val < γ.1.cells.card := by have := b.isLt; have := hcard; have := γ.2; change b.val < μ0.cells.card at *; omega
        have hc' : (T.pos ⟨a.val, ha'⟩).2 = (T.pos ⟨b.val, hb'⟩).2 := hc
        have hr' : (T.pos ⟨a.val, ha'⟩).1 < (T.pos ⟨b.val, hb'⟩).1 := hr
        exact Fin.lt_def.mpr (Fin.lt_def.mp (T.pos_col_mono hc' hr')) }⟩

private def branchingFromPair {N : ℕ} (γ : YDiag (N + 1))
    (p : Σ μ : { μ : YDiag N // Covers μ.1 γ.1 }, SYT μ.1.1) : SYT γ.1 :=
  let μ := p.1.1
  let hcov := p.1.2
  let S := p.2
  let x : ℕ × ℕ := (covers_iff_exists_removable.mp hcov).choose
  have hx : IsRemovable γ.1 x ∧ μ.1 = remCell γ.1 x (covers_iff_exists_removable.mp hcov).choose_spec.choose := by
    obtain ⟨hx1, hx2⟩ := (covers_iff_exists_removable.mp hcov).choose_spec
    exact ⟨hx1, hx2⟩
  let emb : Fin γ.1.cells.card → ↥γ.1.cells := fun k =>
    if hk : k.val < N then
      ⟨S.pos ⟨k.val, by rw [μ.2]; exact hk⟩,
        (YoungDiagram.mem_cells _).mpr (hcov.1 (S.pos_mem _))⟩
    else
      ⟨x, (YoungDiagram.mem_cells _).mpr hx.1.1⟩
  have hinj : Function.Injective emb := by
    intro a b hab
    have hsub := congrArg Subtype.val hab
    by_cases ha : a.val < N <;> by_cases hb : b.val < N
    · simp only [emb, dite_eq_left ha, dite_eq_left hb] at hsub
      have := congrArg Fin.val (S.pos_injective hsub)
      exact Fin.ext (by simpa using this)
    · simp only [emb, dite_eq_left ha, dite_eq_right hb] at hsub
      have hmem : x ∈ μ.1 := hsub ▸ S.pos_mem _
      rw [hx.2] at hmem
      exact absurd ((YoungDiagram.mem_cells _).mpr hmem) (Finset.notMem_erase x γ.1.cells)
    · simp only [emb, dite_eq_right ha, dite_eq_left hb] at hsub
      have hmem : x ∈ μ.1 := hsub.symm ▸ S.pos_mem _
      rw [hx.2] at hmem
      exact absurd ((YoungDiagram.mem_cells _).mpr hmem) (Finset.notMem_erase x γ.1.cells)
    · have h1 := a.isLt; have h2 := b.isLt; have hγ := γ.2
      exact Fin.ext (by omega)
  have hbij : Function.Bijective emb :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩
  { toEquiv := Equiv.ofBijective emb hbij
    row_mono := by
      intro a b hr hc
      by_cases ha : a.val < N <;> by_cases hb : b.val < N
      · simp only [Equiv.ofBijective_apply, emb, dite_eq_left ha, dite_eq_left hb] at hr hc
        exact Fin.lt_def.mpr (Fin.lt_def.mp (S.pos_row_mono hr hc))
      · exact Fin.lt_def.mpr (by omega)
      · simp only [Equiv.ofBijective_apply, emb, dite_eq_right ha, dite_eq_left hb] at hr hc
        exfalso
        have hmem : S.pos ⟨b.val, by rw [μ.2]; exact hb⟩ ∈ γ.1 := hcov.1 (S.pos_mem _)
        have hr' : x.1 = (S.pos ⟨b.val, by rw [μ.2]; exact hb⟩).1 := hr
        have hc' : x.2 < (S.pos ⟨b.val, by rw [μ.2]; exact hb⟩).2 := hc
        exact hx.1.2.2 (γ.1.up_left_mem (le_of_eq hr') (Nat.succ_le_of_lt hc') hmem)
      · simp only [Equiv.ofBijective_apply, emb, dite_eq_right ha, dite_eq_right hb] at hc
        exact absurd hc (lt_irrefl _)
    col_mono := by
      intro a b hc hr
      by_cases ha : a.val < N <;> by_cases hb : b.val < N
      · simp only [Equiv.ofBijective_apply, emb, dite_eq_left ha, dite_eq_left hb] at hr hc
        exact Fin.lt_def.mpr (Fin.lt_def.mp (S.pos_col_mono hc hr))
      · exact Fin.lt_def.mpr (by omega)
      · simp only [Equiv.ofBijective_apply, emb, dite_eq_right ha, dite_eq_left hb] at hr hc
        exfalso
        have hmem : S.pos ⟨b.val, by rw [μ.2]; exact hb⟩ ∈ γ.1 := hcov.1 (S.pos_mem _)
        have hc' : x.2 = (S.pos ⟨b.val, by rw [μ.2]; exact hb⟩).2 := hc
        have hr' : x.1 < (S.pos ⟨b.val, by rw [μ.2]; exact hb⟩).1 := hr
        exact hx.1.2.1 (γ.1.up_left_mem (Nat.succ_le_of_lt hr') (le_of_eq hc') hmem)
      · simp only [Equiv.ofBijective_apply, emb, dite_eq_right ha, dite_eq_right hb] at hr
        exact absurd hr (lt_irrefl _) }

private theorem branchingToPair_pos {N : ℕ} (γ : YDiag (N + 1)) (T : SYT γ.1)
    (k : ℕ) (hk1 : k < (branchingToPair γ T).1.1.1.cells.card) (hk2 : k < γ.1.cells.card) :
    (branchingToPair γ T).2.pos ⟨k, hk1⟩ = T.pos ⟨k, hk2⟩ := rfl

private theorem branchingFromPair_pos_lt {N : ℕ} (γ : YDiag (N + 1))
    (p : Σ μ : { μ : YDiag N // Covers μ.1 γ.1 }, SYT μ.1.1)
    (k : Fin γ.1.cells.card) (hk : k.val < N) :
    (branchingFromPair γ p).pos k = p.2.pos ⟨k.val, by rw [p.1.1.2]; exact hk⟩ := by
  change (if hk' : k.val < N then
    (⟨p.2.pos ⟨k.val, by rw [p.1.1.2]; exact hk'⟩,
      (YoungDiagram.mem_cells _).mpr (p.1.2.1 (p.2.pos_mem _))⟩ : ↥γ.1.cells)
    else _).1 = _
  rw [dite_eq_left hk]

private theorem branchingFromPair_pos_last {N : ℕ} (γ : YDiag (N + 1))
    (p : Σ μ : { μ : YDiag N // Covers μ.1 γ.1 }, SYT μ.1.1) :
    (branchingFromPair γ p).pos (finCongr γ.2.symm (Fin.last N)) =
      (covers_iff_exists_removable.mp p.1.2).choose := by
  have hnot : ¬ (finCongr γ.2.symm (Fin.last N)).val < N := by simp
  change (if hk' : (finCongr γ.2.symm (Fin.last N)).val < N then _
    else (⟨(covers_iff_exists_removable.mp p.1.2).choose,
      (YoungDiagram.mem_cells _).mpr (covers_iff_exists_removable.mp p.1.2).choose_spec.choose.1⟩ :
      ↥γ.1.cells)).1 = _
  rw [dite_eq_right hnot]

/-- Branching cardinality identity: `|SYT γ| = ∑_{μ ⋖ γ} |SYT μ|`. -/
theorem card_SYT_branching {N : ℕ} (γ : YDiag (N + 1)) :
    Fintype.card (SYT γ.1) =
      ∑ μ : YDiag N with Covers μ.1 γ.1, Fintype.card (SYT μ.1) := by
  have hleft : Function.LeftInverse (branchingFromPair γ) (branchingToPair γ) := by
    intro T
    apply SYT.ext; apply Equiv.ext; intro k
    have hcardγ := γ.2
    by_cases hk : k.val < N
    · apply Subtype.ext
      change (branchingFromPair γ (branchingToPair γ T)).pos k = T.pos k
      rw [branchingFromPair_pos_lt γ _ k hk]
      exact branchingToPair_pos γ T k.val _ k.isLt
    · have hkN : k = finCongr γ.2.symm (Fin.last N) := Fin.ext (by
        have := k.isLt; simp; omega)
      subst hkN
      have hspec := (covers_iff_exists_removable.mp (branchingToPair γ T).1.2).choose_spec
      let y := (covers_iff_exists_removable.mp (branchingToPair γ T).1.2).choose
      have heq_rem : remCell γ.1 (T.pos (finCongr γ.2.symm (Fin.last N))) (last_isRemovable T) =
          remCell γ.1 y hspec.choose := hspec.choose_spec
      have hy_eq : y = T.pos (finCongr γ.2.symm (Fin.last N)) := by
        by_contra hne
        have h1 : y ∈ (remCell γ.1 (T.pos (finCongr γ.2.symm (Fin.last N))) (last_isRemovable T)).cells :=
          Finset.mem_erase.mpr ⟨hne, (YoungDiagram.mem_cells _).mpr hspec.choose.1⟩
        rw [heq_rem] at h1
        exact Finset.notMem_erase y γ.1.cells h1
      apply Subtype.ext
      change (branchingFromPair γ (branchingToPair γ T)).pos (finCongr γ.2.symm (Fin.last N)) =
        T.pos (finCongr γ.2.symm (Fin.last N))
      rw [branchingFromPair_pos_last]
      exact hy_eq
  have hright : Function.RightInverse (branchingFromPair γ) (branchingToPair γ) := by
    rintro ⟨⟨μ, hcov⟩, S⟩
    have hspec := (covers_iff_exists_removable.mp hcov).choose_spec
    let y := (covers_iff_exists_removable.mp hcov).choose
    have hμ_eq : μ.1 = remCell γ.1 y hspec.choose := hspec.choose_spec
    have hlast : (branchingFromPair γ ⟨⟨μ, hcov⟩, S⟩).pos (finCongr γ.2.symm (Fin.last N)) = y :=
      branchingFromPair_pos_last γ ⟨⟨μ, hcov⟩, S⟩
    have hfst : (branchingToPair γ (branchingFromPair γ ⟨⟨μ, hcov⟩, S⟩)).1 = ⟨μ, hcov⟩ := by
      apply Subtype.ext; apply Subtype.ext
      change remCell γ.1 ((branchingFromPair γ ⟨⟨μ, hcov⟩, S⟩).pos (finCongr γ.2.symm (Fin.last N)))
        (last_isRemovable _) = μ.1
      rw [hμ_eq]
      exact YoungDiagram.ext (by
        ext c
        simp only [remCell, YoungDiagram.mem_mk, Set.mem_diff, Set.mem_singleton_iff]
        rw [hlast])
    refine Sigma.ext hfst ?_
    have heq_type : ∀ (a b : { μ : YDiag N // Covers μ.1 γ.1 }) (h : a = b)
        (S₁ : SYT a.1.1) (S₂ : SYT b.1.1),
        (∀ (k : ℕ) (hk1 : k < a.1.1.cells.card) (hk2 : k < b.1.1.cells.card),
          S₁.pos ⟨k, hk1⟩ = S₂.pos ⟨k, hk2⟩) → HEq S₁ S₂ := by
      intro a b h S₁ S₂ hpos
      subst h
      apply heq_of_eq
      apply SYT.ext; apply Equiv.ext; intro k
      exact Subtype.ext (hpos k.val k.isLt k.isLt)
    refine heq_type _ _ hfst _ _ fun k hk1 hk2 => ?_
    have hkN : k < N := by rw [← μ.2]; exact hk2
    have hkγ : k < γ.1.cells.card := by rw [γ.2]; omega
    rw [branchingToPair_pos γ _ k hk1 hkγ, branchingFromPair_pos_lt γ ⟨⟨μ, hcov⟩, S⟩ ⟨k, hkγ⟩ hkN]
  let e : SYT γ.1 ≃ Σ μ : { μ : YDiag N // Covers μ.1 γ.1 }, SYT μ.1.1 :=
    ⟨branchingToPair γ, branchingFromPair γ, hleft, hright⟩
  calc
    Fintype.card (SYT γ.1)
        = Fintype.card (Σ μ : { μ : YDiag N // Covers μ.1 γ.1 }, SYT μ.1.1) :=
          Fintype.card_congr e
    _ = ∑ μ : { μ : YDiag N // Covers μ.1 γ.1 }, Fintype.card (SYT μ.1.1) :=
          Fintype.card_sigma
    _ = ∑ μ : YDiag N with Covers μ.1 γ.1, Fintype.card (SYT μ.1) :=
          (Finset.sum_subtype (Finset.univ.filter fun μ : YDiag N => Covers μ.1 γ.1)
            (fun μ => by simp) (fun μ => Fintype.card (SYT μ.1))).symm

/-- Exact Robinson-Schensted-Frobenius dimension identity:
`∑_{μ : YDiag N} (Fintype.card (SYT μ.1))^2 = N.factorial`. -/
theorem sum_card_SYT_sq (N : ℕ) :
    ∑ μ : YDiag N, (Fintype.card (SYT μ.1)) ^ 2 = N.factorial := by
  -- Prove simultaneously: `∀ μ : YDiag N, ∑_{γ ⋗ μ} f(γ) = (N + 1) * f(μ)`.
  have hD : ∀ (n : ℕ) (μ : YDiag n),
      ∑ γ : YDiag (n + 1) with Covers μ.1 γ.1, Fintype.card (SYT γ.1) =
        (n + 1) * Fintype.card (SYT μ.1) := by
    intro n
    induction n with
    | zero =>
      intro μ
      have hμ0 : μ.1 = ⊥ := YoungDiagram.ext (Finset.card_eq_zero.mp μ.2)
      have hcardμ : Fintype.card (SYT μ.1) = 1 := by
        have : Unique (SYT μ.1) :=
          ⟨⟨rowMajorSYT μ.1⟩, fun T => by apply SYT.ext; apply Equiv.ext; intro k; exact Fin.elim0 (finCongr μ.2 k)⟩
        exact Fintype.card_unique
      have h00_add : IsAddable ⊥ (0, 0) := ⟨YoungDiagram.notMem_bot _, Or.inl rfl, Or.inl rfl⟩
      let γ0 : YDiag 1 := ⟨addCell ⊥ (0, 0) h00_add, by rw [addCell_card h00_add]; rfl⟩
      have huniq : ∀ γ : YDiag 1, γ = γ0 := by
        intro γ
        apply Subtype.ext; apply YoungDiagram.ext
        have h00 : (0, 0) ∈ γ.1.cells := by
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [γ.2]; omega)
          exact (YoungDiagram.mem_cells _).mpr
            (γ.1.up_left_mem (Nat.zero_le _) (Nat.zero_le _) ((YoungDiagram.mem_cells _).mp hx))
        exact Finset.eq_of_subset_of_card_le
          (Finset.singleton_subset_iff.mpr h00) (by simp [γ.2]) |>.symm.trans (by simp [γ0, addCell])
      have hcardγ : Fintype.card (SYT γ0.1) = 1 := by
        have : Unique (SYT γ0.1) :=
          ⟨⟨rowMajorSYT γ0.1⟩, fun T => by
            apply SYT.ext; apply Equiv.ext; intro k
            have hk0 : k = ⟨0, by rw [γ0.2]; omega⟩ := Fin.ext (by have hklt := k.isLt; have hγ0 := γ0.2; omega)
            rw [hk0]
            have h1 := T.pos_zero (by rw [γ0.2]; omega)
            have h2 := (rowMajorSYT γ0.1).pos_zero (by rw [γ0.2]; omega)
            exact Subtype.ext (h1.trans h2.symm)⟩
        exact Fintype.card_unique
      have hcov0 : Covers μ.1 γ0.1 := ⟨by rw [hμ0]; exact bot_le, by rw [γ0.2, μ.2]⟩
      rw [Finset.sum_eq_single γ0]
      · rw [hcardγ, hcardμ]
      · intro γ _ hne; exact (hne (huniq γ)).elim
      · intro hn; exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov0⟩)).elim
    | succ n ih =>
      intro μ
      -- Expand `f(γ) = ∑_{ν ⋖ γ} f(ν)` inside `∑_{γ ⋗ μ} f(γ)`:
      have hexp : ∑ γ : YDiag (n + 2) with Covers μ.1 γ.1, Fintype.card (SYT γ.1) =
          ∑ γ : YDiag (n + 2) with Covers μ.1 γ.1,
            ∑ ν : YDiag (n + 1) with Covers ν.1 γ.1, Fintype.card (SYT ν.1) :=
        Finset.sum_congr rfl fun γ _ => card_SYT_branching γ
      rw [hexp]
      -- Split each inner sum into `ν = μ` and `ν ≠ μ`!
      have hsplit : ∀ γ : YDiag (n + 2), Covers μ.1 γ.1 →
          (∑ ν : YDiag (n + 1) with Covers ν.1 γ.1, Fintype.card (SYT ν.1)) =
          Fintype.card (SYT μ.1) +
          ∑ ν : YDiag (n + 1) with Covers ν.1 γ.1 ∧ ν ≠ μ, Fintype.card (SYT ν.1) := by
        intro γ hγ
        rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ μ, hγ⟩)]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ν; simp [and_comm]
      rw [Finset.sum_congr rfl fun γ hγ => hsplit γ (Finset.mem_filter.mp hγ).2,
        Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      -- Count `{γ : YDiag (n + 2) | Covers μ.1 γ.1} = (addableCorners μ.1).card`!
      have hadd_card : (Finset.univ.filter fun γ : YDiag (n + 2) => Covers μ.1 γ.1).card =
          (addableCorners μ.1).card := by
        refine Finset.card_bij (fun γ hγ => (covers_iff_exists_addable.mp (Finset.mem_filter.mp hγ).2).choose) ?_ ?_ ?_
        · intro γ hγ
          exact mem_addableCorners.mpr
            (covers_iff_exists_addable.mp (Finset.mem_filter.mp hγ).2).choose_spec.choose
        · intro γ₁ hγ₁ γ₂ hγ₂ heq
          have h1 := (covers_iff_exists_addable.mp (Finset.mem_filter.mp hγ₁).2).choose_spec
          have h2 := (covers_iff_exists_addable.mp (Finset.mem_filter.mp hγ₂).2).choose_spec
          apply Subtype.ext
          rw [h1.choose_spec, h2.choose_spec]
          refine YoungDiagram.ext ?_
          ext c
          change c ∈ insert _ μ.1.cells ↔ c ∈ insert _ μ.1.cells
          rw [heq]
        · intro x hx
          have hax : IsAddable μ.1 x := mem_addableCorners.mp hx
          let γ : YDiag (n + 2) := ⟨addCell μ.1 x hax, by rw [addCell_card hax, μ.2]⟩
          have hcov : Covers μ.1 γ.1 := ⟨le_addCell hax, by rw [γ.2, μ.2]⟩
          refine ⟨γ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov⟩, ?_⟩
          have hsp := (covers_iff_exists_addable.mp hcov).choose_spec
          let y := (covers_iff_exists_addable.mp hcov).choose
          have heq : addCell μ.1 x hax = addCell μ.1 y hsp.choose := hsp.choose_spec
          by_contra hne
          have hmem : y ∈ (addCell μ.1 x hax).cells := by
            rw [heq]; exact Finset.mem_insert_self y _
          rcases Finset.mem_insert.mp hmem with hyx | hmem'
          · exact hne hyx
          · exact hsp.choose.1 ((YoungDiagram.mem_cells _).mp hmem')
      -- Count `{ρ : YDiag n | Covers ρ.1 μ.1} = (removableCorners μ.1).card`!
      have hrem_card : (Finset.univ.filter fun ρ : YDiag n => Covers ρ.1 μ.1).card =
          (removableCorners μ.1).card := by
        refine Finset.card_bij (fun ρ hρ => (covers_iff_exists_removable.mp (Finset.mem_filter.mp hρ).2).choose) ?_ ?_ ?_
        · intro ρ hρ
          exact mem_removableCorners.mpr
            (covers_iff_exists_removable.mp (Finset.mem_filter.mp hρ).2).choose_spec.choose
        · intro ρ₁ hρ₁ ρ₂ hρ₂ heq
          have h1 := (covers_iff_exists_removable.mp (Finset.mem_filter.mp hρ₁).2).choose_spec
          have h2 := (covers_iff_exists_removable.mp (Finset.mem_filter.mp hρ₂).2).choose_spec
          apply Subtype.ext
          rw [h1.choose_spec, h2.choose_spec]
          refine YoungDiagram.ext ?_
          ext c
          change c ∈ μ.1.cells.erase _ ↔ c ∈ μ.1.cells.erase _
          rw [heq]
        · intro x hx
          have hrx : IsRemovable μ.1 x := mem_removableCorners.mp hx
          let ρ : YDiag n := ⟨remCell μ.1 x hrx, by have := remCell_card hrx; rw [μ.2] at this; omega⟩
          have hcov : Covers ρ.1 μ.1 := ⟨remCell_le hrx, by rw [μ.2, ρ.2]⟩
          refine ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov⟩, ?_⟩
          have hsp := (covers_iff_exists_removable.mp hcov).choose_spec
          let y := (covers_iff_exists_removable.mp hcov).choose
          have heq : remCell μ.1 x hrx = remCell μ.1 y hsp.choose := hsp.choose_spec
          by_contra hne
          have hmem : y ∈ (remCell μ.1 x hrx).cells :=
            Finset.mem_erase.mpr ⟨hne, (YoungDiagram.mem_cells _).mpr hsp.choose.1⟩
          rw [heq] at hmem
          exact Finset.notMem_erase y μ.1.cells hmem
      -- By the diamond lemma, the double sum over `(γ ⋗ μ, ν ⋖ γ, ν ≠ μ)` equals
      -- the double sum over `(ρ ⋖ μ, ν ⋗ ρ, ν ≠ μ)`!
      have hdiam :
          (∑ γ : YDiag (n + 2) with Covers μ.1 γ.1,
            ∑ ν : YDiag (n + 1) with Covers ν.1 γ.1 ∧ ν ≠ μ, Fintype.card (SYT ν.1)) =
          (∑ ρ : YDiag n with Covers ρ.1 μ.1,
            ∑ ν : YDiag (n + 1) with Covers ρ.1 ν.1 ∧ ν ≠ μ, Fintype.card (SYT ν.1)) := by
        -- Swap sums on both sides so both sum over `ν ≠ μ` of `f(ν)` times (# common covers)!
        have hL : (∑ γ : YDiag (n + 2) with Covers μ.1 γ.1,
            ∑ ν : YDiag (n + 1) with Covers ν.1 γ.1 ∧ ν ≠ μ, Fintype.card (SYT ν.1)) =
            ∑ ν : YDiag (n + 1) with ν ≠ μ,
              (Finset.univ.filter fun γ : YDiag (n + 2) => Covers μ.1 γ.1 ∧ Covers ν.1 γ.1).card *
                Fintype.card (SYT ν.1) := by
          simp_rw [Finset.sum_filter]
          have hpush : ∀ γ : YDiag (n + 2),
              (if Covers μ.1 γ.1 then ∑ ν : YDiag (n + 1), if Covers ν.1 γ.1 ∧ ν ≠ μ then Fintype.card (SYT ν.1) else 0 else 0) =
              ∑ ν : YDiag (n + 1), if Covers μ.1 γ.1 ∧ Covers ν.1 γ.1 ∧ ν ≠ μ then Fintype.card (SYT ν.1) else 0 := by
            intro γ; by_cases h : Covers μ.1 γ.1 <;> simp [h]
          simp_rw [hpush]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          by_cases hne : ν ≠ μ
          · rw [if_pos hne, Finset.card_filter, Finset.sum_mul]
            refine Finset.sum_congr rfl fun γ _ => by
              by_cases h1 : Covers μ.1 γ.1 <;> by_cases h2 : Covers ν.1 γ.1 <;> simp [h1, h2, hne]
          · rw [if_neg hne]
            exact Finset.sum_eq_zero fun γ _ => by simp [hne]
        have hR : (∑ ρ : YDiag n with Covers ρ.1 μ.1,
            ∑ ν : YDiag (n + 1) with Covers ρ.1 ν.1 ∧ ν ≠ μ, Fintype.card (SYT ν.1)) =
            ∑ ν : YDiag (n + 1) with ν ≠ μ,
              (Finset.univ.filter fun ρ : YDiag n => Covers ρ.1 μ.1 ∧ Covers ρ.1 ν.1).card *
                Fintype.card (SYT ν.1) := by
          simp_rw [Finset.sum_filter]
          have hpush : ∀ ρ : YDiag n,
              (if Covers ρ.1 μ.1 then ∑ ν : YDiag (n + 1), if Covers ρ.1 ν.1 ∧ ν ≠ μ then Fintype.card (SYT ν.1) else 0 else 0) =
              ∑ ν : YDiag (n + 1), if Covers ρ.1 μ.1 ∧ Covers ρ.1 ν.1 ∧ ν ≠ μ then Fintype.card (SYT ν.1) else 0 := by
            intro ρ; by_cases h : Covers ρ.1 μ.1 <;> simp [h]
          simp_rw [hpush]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          by_cases hne : ν ≠ μ
          · rw [if_pos hne, Finset.card_filter, Finset.sum_mul]
            refine Finset.sum_congr rfl fun ρ _ => by
              by_cases h1 : Covers ρ.1 μ.1 <;> by_cases h2 : Covers ρ.1 ν.1 <;> simp [h1, h2, hne]
          · rw [if_neg hne]
            exact Finset.sum_eq_zero fun ρ _ => by simp [hne]
        rw [hL, hR]
        refine Finset.sum_congr rfl fun ν hν => ?_
        have hne : μ ≠ ν := (Finset.mem_filter.mp hν).2.symm
        congr 1
        by_cases hex : ∃ γ : YDiag (n + 2), Covers μ.1 γ.1 ∧ Covers ν.1 γ.1
        · obtain ⟨γ, hγ⟩ := hex
          obtain ⟨ρ, hρ⟩ := (diamond_upper_iff_lower hne).mp ⟨γ, hγ⟩
          have h1 : (Finset.univ.filter fun γ' : YDiag (n + 2) => Covers μ.1 γ'.1 ∧ Covers ν.1 γ'.1) = {γ} := by
            ext γ'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => common_upper_unique hne h hγ, fun h => h ▸ hγ⟩
          have h2 : (Finset.univ.filter fun ρ' : YDiag n => Covers ρ'.1 μ.1 ∧ Covers ρ'.1 ν.1) = {ρ} := by
            ext ρ'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => common_lower_unique hne h hρ, fun h => h ▸ hρ⟩
          rw [h1, h2, Finset.card_singleton, Finset.card_singleton]
        · have hno : ¬ ∃ ρ : YDiag n, Covers ρ.1 μ.1 ∧ Covers ρ.1 ν.1 :=
            fun h => hex ((diamond_upper_iff_lower hne).mpr h)
          have h1 : (Finset.univ.filter fun γ' : YDiag (n + 2) => Covers μ.1 γ'.1 ∧ Covers ν.1 γ'.1) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun γ' _ h => hex ⟨γ', h⟩
          have h2 : (Finset.univ.filter fun ρ' : YDiag n => Covers ρ'.1 μ.1 ∧ Covers ρ'.1 ν.1) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun ρ' _ h => hno ⟨ρ', h⟩
          rw [h1, h2, Finset.card_empty, Finset.card_empty]
      rw [hadd_card, hdiam]
      -- Now evaluate `∑_{ρ ⋖ μ} (∑_{ν ⋗ ρ, ν ≠ μ} f(ν)) + (rem_card) * f(μ) = (n + 1) * f(μ)`!
      have hinner : ∀ ρ : YDiag n, Covers ρ.1 μ.1 →
          (∑ ν : YDiag (n + 1) with Covers ρ.1 ν.1 ∧ ν ≠ μ, Fintype.card (SYT ν.1)) +
            Fintype.card (SYT μ.1) = (n + 1) * Fintype.card (SYT ρ.1) := by
        intro ρ hρ
        have h1 := ih ρ
        rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ μ, hρ⟩)] at h1
        have heq : (Finset.univ.filter fun ν : YDiag (n + 1) => Covers ρ.1 ν.1).erase μ =
            Finset.univ.filter fun ν : YDiag (n + 1) => Covers ρ.1 ν.1 ∧ ν ≠ μ := by
          ext ν; simp [and_comm]
        rw [heq] at h1
        omega
      have hsum_all :
          (∑ ρ : YDiag n with Covers ρ.1 μ.1,
            ∑ ν : YDiag (n + 1) with Covers ρ.1 ν.1 ∧ ν ≠ μ, Fintype.card (SYT ν.1)) +
          (removableCorners μ.1).card * Fintype.card (SYT μ.1) =
          (n + 1) * Fintype.card (SYT μ.1) := by
        rw [← hrem_card, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl fun ρ hρ => hinner ρ (Finset.mem_filter.mp hρ).2,
          ← Finset.mul_sum, ← card_SYT_branching μ]
      have hcr := card_addableCorners μ.1
      rw [hcr, Nat.add_mul, Nat.one_mul, Nat.add_mul (n + 1) 1]
      linarith
  -- Now prove `∑ f(μ)² = N!` by induction on `N`!
  induction N with
  | zero =>
    let μ0 : YDiag 0 := ⟨⊥, by simp⟩
    have huniq : ∀ μ : YDiag 0, μ = μ0 := fun μ =>
      Subtype.ext (YoungDiagram.ext (Finset.card_eq_zero.mp μ.2))
    have hcard : Fintype.card (SYT μ0.1) = 1 := by
      have : Unique (SYT μ0.1) :=
        ⟨⟨rowMajorSYT μ0.1⟩, fun T => by apply SYT.ext; apply Equiv.ext; intro k; exact Fin.elim0 (finCongr μ0.2 k)⟩
      exact Fintype.card_unique
    rw [Finset.sum_eq_single μ0 (fun μ _ hne => (hne (huniq μ)).elim)
      (fun hn => (hn (Finset.mem_univ _)).elim), hcard]
    simp
  | succ N ih =>
    have hstep : ∑ γ : YDiag (N + 1), (Fintype.card (SYT γ.1)) ^ 2 =
        ∑ γ : YDiag (N + 1),
          (∑ μ : YDiag N with Covers μ.1 γ.1, Fintype.card (SYT μ.1)) * Fintype.card (SYT γ.1) :=
      Finset.sum_congr rfl fun γ _ => by rw [sq, card_SYT_branching γ]
    rw [hstep]
    simp_rw [Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    have hrew : ∀ μ : YDiag N,
        (∑ γ : YDiag (N + 1), if Covers μ.1 γ.1 then Fintype.card (SYT μ.1) * Fintype.card (SYT γ.1) else 0) =
        Fintype.card (SYT μ.1) * (∑ γ : YDiag (N + 1) with Covers μ.1 γ.1, Fintype.card (SYT γ.1)) := by
      intro μ
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => by split_ifs <;> simp
    simp_rw [hrew, hD N]
    have hpull : ∑ μ : YDiag N, Fintype.card (SYT μ.1) * ((N + 1) * Fintype.card (SYT μ.1)) =
        (N + 1) * ∑ μ : YDiag N, (Fintype.card (SYT μ.1)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => by ring
    rw [hpull, ih, Nat.factorial_succ]

end YoungRep
end SecantCubic
