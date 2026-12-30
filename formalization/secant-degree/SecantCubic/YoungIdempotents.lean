import SecantCubic.YoungRep
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Peter-Weyl Completeness, Central Idempotents, Height Bounds, and Star Identities for `S_N`

Builds on `YoungRep` to establish:
- Exact delta identity `∑_{μ : YDiag N} (|SYT μ| / N!) * χ_μ(σ) = δ_{σ, 1}`
- Matrix units `matrixUnit` and orthogonal central idempotents `centralIdem` summing to `1`
  on any complex representation `ρ : Perm (Fin N) →* (W →ₗ[ℂ] W)`
- Height bound (Fact B): `centralIdem (tensorRep N d) μ ≠ 0` implies `height μ ≤ d`
- Reverse embedding (Fact C): `height μ ≤ d` gives an `S_N`-equivariant isometry
  `(SYT μ → ℂ) ↪ ((Fin N → Fin d) → ℂ)`
- Star-square matrix identity `∑_t J_t² = (3 * contentSqSum μ - N.choose 2) • 1`
- Subset star-sum operator norm bound `‖∑_{r ∈ R} yMatN μ (swap r j)‖ ≤ max(height μ, width μ)`
-/

noncomputable section

namespace SecantCubic

open Finset Equiv Matrix YD CoxeterPerm YoungOrth YoungRep
open scoped Classical ComplexConjugate

namespace YoungIdem

/-! ## Peter-Weyl Completeness for `Perm (Fin N)` -/

/-- Index type of all irreducible matrix-coefficient entries `(μ, T₁, T₂)`. -/
abbrev MatIdx (N : ℕ) := Σ μ : YDiag N, SYT μ.1 × SYT μ.1

theorem card_MatIdx (N : ℕ) : Fintype.card (MatIdx N) = Fintype.card (Perm (Fin N)) := by
  simp only [MatIdx, Fintype.card_sigma, Fintype.card_prod, ← sq, Fintype.card_perm, Fintype.card_fin]
  exact sum_card_SYT_sq N

/-- Normalized Fourier matrix `U ⟨μ, T₁, T₂⟩ σ = sqrt(|SYT μ| / N!) * yMatN μ σ T₁ T₂`. -/
def fourierMat (N : ℕ) : Matrix (MatIdx N) (Perm (Fin N)) ℂ := fun idx σ =>
  ((Real.sqrt ((Fintype.card (SYT idx.1.1) : ℝ) / (N.factorial : ℝ)) : ℝ) : ℂ) *
    yMatN idx.1 σ idx.2.1 idx.2.2

theorem fourierMat_mul_conjTranspose (N : ℕ) :
    fourierMat N * (fourierMat N)ᴴ = 1 := by
  ext ⟨μ, T₁, T₂⟩ ⟨ν, U₁, U₂⟩
  rw [Matrix.mul_apply]
  have hterm : ∀ σ : Perm (Fin N),
      fourierMat N ⟨μ, T₁, T₂⟩ σ * (fourierMat N)ᴴ σ ⟨ν, U₁, U₂⟩ =
      ((Real.sqrt ((Fintype.card (SYT μ.1) : ℝ) / (N.factorial : ℝ)) *
        Real.sqrt ((Fintype.card (SYT ν.1) : ℝ) / (N.factorial : ℝ)) : ℝ) : ℂ) *
      (yMatN μ σ T₁ T₂ * conj (yMatN ν σ U₁ U₂)) := by
    intro σ
    simp only [fourierMat, Matrix.conjTranspose_apply, RCLike.star_def, map_mul, Complex.conj_ofReal]
    push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, yMatN_orthogonality]
  by_cases hμν : μ = ν
  · subst hμν
    rw [dif_pos rfl]
    have hsq : Real.sqrt ((Fintype.card (SYT μ.1) : ℝ) / (N.factorial : ℝ)) *
        Real.sqrt ((Fintype.card (SYT μ.1) : ℝ) / (N.factorial : ℝ)) =
        (Fintype.card (SYT μ.1) : ℝ) / (N.factorial : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    rw [hsq]
    have hcard_pos : (0 : ℝ) < Fintype.card (SYT μ.1) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨rowMajorSYT μ.1⟩)
    have hfac_pos : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
    by_cases hTU : T₁ = U₁ ∧ T₂ = U₂
    · rcases hTU with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩, Matrix.one_apply_eq]
      push_cast
      have h1 : (Fintype.card (SYT μ.1) : ℂ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
      have h2 : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast hfac_pos.ne'
      field_simp [h1, h2]
    · rw [if_neg hTU, mul_zero, Matrix.one_apply_ne]
      intro heq
      apply hTU
      have h2 := eq_of_heq (Sigma.mk.inj heq).2
      exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  · rw [dif_neg hμν, mul_zero, Matrix.one_apply_ne]
    intro heq
    exact hμν (congrArg Sigma.fst heq)

/-- **Peter-Weyl character completeness identity**:
`∑_{μ : YDiag N} (|SYT μ| / N!) * charN μ σ = if σ = 1 then 1 else 0`. -/
theorem sum_charN_eq_delta (N : ℕ) (σ : Perm (Fin N)) :
    ∑ μ : YDiag N, ((Fintype.card (SYT μ.1) : ℂ) / (N.factorial : ℂ)) * charN μ σ =
      if σ = 1 then 1 else 0 := by
  let e : MatIdx N ≃ Perm (Fin N) := Fintype.equivOfCardEq (card_MatIdx N)
  let M : Matrix (Perm (Fin N)) (Perm (Fin N)) ℂ := (fourierMat N).submatrix e.symm id
  have hM1 : M * Mᴴ = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := congrArg (fun X => X (e.symm a) (e.symm b)) (fourierMat_mul_conjTranspose N)
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    have heq : (e.symm a = e.symm b) ↔ (a = b) := e.symm.injective.eq_iff
    simpa [M, Matrix.conjTranspose_apply, heq] using h1
  have hM2 : Mᴴ * M = 1 := (_root_.mul_eq_one_comm (a := M) (b := Mᴴ)).mp hM1
  have hent := congrArg (fun X => X 1 σ) hM2
  rw [Matrix.mul_apply, Matrix.one_apply] at hent
  have hsum : ∑ a : Perm (Fin N), Mᴴ 1 a * M a σ =
      ∑ idx : MatIdx N, conj (fourierMat N idx 1) * fourierMat N idx σ := by
    refine Fintype.sum_equiv e.symm _ _ fun a => ?_
    simp [M, Matrix.conjTranspose_apply, RCLike.star_def]
  rw [hsum] at hent
  have hcollapse : ∑ idx : MatIdx N, conj (fourierMat N idx 1) * fourierMat N idx σ =
      ∑ μ : YDiag N, ((Fintype.card (SYT μ.1) : ℂ) / (N.factorial : ℂ)) * charN μ σ := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Fintype.sum_prod_type]
    have hsq : Real.sqrt ((Fintype.card (SYT μ.1) : ℝ) / (N.factorial : ℝ)) *
        Real.sqrt ((Fintype.card (SYT μ.1) : ℝ) / (N.factorial : ℝ)) =
        (Fintype.card (SYT μ.1) : ℝ) / (N.factorial : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have hpt : ∀ T₁ T₂ : SYT μ.1,
        conj (fourierMat N ⟨μ, T₁, T₂⟩ 1) * fourierMat N ⟨μ, T₁, T₂⟩ σ =
        if T₁ = T₂ then
          ((Fintype.card (SYT μ.1) : ℂ) / (N.factorial : ℂ)) * yMatN μ σ T₁ T₁
        else 0 := by
      intro T₁ T₂
      simp only [fourierMat, yMatN_one, map_mul, Complex.conj_ofReal]
      by_cases h12 : T₁ = T₂
      · subst h12
        rw [Matrix.one_apply_eq, map_one, mul_one, if_pos rfl, ← mul_assoc]
        congr 1
        norm_cast
        rw [hsq]; push_cast; rfl
      · rw [Matrix.one_apply_ne h12, map_zero, mul_zero, zero_mul, if_neg h12]
    simp_rw [hpt, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
    rfl
  rw [hcollapse] at hent
  simpa [eq_comm] using hent

/-! ## Matrix Units and Orthogonal Central Idempotents on Any `S_N`-Module -/

section RepOperators

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Matrix unit `E_{μ, T, U} = (|SYT μ| / N!) ∑_σ conj(yMatN μ σ T U) • ρ σ` in `End ℂ W`. -/
def matrixUnit (ρ : Perm (Fin N) →* (W →ₗ[ℂ] W)) (μ : YDiag N) (T U : SYT μ.1) : W →ₗ[ℂ] W :=
  ((Fintype.card (SYT μ.1) : ℂ) / (N.factorial : ℂ)) •
    ∑ σ : Perm (Fin N), conj (yMatN μ σ T U) • ρ σ

/-- Central idempotent `e_μ = (|SYT μ| / N!) ∑_σ conj(charN μ σ) • ρ σ` in `End ℂ W`. -/
def centralIdem (ρ : Perm (Fin N) →* (W →ₗ[ℂ] W)) (μ : YDiag N) : W →ₗ[ℂ] W :=
  ((Fintype.card (SYT μ.1) : ℂ) / (N.factorial : ℂ)) •
    ∑ σ : Perm (Fin N), conj (charN μ σ) • ρ σ

theorem centralIdem_eq_sum_matrixUnit (ρ : Perm (Fin N) →* (W →ₗ[ℂ] W)) (μ : YDiag N) :
    centralIdem ρ μ = ∑ T : SYT μ.1, matrixUnit ρ μ T T := by
  unfold centralIdem matrixUnit charN
  rw [← Finset.smul_sum]
  congr 1
  simp_rw [Matrix.trace, Matrix.diag, map_sum, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem rho_mul_matrixUnit (ρ : Perm (Fin N) →* (W →ₗ[ℂ] W)) (μ : YDiag N)
    (τ : Perm (Fin N)) (T U : SYT μ.1) :
    ρ τ * matrixUnit ρ μ T U = ∑ V : SYT μ.1, yMatN μ τ V T • matrixUnit ρ μ V U := by
  unfold matrixUnit
  rw [Algebra.mul_smul_comm, Finset.mul_sum]
  simp_rw [smul_comm (yMatN μ τ _ T) ((Fintype.card (SYT μ.1) : ℂ) / (N.factorial : ℂ))]
  rw [← Finset.smul_sum]
  congr 1
  have h1 : ∑ σ : Perm (Fin N), ρ τ * (conj (yMatN μ σ T U) • ρ σ) =
      ∑ σ' : Perm (Fin N), conj (yMatN μ (τ⁻¹ * σ') T U) • ρ σ' := by
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
    change ρ τ * (conj (yMatN μ σ T U) • ρ σ) = conj (yMatN μ (τ⁻¹ * (τ * σ)) T U) • ρ (τ * σ)
    rw [Algebra.mul_smul_comm, ← map_mul, inv_mul_cancel_left]
  rw [h1]
  have h2 : ∀ σ' : Perm (Fin N),
      conj (yMatN μ (τ⁻¹ * σ') T U) • ρ σ' =
      ∑ V : SYT μ.1, yMatN μ τ V T • (conj (yMatN μ σ' V U) • ρ σ') := by
    intro σ'
    rw [yMatN_mul, yMatN_inv, Matrix.mul_apply, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [map_mul, Matrix.conjTranspose_apply, RCLike.star_def, starRingEnd_self_apply, smul_smul]
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun V _ => (Finset.smul_sum).symm

theorem matrixUnit_mul (ρ : Perm (Fin N) →* (W →ₗ[ℂ] W)) (μ ν : YDiag N)
    (T₁ T₂ : SYT μ.1) (U₁ U₂ : SYT ν.1) :
    matrixUnit ρ μ T₁ T₂ * matrixUnit ρ ν U₁ U₂ =
      if h : μ = ν then
        if T₂ = h ▸ U₁ then matrixUnit ρ μ T₁ (h ▸ U₂) else 0
      else 0 := by
  unfold matrixUnit
  rw [Algebra.smul_mul_assoc, Finset.sum_mul]
  have hterm : ∀ σ : Perm (Fin N),
      (conj (yMatN μ σ T₁ T₂) • ρ σ) *
        (((Fintype.card (SYT ν.1) : ℂ) / (N.factorial : ℂ)) •
          ∑ τ : Perm (Fin N), conj (yMatN ν τ U₁ U₂) • ρ τ) =
      ∑ V : SYT ν.1, (conj (yMatN μ σ T₁ T₂) * yMatN ν σ V U₁) • matrixUnit ρ ν V U₂ := by
    intro σ
    rw [Algebra.smul_mul_assoc]
    change conj (yMatN μ σ T₁ T₂) • (ρ σ * matrixUnit ρ ν U₁ U₂) = _
    rw [rho_mul_matrixUnit, Finset.smul_sum]
    refine Finset.sum_congr rfl fun V _ => by rw [smul_smul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ V : SYT ν.1,
      (∑ σ : Perm (Fin N), (conj (yMatN μ σ T₁ T₂) * yMatN ν σ V U₁) • matrixUnit ρ ν V U₂) =
      (∑ σ : Perm (Fin N), yMatN ν σ V U₁ * conj (yMatN μ σ T₁ T₂)) • matrixUnit ρ ν V U₂ := by
    intro V
    rw [← Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => mul_comm _ _
  simp_rw [hinner, yMatN_orthogonality]
  by_cases hμν : μ = ν
  · subst hμν
    simp only [↓reduceDIte]
    have hcard_ne : (Fintype.card (SYT μ.1) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨rowMajorSYT μ.1⟩).ne'
    have hfac_ne : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos N).ne'
    rw [Finset.sum_eq_single T₁]
    · by_cases h2 : T₂ = U₁
      · subst h2
        rw [ite_eq_left (⟨rfl, rfl⟩ : T₁ = T₁ ∧ T₂ = T₂), ite_eq_left rfl, smul_smul]
        have h1 : ((Fintype.card (SYT μ.1) : ℂ) / (N.factorial : ℂ)) *
            ((N.factorial : ℂ) / (Fintype.card (SYT μ.1) : ℂ)) = 1 := by
          field_simp [hcard_ne, hfac_ne]
        rw [h1, one_smul]
        rfl
      · rw [ite_eq_right (by intro h; exact h2 h.2.symm), ite_eq_right h2, zero_smul, smul_zero]
    · intro V _ hV
      rw [ite_eq_right (by intro h; exact hV h.1), zero_smul]
    · intro hn; exact (hn (Finset.mem_univ _)).elim
  · rw [dite_eq_right hμν]
    have hne' : ν ≠ μ := Ne.symm hμν
    simp [hne']

theorem centralIdem_comm (ρ : Perm (Fin N) →* (W →ₗ[ℂ] W)) (μ : YDiag N) (τ : Perm (Fin N)) :
    centralIdem ρ μ * ρ τ = ρ τ * centralIdem ρ μ := by
  unfold centralIdem
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  congr 1
  let conjEquiv : Perm (Fin N) ≃ Perm (Fin N) :=
    { toFun := fun σ => τ⁻¹ * σ * τ
      invFun := fun σ => τ * σ * τ⁻¹
      left_inv := fun σ => by group
      right_inv := fun σ => by group }
  refine Fintype.sum_equiv conjEquiv _ _ fun σ => ?_
  change (conj (charN μ σ) • ρ σ) * ρ τ = ρ τ * (conj (charN μ (τ⁻¹ * σ * τ)) • ρ (τ⁻¹ * σ * τ))
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← map_mul, ← map_mul]
  have h1 : charN μ (τ⁻¹ * σ * τ) = charN μ σ := by
    simpa [inv_inv] using charN_conj_perm μ τ⁻¹ σ
  have h2 : τ * (τ⁻¹ * σ * τ) = σ * τ := by group
  rw [h1, h2]

theorem centralIdem_mul (ρ : Perm (Fin N) →* (W →ₗ[ℂ] W)) (μ ν : YDiag N) :
    centralIdem ρ μ * centralIdem ρ ν = if μ = ν then centralIdem ρ μ else 0 := by
  rw [centralIdem_eq_sum_matrixUnit, centralIdem_eq_sum_matrixUnit, Finset.sum_mul]
  simp_rw [Finset.mul_sum, matrixUnit_mul]
  by_cases hμν : μ = ν
  · subst hμν
    rw [ite_eq_left rfl]
    simp only [↓reduceDIte]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_eq_single T (fun U _ hU => ite_eq_right (Ne.symm hU)) (fun hn => (hn (Finset.mem_univ _)).elim),
      ite_eq_left rfl]
  · rw [ite_eq_right hμν]
    simp [hμν]

/-- **Resolution of the identity**: `∑_{μ : YDiag N} centralIdem ρ μ = 1` on EVERY
complex representation `ρ` of `Perm (Fin N)`. -/
theorem sum_centralIdem (ρ : Perm (Fin N) →* (W →ₗ[ℂ] W)) :
    ∑ μ : YDiag N, centralIdem ρ μ = 1 := by
  unfold centralIdem
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ σ : Perm (Fin N),
      ∑ μ : YDiag N, ((Fintype.card (SYT μ.1) : ℂ) / (N.factorial : ℂ)) •
        (conj (charN μ σ) • ρ σ) =
      (if σ⁻¹ = 1 then (1 : ℂ) else 0) • ρ σ := by
    intro σ
    simp_rw [smul_smul, ← Finset.sum_smul, charN_conj]
    rw [sum_charN_eq_delta N σ⁻¹]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (1 : Perm (Fin N))]
  · simp
  · intro σ _ hσ
    have hinv : σ⁻¹ ≠ 1 := fun h => hσ (inv_eq_one.mp h)
    rw [if_neg hinv, zero_smul]
  · intro hn; exact (hn (Finset.mem_univ _)).elim

/-- Sandwiching a group-algebra element `X = ∑ c τ • ρ τ` between `matrixUnit ρ μ T T₀` and
`matrixUnit ρ μ T₀ T` extracts the `(T₀, T₀)` diagonal entry of `X` in `V^μ`. -/
theorem matrixUnit_sandwich (ρ : Perm (Fin N) →* (W →ₗ[ℂ] W)) (μ : YDiag N)
    (T T₀ : SYT μ.1) (c : Perm (Fin N) → ℂ) :
    matrixUnit ρ μ T T₀ * (∑ τ : Perm (Fin N), c τ • ρ τ) * matrixUnit ρ μ T₀ T =
      ((∑ τ : Perm (Fin N), c τ • yMatN μ τ) T₀ T₀) • matrixUnit ρ μ T T := by
  rw [Matrix.sum_apply]
  simp_rw [Matrix.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [mul_assoc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, rho_mul_matrixUnit, Finset.mul_sum]
  simp only [Algebra.mul_smul_comm, matrixUnit_mul, ↓reduceDIte]
  rw [Finset.sum_eq_single T₀ (fun V _ hV => by rw [ite_eq_right (Ne.symm hV), smul_zero])
    (fun hn => (hn (Finset.mem_univ _)).elim), ite_eq_left rfl, smul_smul]

end RepOperators

/-! ## Fact B: Height bound on tensor powers `(Fin N → Fin d) → ℂ` -/

/-- Tensor-power permutation representation on `(Fin N → Fin d) → ℂ`:
`(tensorRep N d σ f) w = f (w ∘ σ)` (a left action matching `Selection.act`). -/
def tensorRep (N d : ℕ) : Perm (Fin N) →* (((Fin N → Fin d) → ℂ) →ₗ[ℂ] ((Fin N → Fin d) → ℂ)) where
  toFun σ :=
    { toFun := fun f w => f (w ∘ σ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f w; rfl
  map_mul' σ τ := by ext f w; rfl

private def colLe (a b : ℕ × ℕ) : Prop := a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1)

private instance : IsTrans (ℕ × ℕ) colLe :=
  ⟨fun _ _ _ h1 h2 => by unfold colLe at *; rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩ <;> omega⟩

private instance : Std.Antisymm colLe :=
  ⟨fun a b h1 h2 => by unfold colLe at *; rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩ <;> [omega; omega; omega; exact Prod.ext (by omega) h1a]⟩

private instance : Std.Total colLe :=
  ⟨fun a b => by
    unfold colLe
    rcases lt_trichotomy a.2 b.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.1 b.1 with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inr (Or.inl h)⟩

/-- Column-major Standard Young Tableau of shape `μ`: cells sorted by `(col, row)`,
so the first `height μ` labels `0, ..., height μ - 1` occupy column `0`! -/
def colMajorSYT (μ : YoungDiagram) : SYT μ := by
  let L := μ.cells.sort colLe
  have hlen : L.length = μ.cells.card := Finset.length_sort _
  have hnodup : L.Nodup := Finset.sort_nodup _ _
  have hmem : ∀ x, x ∈ L ↔ x ∈ μ.cells := fun x => Finset.mem_sort _
  have hpair : L.Pairwise colLe := Finset.pairwise_sort _ _
  let e : Fin μ.cells.card ≃ ↥μ.cells :=
    Equiv.ofBijective
      (fun k => ⟨L[k.val]'(by omega), (hmem _).mp (List.getElem_mem _)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
        intro a b hab
        have h1 : L[a.val]'(by omega) = L[b.val]'(by omega) := congrArg Subtype.val hab
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h1),
        by simp⟩)
  have hmono : ∀ a b : Fin μ.cells.card, a < b →
      (e a).1.2 < (e b).1.2 ∨ ((e a).1.2 = (e b).1.2 ∧ (e a).1.1 < (e b).1.1) := by
    intro a b hab
    have hlt := List.pairwise_iff_getElem.mp hpair a.val b.val (by omega) (by omega) (Fin.lt_def.mp hab)
    have hne : L[a.val]'(by omega) ≠ L[b.val]'(by omega) :=
      fun h => (ne_of_lt (Fin.lt_def.mp hab)) ((List.Nodup.getElem_inj_iff hnodup).mp h)
    rcases hlt with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · right
      refine ⟨h1, lt_of_le_of_ne h2 fun hr => hne (Prod.ext hr h1)⟩
  exact
    { toEquiv := e
      row_mono := fun hr hc => by
        by_contra hnot
        rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hba
        · exact lt_irrefl _ hc
        · rcases hmono _ _ hba with h1 | ⟨h1, _⟩ <;> omega
      col_mono := fun hc hr => by
        by_contra hnot
        rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hba
        · exact lt_irrefl _ hr
        · rcases hmono _ _ hba with h1 | ⟨_, h2⟩ <;> omega }

theorem colMajorSYT_col_zero (μ : YoungDiagram) (k : Fin μ.cells.card)
    (hk : k.val < height μ) : (colMajorSYT μ).pos k = (k.val, 0) := by
  -- Every cell in column 0 precedes every cell with col > 0 in `colMajorSYT`.
  have hcol0 : ∀ r : ℕ, r < height μ → (r, 0) ∈ μ := fun r hr => μ.mem_iff_lt_colLen.mpr hr
  -- Induction on `k.val`!
  have hall : ∀ r (hr : r < height μ), (colMajorSYT μ).pos ⟨r, lt_of_lt_of_le hr (height_le_card μ)⟩ = (r, 0) := by
    intro r hr
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      let idx : Fin μ.cells.card := ⟨r, lt_of_lt_of_le hr (height_le_card μ)⟩
      let j := (colMajorSYT μ).toEquiv.symm ⟨(r, 0), (YoungDiagram.mem_cells _).mpr (hcol0 r hr)⟩
      have hj_pos : (colMajorSYT μ).pos j = (r, 0) := by unfold SYT.pos; simp [j]
      suffices hjeq : j = idx by
        change (colMajorSYT μ).pos idx = (r, 0)
        rw [← hjeq, hj_pos]
      apply Fin.ext
      -- Any `a < j` must have `col = 0` and `row < r`!
      have hlt_j : ∀ a : Fin μ.cells.card, a < j → ((colMajorSYT μ).pos a).2 = 0 ∧ ((colMajorSYT μ).pos a).1 < r := by
        intro a haj
        have hpair := Finset.pairwise_sort μ.cells colLe
        have hle := List.pairwise_iff_getElem.mp hpair a.val j.val
          (by rw [Finset.length_sort]; exact a.isLt) (by rw [Finset.length_sort]; exact j.isLt)
          (Fin.lt_def.mp haj)
        change colLe ((colMajorSYT μ).pos a) ((colMajorSYT μ).pos j) at hle
        unfold colLe at hle
        rw [hj_pos] at hle
        have hne : (colMajorSYT μ).pos a ≠ (r, 0) := fun h => ne_of_lt haj ((colMajorSYT μ).pos_injective (h.trans hj_pos.symm))
        rcases hle with h | ⟨h1, h2⟩
        · omega
        · refine ⟨h1, lt_of_le_of_ne h2 fun hr' => hne (Prod.ext hr' h1)⟩
      -- Any `r' < r` maps to `⟨r', _⟩ < j` by `ih`, so `j.val ≥ r`.
      have hge : r ≤ j.val := by
        by_contra hlt
        have h1 := ih j.val (by omega) (by omega)
        have heq : (colMajorSYT μ).pos j = (j.val, 0) := h1
        rw [hj_pos] at heq
        have := (Prod.mk.inj heq).1; omega
      -- If `r < j.val`, then `idx < j`, so `(colMajorSYT μ).pos idx` is `(r', 0)` with `r' < r`, contradicting `ih r'`!
      have hle : j.val ≤ r := by
        by_contra hgt
        have h1 := hlt_j idx (Fin.lt_def.mpr (by dsimp [idx]; omega))
        let r' := ((colMajorSYT μ).pos idx).1
        have hr'_lt : r' < r := h1.2
        have hih := ih r' hr'_lt (lt_trans hr'_lt hr)
        have hpeq : (colMajorSYT μ).pos idx = (colMajorSYT μ).pos ⟨r', lt_of_lt_of_le (lt_trans hr'_lt hr) (height_le_card μ)⟩ := by
          rw [hih]; exact Prod.ext rfl h1.1
        have hval := congrArg Fin.val ((colMajorSYT μ).pos_injective hpeq)
        dsimp only [idx] at hval
        exact absurd hval (ne_of_gt hr'_lt)
      exact le_antisymm hle hge
  exact hall k.val hk

/-- Subgroup permutations fixing indices `≥ m` in `Perm (Fin N)` are generated by `adjSwap i` (`i + 1 < m`). -/
theorem perm_on_prefix_induction {N m : ℕ} (hm : m ≤ N) {P : Perm (Fin N) → Prop}
    (hone : P 1)
    (hstep : ∀ i (hi : i + 1 < m) (σ : Perm (Fin N)), P σ → P (adjSwap i (by omega) * σ)) :
    ∀ σ : Perm (Fin N), (∀ k : Fin N, m ≤ k.val → σ k = k) → P σ := by
  intro σ hfix
  let τ : Perm (Fin m) :=
    { toFun := fun k => ⟨(σ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩).val, by
        by_contra hge
        have h1 : σ ⟨(σ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩).val, (σ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩).isLt⟩ =
            ⟨(σ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩).val, (σ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩).isLt⟩ := hfix _ (not_lt.mp hge)
        have h2 := σ.injective (by simpa using h1)
        have h3 := congrArg Fin.val h2
        dsimp at h3
        have hk := k.isLt; omega⟩
      invFun := fun k => ⟨(σ⁻¹ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩).val, by
        by_contra hge
        have hinv : ∀ x : Fin N, m ≤ x.val → σ⁻¹ x = x := fun x hx => by
          apply σ.injective; simp [hfix x hx]
        have h1 : σ⁻¹ (σ⁻¹ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩) = σ⁻¹ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ :=
          hinv (σ⁻¹ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩) (not_lt.mp hge)
        have h2 : σ⁻¹ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ = ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ :=
          σ⁻¹.injective h1
        have h3 : (σ⁻¹ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩).val = k.val := congrArg Fin.val h2
        have hk := k.isLt; omega⟩
      left_inv := fun k => by ext; simp
      right_inv := fun k => by ext; simp }
  let lift : Perm (Fin m) → Perm (Fin N) := fun ρ =>
    { toFun := fun k => if h : k.val < m then ⟨(ρ ⟨k.val, h⟩).val, lt_of_lt_of_le (ρ ⟨k.val, h⟩).isLt hm⟩ else k
      invFun := fun k => if h : k.val < m then ⟨(ρ⁻¹ ⟨k.val, h⟩).val, lt_of_lt_of_le (ρ⁻¹ ⟨k.val, h⟩).isLt hm⟩ else k
      left_inv := fun k => by
        by_cases h : k.val < m
        · simp [h, (ρ ⟨k.val, h⟩).isLt]
        · simp [h]
      right_inv := fun k => by
        by_cases h : k.val < m
        · simp [h, (ρ⁻¹ ⟨k.val, h⟩).isLt]
        · simp [h] }
  have hσ_eq : σ = lift τ := by
    ext k
    by_cases h : k.val < m
    · simp [lift, τ, h]
    · simp [lift, h, hfix k (not_lt.mp h)]
  rw [hσ_eq]
  refine perm_induction_adjSwap (P := fun ρ : Perm (Fin m) => P (lift ρ)) ?_ ?_ τ
  · have h1 : lift (1 : Perm (Fin m)) = 1 := by ext k; by_cases h : k.val < m <;> simp [lift, h]
    rwa [h1]
  · intro i hi ρ hρ
    have hmul : lift (adjSwap i hi * ρ) = (adjSwap i (by omega) : Perm (Fin N)) * lift ρ := by
      ext k
      by_cases h : k.val < m
      · have h1 : (lift (adjSwap i hi * ρ) k).val = (adjSwap i hi (ρ ⟨k.val, h⟩)).val := by
          simp [lift, h, Perm.mul_apply]
        have h2 : (((adjSwap i (by omega) : Perm (Fin N)) * lift ρ) k).val =
            ((adjSwap i (by omega) : Perm (Fin N)) ⟨(ρ ⟨k.val, h⟩).val, lt_of_lt_of_le (ρ ⟨k.val, h⟩).isLt hm⟩).val := by
          simp [lift, h, Perm.mul_apply]
        rw [h1, h2]
        unfold adjSwap
        let x := ρ ⟨k.val, h⟩
        by_cases hx1 : x.val = i
        · have e1 : x = ⟨i, by omega⟩ := Fin.ext hx1
          have e2 : (⟨x.val, lt_of_lt_of_le x.isLt hm⟩ : Fin N) = ⟨i, by omega⟩ := Fin.ext hx1
          change (swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ x).val =
            (swap (⟨i, by omega⟩ : Fin N) ⟨i + 1, by omega⟩ ⟨x.val, lt_of_lt_of_le x.isLt hm⟩).val
          rw [e2, e1]; simp
        · by_cases hx2 : x.val = i + 1
          · have e1 : x = ⟨i + 1, hi⟩ := Fin.ext hx2
            have e2 : (⟨x.val, lt_of_lt_of_le x.isLt hm⟩ : Fin N) = ⟨i + 1, by omega⟩ := Fin.ext hx2
            change (swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ x).val =
              (swap (⟨i, by omega⟩ : Fin N) ⟨i + 1, by omega⟩ ⟨x.val, lt_of_lt_of_le x.isLt hm⟩).val
            rw [e2, e1]; simp
          · have ha1 : x ≠ ⟨i, by omega⟩ := fun e => hx1 (congrArg Fin.val e)
            have ha2 : x ≠ ⟨i + 1, hi⟩ := fun e => hx2 (congrArg Fin.val e)
            have hb1 : (⟨x.val, lt_of_lt_of_le x.isLt hm⟩ : Fin N) ≠ ⟨i, by omega⟩ := fun e => hx1 (congrArg Fin.val e)
            have hb2 : (⟨x.val, lt_of_lt_of_le x.isLt hm⟩ : Fin N) ≠ ⟨i + 1, by omega⟩ := fun e => hx2 (congrArg Fin.val e)
            change (swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ x).val =
              (swap (⟨i, by omega⟩ : Fin N) ⟨i + 1, by omega⟩ ⟨x.val, lt_of_lt_of_le x.isLt hm⟩).val
            rw [swap_apply_of_ne_of_ne ha1 ha2, swap_apply_of_ne_of_ne hb1 hb2]
      · have hb1 : k ≠ ⟨i, by omega⟩ := fun e => h (by rw [e]; dsimp; omega)
        have hb2 : k ≠ ⟨i + 1, by omega⟩ := fun e => h (by rw [e]; dsimp; omega)
        simp [lift, h, Perm.mul_apply, adjSwap, swap_apply_of_ne_of_ne hb1 hb2]
    rw [hmul]
    exact hstep i hi (lift ρ) hρ

/-- **Fact B (Height bound on tensor powers)**:
if `centralIdem (tensorRep N d) μ ≠ 0`, then `height μ.1 ≤ d`. -/
theorem height_le_of_centralIdem_ne_zero {N d : ℕ} {μ : YDiag N}
    (hne : centralIdem (tensorRep N d) μ ≠ 0) : height μ.1 ≤ d := by
  by_contra hgt
  push Not at hgt
  let h := height μ.1
  have hh_le : h ≤ N := by rw [← μ.2]; exact height_le_card μ.1
  -- Alternating group-algebra element `A_h = ∑_{τ fixing ≥ h} sgn(τ) • τ`.
  let coeffA : Perm (Fin N) → ℂ := fun τ =>
    if ∀ k : Fin N, h ≤ k.val → τ k = k then ((Perm.sign τ : ℤ) : ℂ) else 0
  -- Step 1: On `(Fin N → Fin d) → ℂ`, `∑ τ, coeffA τ • tensorRep N d τ = 0` by Pigeonhole (`d < h`)!
  have hA_zero : ∑ τ : Perm (Fin N), coeffA τ • tensorRep N d τ = 0 := by
    apply LinearMap.ext; intro f; funext w
    rw [LinearMap.sum_apply, Finset.sum_apply]
    simp only [LinearMap.smul_apply, Pi.smul_apply, LinearMap.zero_apply, Pi.zero_apply, smul_eq_mul]
    -- Since `d < h`, `w` restricted to `Fin h` is not injective!
    have hnotinj : ¬ Function.Injective (fun j : Fin h => w ⟨j.val, by omega⟩) := by
      intro hinj
      have hcard := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at hcard
      omega
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    obtain ⟨j₁, j₂, hweq, hjne⟩ := hnotinj
    let a : Fin N := ⟨j₁.val, by omega⟩
    let b : Fin N := ⟨j₂.val, by omega⟩
    have hab : a ≠ b := fun e => hjne (Fin.ext (by simpa [a, b] using congrArg Fin.val e))
    let s : Perm (Fin N) := Equiv.swap a b
    have hs_fix : ∀ k : Fin N, h ≤ k.val → s k = k := fun k hk =>
      swap_apply_of_ne_of_ne (fun e => by rw [e] at hk; dsimp [a] at hk; omega)
        (fun e => by rw [e] at hk; dsimp [b] at hk; omega)
    have hws : w ∘ s = w := by
      funext k
      by_cases hka : k = a
      · subst hka; simpa [s, a, b] using hweq.symm
      · by_cases hkb : k = b
        · subst hkb; simpa [s, a, b] using hweq
        · simp [s, swap_apply_of_ne_of_ne hka hkb]
    -- Reindex `τ ↦ s * τ`: fixes the domain, keeps `w ∘ τ`, flips `Perm.sign`!
    have hneg : ∑ τ : Perm (Fin N), coeffA τ * tensorRep N d τ f w =
        -(∑ τ : Perm (Fin N), coeffA τ * tensorRep N d τ f w) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun τ => ?_
      change coeffA τ * f (w ∘ ⇑τ) = -(coeffA (s * τ) * f (w ∘ ⇑(s * τ)))
      have hcomp : w ∘ ⇑(s * τ) = w ∘ ⇑τ := by
        funext k
        simp only [Function.comp_apply, Perm.mul_apply]
        exact congrFun hws (τ k)
      rw [hcomp]
      have hiff : (∀ k : Fin N, h ≤ k.val → (s * τ) k = k) ↔ (∀ k : Fin N, h ≤ k.val → τ k = k) := by
        constructor
        · intro h1 k hk
          have h2 := h1 k hk
          rw [Perm.mul_apply] at h2
          apply s.injective; rw [h2, hs_fix k hk]
        · intro h1 k hk
          rw [Perm.mul_apply, h1 k hk, hs_fix k hk]
      by_cases hfix : ∀ k : Fin N, h ≤ k.val → τ k = k
      · have hfix' : ∀ k : Fin N, h ≤ k.val → (s * τ) k = k := hiff.mpr hfix
        have hs_sgn : Perm.sign s = -1 := Perm.sign_swap hab
        dsimp only [coeffA]
        rw [ite_eq_left hfix, ite_eq_left hfix', map_mul, hs_sgn]
        simp only [Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul]
        push_cast; ring
      · have hnot' : ¬ ∀ k : Fin N, h ≤ k.val → (s * τ) k = k := mt hiff.mp hfix
        dsimp only [coeffA]
        rw [ite_eq_right hfix, ite_eq_right hnot']
        simp
    -- `x = -x` in `ℂ` implies `x = 0`!
    have h2 : (2 : ℂ) * (∑ τ : Perm (Fin N), coeffA τ * tensorRep N d τ f w) = 0 := by
      linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  -- Step 2: On `V^μ`, at `T₀ = colMajorSYT μ.1`, every `τ` fixing `≥ h` acts by `sgn(τ)` on `e_{T₀}`!
  let T₀ : SYT μ.1 := colMajorSYT μ.1
  have hT₀_act : ∀ τ : Perm (Fin N), (∀ k : Fin N, h ≤ k.val → τ k = k) →
      ∀ T : SYT μ.1, yMatN μ τ T T₀ = if T = T₀ then ((Perm.sign τ : ℤ) : ℂ) else 0 := by
    intro τ hfix
    refine perm_on_prefix_induction hh_le (P := fun τ => ∀ T, yMatN μ τ T T₀ = if T = T₀ then ((Perm.sign τ : ℤ) : ℂ) else 0) ?_ ?_ τ hfix
    · intro T; rw [yMatN_one, map_one]; by_cases hT : T = T₀ <;> simp [hT, Matrix.one_apply]
    · intro i hi ρ ih T
      rw [yMatN_mul, Matrix.mul_apply]
      have hsum : ∑ V : SYT μ.1, yMatN μ (adjSwap i (by omega)) T V * yMatN μ ρ V T₀ =
          yMatN μ (adjSwap i (by omega)) T T₀ * ((Perm.sign ρ : ℤ) : ℂ) := by
        rw [Finset.sum_eq_single T₀ (fun V _ hV => by rw [ih V, ite_eq_right hV, mul_zero])
          (fun hn => (hn (Finset.mem_univ _)).elim), ih T₀, ite_eq_left rfl]
      rw [hsum]
      -- Compute `yMatN μ (adjSwap i) T T₀ = adjMat μ.1 i T T₀` (note `T₀.axialDist i = -1`!)
      have hiμ : i + 1 < μ.1.cells.card := by rw [μ.2]; omega
      have hmat : yMatN μ (adjSwap i (by omega)) = adjMat μ.1 i hiμ := by
        unfold yMatN adjSwap; rw [permCongr_swap]; exact yMat_adjSwap μ.1 i hiμ
      rw [hmat, ← adjMat_conjTranspose, Matrix.conjTranspose_apply, RCLike.star_def]
      have hd : T₀.axialDist i hiμ = -1 := by
        unfold SYT.axialDist SYT.content
        have hi_lt : i < height μ.1 := Nat.lt_of_succ_lt hi
        have hi_card : i < μ.1.cells.card := by omega
        rw [colMajorSYT_col_zero μ.1 ⟨i + 1, hiμ⟩ hi,
          colMajorSYT_col_zero μ.1 ⟨i, hi_card⟩ hi_lt]
        simp [cellContent]
      have hnot2 : ¬ 2 ≤ |T₀.axialDist i hiμ| := by rw [hd]; decide
      have hsign : ((Perm.sign (adjSwap i (by omega) * ρ) : ℤ) : ℂ) = -((Perm.sign ρ : ℤ) : ℂ) := by
        rw [map_mul, adjSwap, Perm.sign_swap (by intro e; have := congrArg Fin.val e; dsimp at this; omega)]
        simp
      by_cases hT : T = T₀
      · subst hT; rw [adjMat_apply_self, hd, ite_eq_left rfl, hsign]; norm_num
      · rw [adjMat_apply_other μ.1 i hiμ T₀ T hT (fun he => hnot2 ((SYT.swapAdj_iff_equiv T₀ T hiμ).mpr he).1),
          map_zero, zero_mul, ite_eq_right hT]
  have hdiag_pos : (∑ τ : Perm (Fin N), coeffA τ • yMatN μ τ) T₀ T₀ ≠ 0 := by
    rw [Matrix.sum_apply]
    simp_rw [Matrix.smul_apply, smul_eq_mul]
    have hpt : ∀ τ : Perm (Fin N), coeffA τ * yMatN μ τ T₀ T₀ =
        if ∀ k : Fin N, h ≤ k.val → τ k = k then 1 else 0 := by
      intro τ
      by_cases hfix : ∀ k : Fin N, h ≤ k.val → τ k = k
      · dsimp only [coeffA]
        rw [ite_eq_left hfix, ite_eq_left hfix, hT₀_act τ hfix T₀, ite_eq_left rfl]
        rcases Int.units_eq_one_or (Perm.sign τ) with hs | hs
        · simp [hs]
        · simp only [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]; norm_num
      · dsimp only [coeffA]
        rw [ite_eq_right hfix, ite_eq_right hfix, zero_mul]
    simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_pos : 0 < (Finset.univ.filter fun τ : Perm (Fin N) => ∀ k : Fin N, h ≤ k.val → τ k = k).card :=
      Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩
    exact Nat.cast_ne_zero.mpr hcard_pos.ne'
  -- Step 3: Sandwich `hA_zero` gives `centralIdem = 0`, contradiction!
  apply hne
  rw [centralIdem_eq_sum_matrixUnit]
  refine Finset.sum_eq_zero fun T _ => ?_
  have hs := matrixUnit_sandwich (tensorRep N d) μ T T₀ coeffA
  rw [hA_zero, mul_zero, zero_mul] at hs
  exact (smul_eq_zero.mp hs.symm).resolve_left hdiag_pos

/-! ## Fact C: Reverse equivariant embedding when `height μ ≤ d` -/

/-- Monotone row-index word associated to `rowMajorSYT μ.1` when `height μ.1 ≤ d`. -/
def rowWord {N d : ℕ} (μ : YDiag N) (hd : height μ.1 ≤ d) : Fin N → Fin d := fun k =>
  ⟨((rowMajorSYT μ.1).pos (finCongr μ.2.symm k)).1,
    lt_of_lt_of_le (μ.1.mem_iff_lt_colLen.mp
      (μ.1.up_left_mem le_rfl (Nat.zero_le _) ((rowMajorSYT μ.1).pos_mem _))) hd⟩

theorem rowWord_mono {N d : ℕ} {μ : YDiag N} (hd : height μ.1 ≤ d) :
    Monotone (rowWord μ hd) := by
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · change ((rowMajorSYT μ.1).pos (finCongr μ.2.symm a)).1 ≤ ((rowMajorSYT μ.1).pos (finCongr μ.2.symm b)).1
    have hpair := Finset.pairwise_sort μ.1.cells lexLe
    have h1 := List.pairwise_iff_getElem.mp hpair a.val b.val
      (by rw [Finset.length_sort, μ.2]; exact a.isLt)
      (by rw [Finset.length_sort, μ.2]; exact b.isLt)
      (Fin.lt_def.mp hlt)
    change lexLe ((rowMajorSYT μ.1).pos (finCongr μ.2.symm a)) ((rowMajorSYT μ.1).pos (finCongr μ.2.symm b)) at h1
    unfold lexLe at h1
    rcases h1 with h | ⟨h, _⟩ <;> omega

/-- Any permutation stabilizing a monotone function `w : Fin N → Fin d` is generated by
adjacent transpositions `adjSwap i` with `w i = w (i + 1)`. -/
theorem perm_stab_monotone_induction {N d : ℕ} {w : Fin N → Fin d} (hw : Monotone w)
    {P : Perm (Fin N) → Prop} (hone : P 1)
    (hstep : ∀ i (hi : i + 1 < N), w ⟨i, by omega⟩ = w ⟨i + 1, hi⟩ →
      ∀ σ : Perm (Fin N), P σ → P (adjSwap i hi * σ)) :
    ∀ σ : Perm (Fin N), w ∘ σ = w → P σ := by
  -- Induction on inversion count `inv(σ) = |{(a, b) : a < b ∧ σ b < σ a}|`!
  intro σ hstab
  let invCount (ρ : Perm (Fin N)) :=
    (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2 ∧ ρ p.2 < ρ p.1).card
  induction hn : invCount σ using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
    by_cases h0 : n = 0
    · -- Zero inversions means `σ` is strictly increasing, hence `σ = 1`!
      have hinc : StrictMono σ := by
        intro a b hab
        by_contra hle
        have hlt : σ b < σ a := lt_of_le_of_ne (not_lt.mp hle) (fun e => ne_of_lt hab (σ.injective e.symm))
        have hpos : 0 < invCount σ :=
          Finset.card_pos.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hlt⟩⟩
        omega
      have h1 : σ = 1 := by
        ext k
        have hval : ∀ m (hm : m < N), (σ ⟨m, hm⟩).val = m := by
          intro m
          induction m using Nat.strong_induction_on with
          | _ m ihm =>
            intro hm
            have hge : m ≤ (σ ⟨m, hm⟩).val := by
              by_contra hlt
              let r := (σ ⟨m, hm⟩).val
              have h1 := ihm r (by omega) (by omega)
              have h2 : σ ⟨m, hm⟩ = σ ⟨r, by omega⟩ := Fin.ext (by simpa [r] using h1.symm)
              have := congrArg Fin.val (σ.injective h2); dsimp [r] at this; omega
            have hle : (σ ⟨m, hm⟩).val ≤ m := by
              by_contra hgt
              let j := σ⁻¹ ⟨m, hm⟩
              have hj : σ j = ⟨m, hm⟩ := σ.apply_symm_apply _
              have hjm : j.val < m := by
                by_contra hjge
                rcases eq_or_lt_of_le (not_lt.mp hjge) with heq | hlt
                · have : j = ⟨m, hm⟩ := Fin.ext heq.symm
                  rw [this] at hj; have := congrArg Fin.val hj; dsimp at this; omega
                · have := hinc (a := ⟨m, hm⟩) (b := j) (Fin.lt_def.mpr hlt)
                  rw [hj] at this; have := Fin.lt_def.mp this; dsimp at this; omega
              have := ihm j.val hjm j.isLt
              rw [show (⟨j.val, j.isLt⟩ : Fin N) = j from Fin.eta j j.isLt, hj] at this
              dsimp at this; omega
            omega
        exact hval k.val k.isLt
      rwa [h1]
    · -- `invCount σ > 0` implies `invCount σ⁻¹ = invCount σ > 0`, so there exists `i` with `σ⁻¹ (i + 1) < σ⁻¹ i`!
      have hinv_eq : invCount σ⁻¹ = invCount σ := by
        refine Finset.card_bij (fun p _ => (σ⁻¹ p.2, σ⁻¹ p.1)) ?_ ?_ ?_
        · intro ⟨a, b⟩ h
          obtain ⟨hab, hba⟩ := (Finset.mem_filter.mp h).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba, by simpa using hab⟩
        · intro p _ q _ heq
          exact Prod.ext (σ⁻¹.injective (Prod.mk.inj heq).2) (σ⁻¹.injective (Prod.mk.inj heq).1)
        · intro ⟨a, b⟩ h
          obtain ⟨hab, hba⟩ := (Finset.mem_filter.mp h).2
          exact ⟨(σ b, σ a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba, by simpa using hab⟩, by simp⟩
      have hex : ∃ (i : ℕ) (hi : i + 1 < N), σ⁻¹ ⟨i + 1, hi⟩ < σ⁻¹ ⟨i, by omega⟩ := by
        by_contra hall
        push Not at hall
        have hinc : ∀ a b : Fin N, a < b → σ⁻¹ a < σ⁻¹ b := by
          intro a b hab
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hab)
          induction k generalizing b with
          | zero =>
            have hbe : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by omega)
            rw [hbe]
            exact lt_of_le_of_ne (hall a.val (by omega))
              (fun e => by have := congrArg Fin.val (σ⁻¹.injective e); dsimp at this; omega)
          | succ k ihk =>
            let mid : Fin N := ⟨a.val + k + 1, by omega⟩
            have h1 := ihk mid (by simp [mid, Fin.lt_def]) (by dsimp [mid])
            have h2 : σ⁻¹ mid < σ⁻¹ b := by
              have hmid_lt : mid.val + 1 < N := by dsimp [mid]; have := b.isLt; omega
              have hbe : b = ⟨mid.val + 1, hmid_lt⟩ := Fin.ext (by dsimp [mid]; omega)
              rw [hbe]
              exact lt_of_le_of_ne (hall mid.val hmid_lt)
                (fun e => by have := congrArg Fin.val (σ⁻¹.injective e); dsimp [mid] at this; omega)
            exact lt_trans h1 h2
        obtain ⟨⟨a, b⟩, hmem⟩ := Finset.card_pos.mp (by omega : 0 < invCount σ⁻¹)
        obtain ⟨hab, hba⟩ := (Finset.mem_filter.mp hmem).2
        exact not_lt_of_gt (hinc a b hab) hba
      obtain ⟨i, hi, hlt⟩ := hex
      have hstab_inv : w ∘ (σ⁻¹ : Perm (Fin N)) = w := by
        funext k
        have := congrFun hstab (σ⁻¹ k)
        simpa [Function.comp_apply] using this.symm
      have hweq : w ⟨i, by omega⟩ = w ⟨i + 1, hi⟩ := by
        have h1 : w ⟨i, by omega⟩ ≤ w ⟨i + 1, hi⟩ := hw (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
        have h2 : w (σ⁻¹ ⟨i + 1, hi⟩) ≤ w (σ⁻¹ ⟨i, by omega⟩) := hw (le_of_lt hlt)
        have ha : w (σ⁻¹ ⟨i, by omega⟩) = w ⟨i, by omega⟩ := congrFun hstab_inv ⟨i, by omega⟩
        have hb : w (σ⁻¹ ⟨i + 1, hi⟩) = w ⟨i + 1, hi⟩ := congrFun hstab_inv ⟨i + 1, hi⟩
        rw [ha, hb] at h2
        exact le_antisymm h1 h2
      let s := adjSwap i hi
      let ρ := s * σ
      have hρ_stab : w ∘ ρ = w := by
        funext k
        have hs : w ∘ s = w := by
          funext x
          unfold s adjSwap
          by_cases h1 : x = ⟨i, by omega⟩
          · subst h1; simp [hweq]
          · by_cases h2 : x = ⟨i + 1, hi⟩
            · subst h2; simp [hweq]
            · simp [swap_apply_of_ne_of_ne h1 h2]
        have hs_k : w (s (σ k)) = w (σ k) := congrFun hs (σ k)
        change w (s (σ k)) = w k
        rw [hs_k]
        exact congrFun hstab k
      have hdec : invCount ρ < invCount σ := by
        have hinv_ρ : invCount ρ = invCount ρ⁻¹ := by
          refine (Finset.card_bij (fun p _ => (ρ⁻¹ p.2, ρ⁻¹ p.1)) ?_ ?_ ?_).symm
          · intro ⟨a, b⟩ h
            obtain ⟨hab, hba⟩ := (Finset.mem_filter.mp h).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba, by simpa using hab⟩
          · intro p _ q _ heq
            exact Prod.ext (ρ⁻¹.injective (Prod.mk.inj heq).2) (ρ⁻¹.injective (Prod.mk.inj heq).1)
          · intro ⟨a, b⟩ h
            obtain ⟨hab, hba⟩ := (Finset.mem_filter.mp h).2
            exact ⟨(ρ b, ρ a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba, by simpa using hab⟩, by simp⟩
        rw [hinv_ρ, ← hinv_eq]
        -- Note `ρ⁻¹ = σ⁻¹ * s` swaps adjacent positions `i, i+1` of `σ⁻¹`, decreasing its inversions!
        have hρinv : ρ⁻¹ = σ⁻¹ * s := by simp [ρ, s, adjSwap, _root_.mul_inv_rev]
        let invSet (π : Perm (Fin N)) :=
          Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2 ∧ π p.2 < π p.1
        have hmiss : (⟨i, by omega⟩, ⟨i + 1, hi⟩) ∈ invSet σ⁻¹ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.lt_def], hlt⟩
        have hle : (invSet ρ⁻¹).card ≤ ((invSet σ⁻¹).erase (⟨i, by omega⟩, ⟨i + 1, hi⟩)).card := by
          refine Finset.card_le_card_of_injOn (fun p => (s p.1, s p.2)) ?_ ?_
          · intro ⟨a, b⟩ hab
            obtain ⟨hplt, hrev⟩ := (Finset.mem_filter.mp hab).2
            rw [hρinv, Perm.mul_apply, Perm.mul_apply] at hrev
            have hne_pair : ¬ (a = ⟨i, by omega⟩ ∧ b = ⟨i + 1, hi⟩) := by
              rintro ⟨ha, hb⟩
              rw [ha, hb] at hrev
              simp only [s, adjSwap, swap_apply_left, swap_apply_right] at hrev
              exact not_lt_of_gt hlt hrev
            have hsp_lt : s a < s b := by
              have hv : a.val < b.val := Fin.lt_def.mp hplt
              let p0 : Fin N := ⟨i, by omega⟩
              let p1 : Fin N := ⟨i + 1, hi⟩
              change swap p0 p1 a < swap p0 p1 b
              by_cases ha1 : a = p0
              · rw [ha1, swap_apply_left]
                have hav : a.val = i := congrArg Fin.val ha1
                have hb1 : b ≠ p0 := fun e => by have := congrArg Fin.val e; dsimp [p0] at this; omega
                have hb2 : b ≠ p1 := fun e => hne_pair ⟨ha1, e⟩
                rw [swap_apply_of_ne_of_ne hb1 hb2]
                have hbv2 : b.val ≠ i + 1 := fun e => hb2 (Fin.ext e)
                exact Fin.lt_def.mpr (by dsimp [p1]; omega)
              · by_cases ha2 : a = p1
                · rw [ha2, swap_apply_right]
                  have hav : a.val = i + 1 := congrArg Fin.val ha2
                  have hb1 : b ≠ p0 := fun e => by have := congrArg Fin.val e; dsimp [p0] at this; omega
                  have hb2 : b ≠ p1 := fun e => by have := congrArg Fin.val e; dsimp [p1] at this; omega
                  rw [swap_apply_of_ne_of_ne hb1 hb2]
                  exact Fin.lt_def.mpr (by dsimp [p0]; omega)
                · rw [swap_apply_of_ne_of_ne ha1 ha2]
                  have hav1 : a.val ≠ i := fun e => ha1 (Fin.ext e)
                  have hav2 : a.val ≠ i + 1 := fun e => ha2 (Fin.ext e)
                  by_cases hb1 : b = p0
                  · rw [hb1, swap_apply_left]
                    have hbv : b.val = i := congrArg Fin.val hb1
                    exact Fin.lt_def.mpr (by dsimp [p1]; omega)
                  · by_cases hb2 : b = p1
                    · rw [hb2, swap_apply_right]
                      have hbv : b.val = i + 1 := congrArg Fin.val hb2
                      exact Fin.lt_def.mpr (by dsimp [p0]; omega)
                    · rw [swap_apply_of_ne_of_ne hb1 hb2]; exact hplt
            have hne_img : (s a, s b) ≠ (⟨i, by omega⟩, ⟨i + 1, hi⟩) := by
              rintro heq
              have ha : a = ⟨i + 1, hi⟩ := s.injective (by rw [(Prod.mk.inj heq).1]; simp [s, adjSwap])
              have hb : b = ⟨i, by omega⟩ := s.injective (by rw [(Prod.mk.inj heq).2]; simp [s, adjSwap])
              have := Fin.lt_def.mp hplt; rw [ha, hb] at this; dsimp at this; omega
            exact Finset.mem_erase.mpr ⟨hne_img, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp_lt, hrev⟩⟩
          · intro p _ q _ heq
            exact Prod.ext (s.injective (Prod.mk.inj heq).1) (s.injective (Prod.mk.inj heq).2)
        have hlt_card := Finset.card_erase_lt_of_mem hmiss
        exact lt_of_le_of_lt hle hlt_card
      have hPρ : P ρ := ih (invCount ρ) (by omega) ρ hρ_stab rfl
      have hσ_eq : σ = s * ρ := by simp [ρ, s, adjSwap, ← mul_assoc]
      rw [hσ_eq]
      exact hstep i hi hweq ρ hPρ

/-- **Fact C (Reverse equivariant embedding)**:
if `height μ.1 ≤ d`, there exists an injective `S_N`-equivariant linear map
`embed : (SYT μ.1 → ℂ) →ₗ[ℂ] ((Fin N → Fin d) → ℂ)` intertwining `yMatN μ` and `tensorRep N d`. -/
theorem exists_embed_on_rows {N d : ℕ} (μ : YDiag N) (hd : height μ.1 ≤ d) :
    ∃ Φ : (SYT μ.1 → ℂ) →ₗ[ℂ] ((Fin N → Fin d) → ℂ),
      Function.Injective Φ ∧
      (∀ (σ : Perm (Fin N)) (v : SYT μ.1 → ℂ),
        Φ (yMatN μ σ *ᵥ v) = tensorRep N d σ (Φ v)) ∧
      ∀ v w, Φ v w ≠ 0 → ∃ σ : Perm (Fin N), rowWord μ hd ∘ σ = w := by
  let T₀ : SYT μ.1 := rowMajorSYT μ.1
  let w₀ : Fin N → Fin d := rowWord μ hd
  have hT₀_stab : ∀ τ : Perm (Fin N), w₀ ∘ τ = w₀ →
      ∀ T : SYT μ.1, yMatN μ τ T T₀ = if T = T₀ then 1 else 0 := by
    intro τ hstab
    refine perm_stab_monotone_induction (rowWord_mono hd)
      (P := fun τ => ∀ T, yMatN μ τ T T₀ = if T = T₀ then 1 else 0)
      (fun T => by rw [yMatN_one]; by_cases hT : T = T₀ <;> simp [hT, Matrix.one_apply])
      (fun i hi hweq ρ ih T => ?_) τ hstab
    rw [yMatN_mul, Matrix.mul_apply]
    rw [Finset.sum_eq_single T₀ (fun V _ hV => by rw [ih V, if_neg hV, mul_zero])
      (fun hn => (hn (Finset.mem_univ _)).elim), ih T₀, if_pos rfl, mul_one]
    have hiμ : i + 1 < μ.1.cells.card := by rw [μ.2]; omega
    have hmat : yMatN μ (adjSwap i hi) = adjMat μ.1 i hiμ := by
      unfold yMatN adjSwap; rw [permCongr_swap]; exact yMat_adjSwap μ.1 i hiμ
    rw [hmat, ← adjMat_conjTranspose, Matrix.conjTranspose_apply, RCLike.star_def]
    -- Since `w₀ i = w₀ (i + 1)`, `pos i` and `pos (i + 1)` are in the SAME ROW of `T₀`, so `axialDist = +1`!
    have hreq : (T₀.pos ⟨i, by omega⟩).1 = (T₀.pos ⟨i + 1, hiμ⟩).1 := congrArg Fin.val hweq
    have hceq : (T₀.pos ⟨i, by omega⟩).2 + 1 = (T₀.pos ⟨i + 1, hiμ⟩).2 := by
      have hclt : (T₀.pos ⟨i, by omega⟩).2 < (T₀.pos ⟨i + 1, hiμ⟩).2 := by
        rcases lt_trichotomy (T₀.pos ⟨i, by omega⟩).2 (T₀.pos ⟨i + 1, hiμ⟩).2 with h | h | h
        · exact h
        · exact absurd (T₀.pos_injective (Prod.ext hreq h))
            (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
        · have hlt := T₀.pos_row_mono hreq.symm h
          have hv := Fin.lt_def.mp hlt; dsimp at hv; omega
      by_contra hne
      have hlt2 : (T₀.pos ⟨i, by omega⟩).2 + 1 < (T₀.pos ⟨i + 1, hiμ⟩).2 := by omega
      have hmid : ((T₀.pos ⟨i, by omega⟩).1, (T₀.pos ⟨i, by omega⟩).2 + 1) ∈ μ.1 :=
        μ.1.up_left_mem (le_of_eq hreq) (le_of_lt hlt2) (T₀.pos_mem ⟨i + 1, hiμ⟩)
      let m := T₀.toEquiv.symm ⟨((T₀.pos ⟨i, by omega⟩).1, (T₀.pos ⟨i, by omega⟩).2 + 1),
        (YoungDiagram.mem_cells _).mpr hmid⟩
      have hm : T₀.pos m = ((T₀.pos ⟨i, by omega⟩).1, (T₀.pos ⟨i, by omega⟩).2 + 1) := by
        dsimp only [m, SYT.pos]; rw [Equiv.apply_symm_apply]
      have h1 : (⟨i, by omega⟩ : Fin μ.1.cells.card) < m :=
        T₀.pos_row_mono (by rw [hm]) (by rw [hm]; dsimp; omega)
      have h2 : m < ⟨i + 1, hiμ⟩ :=
        T₀.pos_row_mono (by rw [hm, hreq]) (by rw [hm]; dsimp; exact hlt2)
      have h1v : i < m.val := Fin.lt_def.mp h1
      have h2v : m.val < i + 1 := Fin.lt_def.mp h2
      omega
    have hd1 : T₀.axialDist i hiμ = 1 := by
      unfold SYT.axialDist SYT.content cellContent; rw [hreq, ← hceq]; omega
    have hnot2 : ¬ 2 ≤ |T₀.axialDist i hiμ| := by rw [hd1]; decide
    by_cases hT : T = T₀
    · subst hT; rw [adjMat_apply_self, hd1, ite_eq_left rfl]; simp
    · rw [adjMat_apply_other μ.1 i hiμ T₀ T hT (fun he => hnot2 ((SYT.swapAdj_iff_equiv T₀ T hiμ).mpr he).1),
        map_zero, ite_eq_right hT]
  -- Define `Φ v w := ∑ σ : Perm (Fin N), if w₀ ∘ σ = w then ∑ T, yMatN μ σ T₀ T * v T else 0`!
  let Φ : (SYT μ.1 → ℂ) →ₗ[ℂ] ((Fin N → Fin d) → ℂ) :=
    { toFun := fun v w => ∑ σ : Perm (Fin N), if w₀ ∘ σ = w then (yMatN μ σ *ᵥ v) T₀ else 0
      map_add' := fun u v => by
        funext w; simp only [Pi.add_apply, Matrix.mulVec_add, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp
      map_smul' := fun c v => by
        funext w; simp only [Pi.smul_apply, RingHom.id_apply, Matrix.mulVec_smul, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp }
  have hequiv : ∀ (τ : Perm (Fin N)) (v : SYT μ.1 → ℂ),
      Φ (yMatN μ τ *ᵥ v) = tensorRep N d τ (Φ v) := by
    intro τ v
    funext w
    change (∑ σ : Perm (Fin N), if w₀ ∘ σ = w then (yMatN μ σ *ᵥ (yMatN μ τ *ᵥ v)) T₀ else 0) =
      ∑ σ : Perm (Fin N), if w₀ ∘ σ = w ∘ τ then (yMatN μ σ *ᵥ v) T₀ else 0
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
    change (if w₀ ∘ σ = w then (yMatN μ σ *ᵥ (yMatN μ τ *ᵥ v)) T₀ else 0) =
      if w₀ ∘ (σ * τ) = w ∘ τ then (yMatN μ (σ * τ) *ᵥ v) T₀ else 0
    rw [Matrix.mulVec_mulVec, ← yMatN_mul]
    have hiff : (w₀ ∘ σ = w) ↔ (w₀ ∘ (σ * τ) = w ∘ τ) := by
      constructor
      · intro h; funext k; exact congrFun h (τ k)
      · intro h; funext k; simpa [Function.comp_apply, Perm.mul_apply] using congrFun h (τ⁻¹ k)
    simp only [hiff]
  -- Prove injectivity via Schur's Lemma on the Gram matrix `G T U = ∑_w conj (Φ e_T w) * Φ e_U w`!
  let eBasis : SYT μ.1 → (SYT μ.1 → ℂ) := fun T U => if U = T then 1 else 0
  let G : Matrix (SYT μ.1) (SYT μ.1) ℂ := fun T U =>
    ∑ w : Fin N → Fin d, conj (Φ (eBasis T) w) * Φ (eBasis U) w
  have hΦ_expand : ∀ (v : SYT μ.1 → ℂ) (w : Fin N → Fin d),
      Φ v w = ∑ T : SYT μ.1, v T * Φ (eBasis T) w := by
    intro v w
    have hv : v = ∑ T : SYT μ.1, v T • eBasis T := by
      funext U; simp [eBasis]
    conv_lhs => rw [hv, map_sum]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hG_quad : ∀ v : SYT μ.1 → ℂ,
      ∑ w : Fin N → Fin d, conj (Φ v w) * Φ v w = ∑ T, ∑ U, conj (v T) * G T U * v U := by
    intro v
    simp_rw [hΦ_expand v, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    unfold G
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => by ring
  have hG_int : ∀ τ : Perm (Fin N), yMatN μ τ * G = G * yMatN μ τ := by
    intro τ
    -- Unitarily invariant quadratic form `⟨Φ (U v), Φ (U v)⟩ = ⟨Φ v, Φ v⟩` implies `Uᴴ G U = G`!
    have hunit : ∀ T U : SYT μ.1, ((yMatN μ τ)ᴴ * G * yMatN μ τ) T U = G T U := by
      intro T U
      have h1 : ∀ u v : SYT μ.1 → ℂ,
          ∑ w : Fin N → Fin d, conj (Φ (yMatN μ τ *ᵥ u) w) * Φ (yMatN μ τ *ᵥ v) w =
          ∑ w : Fin N → Fin d, conj (Φ u w) * Φ v w := by
        intro u v
        rw [hequiv τ u, hequiv τ v]
        let sh : Perm (Fin N → Fin d) :=
          { toFun := fun w => w ∘ τ
            invFun := fun w => w ∘ (τ⁻¹ : Perm (Fin N))
            left_inv := fun w => by funext k; simp [Function.comp_apply]
            right_inv := fun w => by funext k; simp [Function.comp_apply] }
        exact Fintype.sum_equiv sh _ _ fun _ => rfl
      have hL := h1 (eBasis T) (eBasis U)
      simp_rw [hΦ_expand (yMatN μ τ *ᵥ eBasis T), hΦ_expand (yMatN μ τ *ᵥ eBasis U)] at hL
      have hmul_e : ∀ (X : SYT μ.1) (V : SYT μ.1), (yMatN μ τ *ᵥ eBasis X) V = yMatN μ τ V X := by
        intro X V
        simp [Matrix.mulVec, dotProduct, eBasis]
      simp_rw [hmul_e] at hL
      change ((yMatN μ τ)ᴴ * G * yMatN μ τ) T U = ∑ w : Fin N → Fin d, conj (Φ (eBasis T) w) * Φ (eBasis U) w
      rw [← hL, Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Finset.sum_mul, Matrix.conjTranspose_apply, RCLike.star_def,
        map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => ?_
      unfold G
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => by ring
    have hconj : (yMatN μ τ)ᴴ * G * yMatN μ τ = G := by ext T U; exact hunit T U
    calc
      yMatN μ τ * G = yMatN μ τ * ((yMatN μ τ)ᴴ * G * yMatN μ τ) := by rw [hconj]
      _ = (yMatN μ τ * (yMatN μ τ)ᴴ) * G * yMatN μ τ := by simp [Matrix.mul_assoc]
      _ = G * yMatN μ τ := by rw [yMatN_unitary_right, Matrix.one_mul]
  obtain ⟨c, hc⟩ := intertwiner_eq_smul_one μ G hG_int
  have hPhi_T0 : Φ (eBasis T₀) w₀ ≠ 0 := by
    change (∑ σ : Perm (Fin N), if w₀ ∘ σ = w₀ then (yMatN μ σ *ᵥ eBasis T₀) T₀ else 0) ≠ 0
    have hpt : ∀ σ : Perm (Fin N),
        (if w₀ ∘ σ = w₀ then (yMatN μ σ *ᵥ eBasis T₀) T₀ else 0) =
        if w₀ ∘ σ = w₀ then 1 else 0 := by
      intro σ
      by_cases h : w₀ ∘ σ = w₀
      · rw [if_pos h, if_pos h]
        have hm : (yMatN μ σ *ᵥ eBasis T₀) T₀ = yMatN μ σ T₀ T₀ := by
          simp [Matrix.mulVec, dotProduct, eBasis]
        rw [hm, hT₀_stab σ h T₀, if_pos rfl]
      · rw [if_neg h, if_neg h]
    simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hpos : 0 < (Finset.univ.filter fun σ : Perm (Fin N) => w₀ ∘ σ = w₀).card :=
      Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hc_ne : c ≠ 0 := by
    have hGT0 : G T₀ T₀ = c := by rw [hc, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [← hGT0]
    intro h0
    have hre : (G T₀ T₀).re = 0 := by rw [h0]; rfl
    unfold G at hre
    rw [Complex.re_sum] at hre
    have hnn : ∀ w : Fin N → Fin d, 0 ≤ (conj (Φ (eBasis T₀) w) * Φ (eBasis T₀) w).re := fun w => by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => hnn w).mp hre w₀ (Finset.mem_univ _)
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_zero] at hzero
    exact hPhi_T0 hzero
  refine ⟨Φ, ?_, hequiv, ?_⟩
  case refine_2 =>
    intro v w hw
    by_contra! h
    apply hw
    exact Finset.sum_eq_zero fun σ _ => ite_eq_right (h σ)
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hq := hG_quad v
  rw [hv] at hq
  simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero] at hq
  rw [hc] at hq
  have hsum : ∑ T : SYT μ.1, ∑ U : SYT μ.1, conj (v T) * (c • (1 : Matrix (SYT μ.1) (SYT μ.1) ℂ)) T U * v U =
      c * ∑ T : SYT μ.1, conj (v T) * v T := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_eq_single T (fun U _ hU => by simp [Ne.symm hU, Matrix.one_apply]) (fun hn => (hn (Finset.mem_univ _)).elim)]
    simp [Matrix.one_apply]; ring
  rw [hsum] at hq
  have hzero_sum : ∑ T : SYT μ.1, conj (v T) * v T = 0 :=
    (mul_eq_zero.mp hq.symm).resolve_left hc_ne
  have hre : ∑ T : SYT μ.1, (conj (v T) * v T).re = 0 := by
    rw [← Complex.re_sum, hzero_sum]; rfl
  funext T
  have hnn : ∀ U : SYT μ.1, 0 ≤ (conj (v U) * v U).re := fun U => by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _
  have hT0 := (Finset.sum_eq_zero_iff_of_nonneg fun U _ => hnn U).mp hre T (Finset.mem_univ _)
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_zero] at hT0
  exact hT0

theorem exists_embed_of_height_le {N d : ℕ} (μ : YDiag N) (hd : height μ.1 ≤ d) :
    ∃ Φ : (SYT μ.1 → ℂ) →ₗ[ℂ] ((Fin N → Fin d) → ℂ),
      Function.Injective Φ ∧
      ∀ (σ : Perm (Fin N)) (v : SYT μ.1 → ℂ),
        Φ (yMatN μ σ *ᵥ v) = tensorRep N d σ (Φ v) := by
  obtain ⟨Φ,hΦ,he,_⟩ := exists_embed_on_rows μ hd
  exact ⟨Φ,hΦ,he⟩

/-! ## Star-Square Identity and Subset Star-Sum Operator Norm Bound -/

/-- Jucys-Murphy diagonalization with positions indexed by the ambient size. -/
theorem prefix_star_diagonal {N : ℕ} (μ : YDiag N) : ∀ k : Fin N,
    (∑ j ∈ Finset.univ.filter (fun j : Fin N => j < k), yMatN μ (Equiv.swap j k)) =
    Matrix.diagonal (fun T : SYT μ.1 => (T.content (finCongr μ.2.symm k) : ℂ)) := by
  intro k
  have heq : (∑ j ∈ Finset.univ.filter (fun j : Fin N => j < k), yMatN μ (Equiv.swap j k)) =
      jmMat μ.1 k.val (by rw [μ.2]; exact k.isLt) := by
    unfold jmMat yMatN
    refine Finset.sum_bij (fun j hj => ⟨j.val, Fin.lt_def.mp (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin k.val → ℕ) h)
    · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr j.isLt⟩, rfl⟩
    · intro j _; rw [permCongr_swap]; rfl
  rw [heq, jmMat_eq_diagonal]; rfl

/-- Exact star-square matrix identity on `V^μ`:
`∑_t (∑_{v ≠ t} yMatN μ (swap t v))² = (3 * contentSqSum μ - N.choose 2) • 1`. -/
theorem sum_star_sq_eq {N : ℕ} (μ : YDiag N) :
    ∑ t : Fin N, (∑ v ∈ Finset.univ.erase t, yMatN μ (Equiv.swap t v)) ^ 2 =
      ((3 * contentSqSum μ.1 - (N.choose 2 : ℤ) : ℤ) : ℂ) •
        (1 : Matrix (SYT μ.1) (SYT μ.1) ℂ) := by
  -- Step 1: Sum of squares of Jucys-Murphy elements equals `contentSqSum μ • 1`!
  have hJM_sq : ∑ k : Fin N,
      (∑ j ∈ Finset.univ.filter (fun j : Fin N => j < k), yMatN μ (Equiv.swap j k)) ^ 2 =
      ((contentSqSum μ.1 : ℤ) : ℂ) • (1 : Matrix (SYT μ.1) (SYT μ.1) ℂ) := by
    simp_rw [prefix_star_diagonal, sq, Matrix.diagonal_mul_diagonal]
    ext T U
    rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hTU : T = U
    · subst hTU
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_one, ← sq]
      unfold contentSqSum
      rw [Int.cast_sum]
      refine (Fintype.sum_equiv ((finCongr μ.2.symm).trans T.toEquiv)
        (fun k => (T.content (finCongr μ.2.symm k) : ℂ) ^ 2)
        (fun x : ↥μ.1.cells => ((cellContent x.1 : ℂ) ^ 2)) fun k => by
        simp [SYT.content, SYT.pos]).trans ?_
      simp_rw [Int.cast_pow]
      exact Finset.sum_attach μ.1.cells fun x => ((cellContent x : ℂ) ^ 2)
    · simp [hTU]
  -- Step 2: Expand `∑_k L_k² = C(N, 2) • 1 + S₃` and `∑_t J_t² = N(N-1) • 1 + 3 S₃`!
  -- Here `S₃` is the sum over all ordered triples `(a, b, c)` of distinct elements with `max(a,b) < c`,
  -- wait: `∑_{c} ∑_{a < c} ∑_{b < c, b ≠ a} (a c)(b c)`!
  -- Note every ordered triple `(t, u, v)` of distinct elements gives `(t u)(t v)` = 3-cycle `(t v u)`,
  -- which has a UNIQUE cyclic rotation putting `max(t, u, v)` first!
  let T3 : Finset (Fin N × Fin N × Fin N) :=
    Finset.univ.filter fun x => x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2
  let M3 : Finset (Fin N × Fin N × Fin N) :=
    T3.filter fun x => x.2.1 < x.1 ∧ x.2.2 < x.1
  have hcyc_eq : ∀ x ∈ T3,
      yMatN μ (Equiv.swap x.1 x.2.1 * Equiv.swap x.1 x.2.2) =
      yMatN μ (Equiv.swap x.2.2 x.1 * Equiv.swap x.2.2 x.2.1) := by
    intro ⟨a, b, c⟩ hx
    obtain ⟨hab, hac, hbc⟩ := (Finset.mem_filter.mp hx).2
    congr 1
    ext z
    simp only [Perm.mul_apply, Equiv.swap_apply_def]
    by_cases h1 : z = a <;> by_cases h2 : z = b <;> by_cases h3 : z = c <;>
      simp [h1, h2, h3, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  have hrot3 : ∑ x ∈ T3, yMatN μ (Equiv.swap x.1 x.2.1 * Equiv.swap x.1 x.2.2) =
      (3 : ℂ) • ∑ x ∈ M3, yMatN μ (Equiv.swap x.1 x.2.1 * Equiv.swap x.1 x.2.2) := by
    -- Partition `T3` into 3 disjoint sets according to which of `x.1, x.2.1, x.2.2` is the maximum!
    let A1 := T3.filter fun x => x.2.1 < x.1 ∧ x.2.2 < x.1
    let A2 := T3.filter fun x => x.1 < x.2.1 ∧ x.2.2 < x.2.1
    let A3 := T3.filter fun x => x.1 < x.2.2 ∧ x.2.1 < x.2.2
    have hunion : T3 = A1 ∪ A2 ∪ A3 := by
      ext ⟨a, b, c⟩
      simp only [A1, A2, A3, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        obtain ⟨hab, hac, hbc⟩ := (Finset.mem_filter.mp hx).2
        rcases lt_or_gt_of_ne hab with h1 | h1
        · rcases lt_or_gt_of_ne hbc with h2 | h2
          · exact Or.inr ⟨hx, lt_trans h1 h2, h2⟩
          · exact Or.inl (Or.inr ⟨hx, h1, h2⟩)
        · rcases lt_or_gt_of_ne hac with h2 | h2
          · exact Or.inr ⟨hx, h2, lt_trans h1 h2⟩
          · exact Or.inl (Or.inl ⟨hx, h1, h2⟩)
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd12 : Disjoint A1 A2 := Finset.disjoint_left.mpr fun x h1 h2 =>
      lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have hd123 : Disjoint (A1 ∪ A2) A3 := Finset.disjoint_left.mpr fun x h1 h3 => by
      rcases Finset.mem_union.mp h1 with h1 | h2
      · exact lt_asymm (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h3).2.1
      · exact lt_asymm (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h3).2.2
    have hsum2 : ∑ x ∈ A2, yMatN μ (Equiv.swap x.1 x.2.1 * Equiv.swap x.1 x.2.2) =
        ∑ x ∈ M3, yMatN μ (Equiv.swap x.1 x.2.1 * Equiv.swap x.1 x.2.2) := by
      refine Finset.sum_bij (fun x _ => (x.2.1, x.2.2, x.1)) ?_ ?_ ?_ ?_
      · intro ⟨a, b, c⟩ hx
        obtain ⟨hT, h1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hab, hac, hbc⟩ := (Finset.mem_filter.mp hT).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc, hab.symm, hac.symm⟩, h2, h1⟩
      · intro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h
        have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj (Prod.mk.inj h).2).1; have h3 := (Prod.mk.inj (Prod.mk.inj h).2).2
        exact Prod.ext h3 (Prod.ext h1 h2)
      · intro ⟨a, b, c⟩ hx
        obtain ⟨hT, h1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hab, hac, hbc⟩ := (Finset.mem_filter.mp hT).2
        exact ⟨(c, a, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac.symm, hbc.symm, hab⟩, h2, h1⟩, rfl⟩
      · intro ⟨a, b, c⟩ hx
        have hT := (Finset.mem_filter.mp hx).1
        have h1 := hcyc_eq (a, b, c) hT
        have hT2 : (c, a, b) ∈ T3 := by
          obtain ⟨hab, hac, hbc⟩ := (Finset.mem_filter.mp hT).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac.symm, hbc.symm, hab⟩
        exact h1.trans (hcyc_eq (c, a, b) hT2)
    have hsum3 : ∑ x ∈ A3, yMatN μ (Equiv.swap x.1 x.2.1 * Equiv.swap x.1 x.2.2) =
        ∑ x ∈ M3, yMatN μ (Equiv.swap x.1 x.2.1 * Equiv.swap x.1 x.2.2) := by
      refine Finset.sum_bij (fun x _ => (x.2.2, x.1, x.2.1)) ?_ ?_ ?_ ?_
      · intro ⟨a, b, c⟩ hx
        obtain ⟨hT, h1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hab, hac, hbc⟩ := (Finset.mem_filter.mp hT).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac.symm, hbc.symm, hab⟩, h1, h2⟩
      · intro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h
        have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj (Prod.mk.inj h).2).1; have h3 := (Prod.mk.inj (Prod.mk.inj h).2).2
        exact Prod.ext h2 (Prod.ext h3 h1)
      · intro ⟨a, b, c⟩ hx
        obtain ⟨hT, h1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hab, hac, hbc⟩ := (Finset.mem_filter.mp hT).2
        exact ⟨(b, c, a), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc, hab.symm, hac.symm⟩, h1, h2⟩, rfl⟩
      · intro ⟨a, b, c⟩ hx; exact hcyc_eq (a, b, c) (Finset.mem_filter.mp hx).1
    rw [hunion, Finset.sum_union hd123, Finset.sum_union hd12, hsum2, hsum3]
    change (∑ x ∈ M3, _) + (∑ x ∈ M3, _) + (∑ x ∈ M3, _) = (3 : ℂ) • ∑ x ∈ M3, _
    rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  -- Expand `∑_k L_k²` in terms of `C(N, 2) • 1` and `M3`:
  have hJM_exp : ∑ k : Fin N,
      (∑ j ∈ Finset.univ.filter (fun j : Fin N => j < k), yMatN μ (Equiv.swap j k)) ^ 2 =
      ((N.choose 2 : ℕ) : ℂ) • (1 : Matrix (SYT μ.1) (SYT μ.1) ℂ) +
        ∑ x ∈ M3, yMatN μ (Equiv.swap x.1 x.2.1 * Equiv.swap x.1 x.2.2) := by
    have hsplit : ∀ k : Fin N,
        (∑ j ∈ Finset.univ.filter (fun j : Fin N => j < k), yMatN μ (Equiv.swap j k)) ^ 2 =
        (k.val : ℂ) • (1 : Matrix (SYT μ.1) (SYT μ.1) ℂ) +
        ∑ a ∈ Finset.univ.filter (fun j : Fin N => j < k),
          ∑ b ∈ (Finset.univ.filter (fun j : Fin N => j < k)).erase a,
            yMatN μ (Equiv.swap k a * Equiv.swap k b) := by
      intro k
      rw [sq, Finset.sum_mul]
      have h1 : ∀ a ∈ Finset.univ.filter (fun j : Fin N => j < k),
          yMatN μ (Equiv.swap a k) *
            (∑ b ∈ Finset.univ.filter (fun j : Fin N => j < k), yMatN μ (Equiv.swap b k)) =
          (1 : Matrix (SYT μ.1) (SYT μ.1) ℂ) +
          ∑ b ∈ (Finset.univ.filter (fun j : Fin N => j < k)).erase a,
            yMatN μ (Equiv.swap k a * Equiv.swap k b) := by
        intro a ha
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ ha, ← yMatN_mul, Equiv.swap_mul_self, yMatN_one]
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← yMatN_mul, Equiv.swap_comm a k, Equiv.swap_comm b k]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const]
      have hcard : (Finset.univ.filter (fun j : Fin N => j < k)).card = k.val := by
        have hbi : (Finset.univ.filter (fun j : Fin N => j < k)).card = (Finset.range k.val).card :=
          Finset.card_bij (fun j _ => j.val)
            (fun j hj => Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hj).2))
            (fun _ _ _ _ h => Fin.ext h)
            (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) k.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_range.mp hm)⟩, rfl⟩)
        rw [hbi, Finset.card_range]
      rw [hcard, ← Nat.cast_smul_eq_nsmul ℂ]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_smul]
    congr 1
    · congr 1
      have hrange : ∀ m : ℕ, ∑ i ∈ Finset.range m, i = m.choose 2 := by
        intro m
        induction m with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hsumk : ∑ k : Fin N, k.val = N.choose 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => m) N, hrange N]
      rw [← Nat.cast_sum, hsumk]
    · -- Match the triple sum with `∑ x ∈ M3`!
      let S1 : Finset (Σ k : Fin N, Fin N) :=
        Finset.univ.sigma fun k : Fin N => Finset.univ.filter fun j : Fin N => j < k
      let S2 : Finset (Σ s : Σ k : Fin N, Fin N, Fin N) :=
        S1.sigma fun s => (Finset.univ.filter fun j : Fin N => j < s.1).erase s.2
      have hsig : ∑ k : Fin N, ∑ a ∈ Finset.univ.filter (fun j : Fin N => j < k),
            ∑ b ∈ (Finset.univ.filter (fun j : Fin N => j < k)).erase a,
              yMatN μ (Equiv.swap k a * Equiv.swap k b) =
          ∑ s ∈ S2, yMatN μ (Equiv.swap s.1.1 s.1.2 * Equiv.swap s.1.1 s.2) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
      rw [hsig]
      refine Finset.sum_bij (fun s _ => (s.1.1, s.1.2, s.2)) ?_ ?_ ?_ ?_
      · rintro ⟨⟨k, a⟩, b⟩ hs
        simp only [S2, S1, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_erase, true_and] at hs
        obtain ⟨hak, hba, hbk⟩ := hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt hak, ne_of_gt hbk, Ne.symm hba⟩, hak, hbk⟩
      · rintro ⟨⟨k1, a1⟩, b1⟩ _ ⟨⟨k2, a2⟩, b2⟩ _ h
        have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj (Prod.mk.inj h).2).1; have h3 := (Prod.mk.inj (Prod.mk.inj h).2).2
        subst h1; subst h2; subst h3; rfl
      · rintro ⟨k, a, b⟩ hx
        obtain ⟨hT, hak, hbk⟩ := Finset.mem_filter.mp hx
        obtain ⟨_, _, hab⟩ := (Finset.mem_filter.mp hT).2
        exact ⟨⟨⟨k, a⟩, b⟩, by simp [S2, S1, hak, hbk, Ne.symm hab], rfl⟩
      · intro _ _; rfl
  -- Expand `∑_t J_t²` in terms of `N(N-1) • 1` and `T3`:
  have hJ_exp : ∑ t : Fin N, (∑ v ∈ Finset.univ.erase t, yMatN μ (Equiv.swap t v)) ^ 2 =
      ((N * (N - 1) : ℕ) : ℂ) • (1 : Matrix (SYT μ.1) (SYT μ.1) ℂ) +
        ∑ x ∈ T3, yMatN μ (Equiv.swap x.1 x.2.1 * Equiv.swap x.1 x.2.2) := by
    have hsplit : ∀ t : Fin N,
        (∑ v ∈ Finset.univ.erase t, yMatN μ (Equiv.swap t v)) ^ 2 =
        ((N - 1 : ℕ) : ℂ) • (1 : Matrix (SYT μ.1) (SYT μ.1) ℂ) +
        ∑ u ∈ Finset.univ.erase t,
          ∑ v ∈ (Finset.univ.erase t).erase u,
            yMatN μ (Equiv.swap t u * Equiv.swap t v) := by
      intro t
      rw [sq, Finset.sum_mul]
      have h1 : ∀ u ∈ Finset.univ.erase t,
          yMatN μ (Equiv.swap t u) * (∑ v ∈ Finset.univ.erase t, yMatN μ (Equiv.swap t v)) =
          (1 : Matrix (SYT μ.1) (SYT μ.1) ℂ) +
          ∑ v ∈ (Finset.univ.erase t).erase u, yMatN μ (Equiv.swap t u * Equiv.swap t v) := by
        intro u hu
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hu, ← yMatN_mul, Equiv.swap_mul_self, yMatN_one]
        congr 1
        refine Finset.sum_congr rfl fun v _ => (yMatN_mul μ _ _).symm
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    · congr 1; push_cast; rfl
    · let S1 : Finset (Σ t : Fin N, Fin N) :=
        Finset.univ.sigma fun t : Fin N => Finset.univ.erase t
      let S2 : Finset (Σ s : Σ t : Fin N, Fin N, Fin N) :=
        S1.sigma fun s => (Finset.univ.erase s.1).erase s.2
      have hsig : ∑ t : Fin N, ∑ u ∈ Finset.univ.erase t, ∑ v ∈ (Finset.univ.erase t).erase u,
            yMatN μ (Equiv.swap t u * Equiv.swap t v) =
          ∑ s ∈ S2, yMatN μ (Equiv.swap s.1.1 s.1.2 * Equiv.swap s.1.1 s.2) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
      rw [hsig]
      refine Finset.sum_bij (fun s _ => (s.1.1, s.1.2, s.2)) ?_ ?_ ?_ ?_
      · rintro ⟨⟨t, u⟩, v⟩ hs
        simp only [S2, S1, Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hs
        obtain ⟨⟨hut, _⟩, hvu, hvt, _⟩ := hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hut.symm, hvt.symm, hvu.symm⟩
      · rintro ⟨⟨t1, u1⟩, v1⟩ _ ⟨⟨t2, u2⟩, v2⟩ _ h
        have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj (Prod.mk.inj h).2).1; have h3 := (Prod.mk.inj (Prod.mk.inj h).2).2
        subst h1; subst h2; subst h3; rfl
      · rintro ⟨t, u, v⟩ hx
        obtain ⟨htu, htv, huv⟩ := (Finset.mem_filter.mp hx).2
        exact ⟨⟨⟨t, u⟩, v⟩, by simp [S2, S1, htu.symm, htv.symm, huv.symm], rfl⟩
      · intro _ _; rfl
  -- Combine: `∑ J_t² = N(N-1) • 1 + 3 (contentSqSum • 1 - C(N, 2) • 1) = (3 * contentSqSum - C(N, 2)) • 1`!
  have hM3 : ∑ x ∈ M3, yMatN μ (Equiv.swap x.1 x.2.1 * Equiv.swap x.1 x.2.2) =
      (((contentSqSum μ.1 : ℤ) - (N.choose 2 : ℤ) : ℤ) : ℂ) • (1 : Matrix (SYT μ.1) (SYT μ.1) ℂ) := by
    have h1 := hJM_exp.symm.trans hJM_sq
    have h2 := eq_sub_of_add_eq' h1
    rw [h2, ← sub_smul]
    congr 1; push_cast; ring
  rw [hJ_exp, hrot3, hM3, smul_smul, ← add_smul]
  congr 1
  have h2ch : N * (N - 1) = 2 * N.choose 2 := by
    rw [Nat.choose_two_right]
    have hdiv := Nat.even_mul_pred_self N
    obtain ⟨m, hm⟩ := hdiv
    omega
  rw [h2ch]
  push_cast
  ring

/-- The subset star is unitarily conjugate to a Jucys-Murphy element. -/
theorem subset_star_conj {N : ℕ} (μ : YDiag N) (R : Finset (Fin N)) (j : Fin N)
    (hj : j ∉ R) :
    ∃ (h : R.card < N) (σ : Perm (Fin N)),
      (yMatN μ σ)ᴴ * (∑ r ∈ R, yMatN μ (Equiv.swap r j)) * yMatN μ σ =
        jmMat μ.1 R.card (by rw [μ.2]; exact h) := by
  -- Choose `σ ∈ Perm (Fin N)` mapping `R` to `{0, ..., R.card - 1}` and `j` to `R.card`!
  have hR_lt : R.card < N := by
    have hsub : insert j R ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hj, Finset.card_univ, Fintype.card_fin] at hc
    omega
  let eR : Fin R.card ≃ ↥R := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let restSet : Finset (Fin N) := (Finset.univ.erase j) \ R
  have hrest_card : restSet.card = N - (R.card + 1) := by
    have h1 : R ⊆ Finset.univ.erase j := fun r hr =>
      Finset.mem_erase.mpr ⟨fun heq => hj (heq ▸ hr), Finset.mem_univ r⟩
    rw [Finset.card_sdiff_of_subset h1, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
    omega
  let eRest : Fin (N - (R.card + 1)) ≃ ↥restSet :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrest_card])).symm
  let fwd : Fin N → Fin N := fun k =>
    if h1 : k.val < R.card then (eR ⟨k.val, h1⟩).val
    else if h2 : k.val = R.card then j
    else (eRest ⟨k.val - (R.card + 1), by omega⟩).val
  have hfwd_inj : Function.Injective fwd := by
    intro a b hab
    by_cases ha1 : a.val < R.card <;> by_cases hb1 : b.val < R.card
    · simp only [fwd, dite_eq_left ha1, dite_eq_left hb1] at hab
      exact Fin.ext (congrArg (Fin.val : Fin R.card → ℕ) (eR.injective (Subtype.ext hab)))
    · by_cases hb2 : b.val = R.card
      · simp only [fwd, dif_pos ha1, dif_neg hb1, dif_pos hb2] at hab
        exact absurd (hab ▸ (eR ⟨a.val, ha1⟩).2) hj
      · simp only [fwd, dif_pos ha1, dif_neg hb1, dif_neg hb2] at hab
        have hmem := (eRest ⟨b.val - (R.card + 1), by omega⟩).2
        rw [Finset.mem_sdiff] at hmem
        exact absurd (hab ▸ (eR ⟨a.val, ha1⟩).2) hmem.2
    · by_cases ha2 : a.val = R.card
      · simp only [fwd, dif_neg ha1, dif_pos ha2, dif_pos hb1] at hab
        exact absurd (hab.symm ▸ (eR ⟨b.val, hb1⟩).2) hj
      · simp only [fwd, dif_neg ha1, dif_neg ha2, dif_pos hb1] at hab
        have hmem := (eRest ⟨a.val - (R.card + 1), by omega⟩).2
        rw [Finset.mem_sdiff] at hmem
        exact absurd (hab.symm ▸ (eR ⟨b.val, hb1⟩).2) hmem.2
    · by_cases ha2 : a.val = R.card <;> by_cases hb2 : b.val = R.card
      · exact Fin.ext (ha2.trans hb2.symm)
      · simp only [fwd, dif_neg ha1, dif_pos ha2, dif_neg hb1, dif_neg hb2] at hab
        have hmem := (eRest ⟨b.val - (R.card + 1), by omega⟩).2
        have hne := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hmem).1).1
        exact absurd hab.symm hne
      · simp only [fwd, dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_pos hb2] at hab
        have hmem := (eRest ⟨a.val - (R.card + 1), by omega⟩).2
        have hne := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hmem).1).1
        exact absurd hab hne
      · simp only [fwd, dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_neg hb2] at hab
        have hsub := congrArg Fin.val (eRest.injective (Subtype.ext hab))
        dsimp only at hsub
        exact Fin.ext (by omega)
  let σ : Perm (Fin N) := Equiv.ofBijective fwd ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hfwd_inj, rfl⟩)
  -- Conjugating the subset star sum by `yMatN μ σ` gives `jmMat μ.1 R.card`!
  have hconj : (yMatN μ σ)ᴴ * (∑ r ∈ R, yMatN μ (Equiv.swap r j)) * yMatN μ σ =
      jmMat μ.1 R.card (by rw [μ.2]; exact hR_lt) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    unfold jmMat
    refine Finset.sum_bij (fun r hr => eR.symm ⟨r, hr⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h; exact congrArg Subtype.val (eR.symm.injective h)
    · intro k _; exact ⟨(eR k).1, (eR k).2, by simp⟩
    · intro r hr
      rw [← yMatN_inv, ← yMatN_mul, ← yMatN_mul]
      unfold yMatN
      have hsw : σ⁻¹ * Equiv.swap r j * σ =
          Equiv.swap ⟨(eR.symm ⟨r, hr⟩).val, by omega⟩ ⟨R.card, hR_lt⟩ := by
        apply Equiv.ext
        intro x
        apply σ.injective
        simp only [Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply]
        have hσj : σ ⟨R.card, hR_lt⟩ = j := by simp [σ, fwd]
        have hσr : σ ⟨(eR.symm ⟨r, hr⟩).val, by omega⟩ = r := by
          simp [σ, fwd, (eR.symm ⟨r, hr⟩).isLt]
        by_cases h1 : σ x = r
        · have hx : x = ⟨(eR.symm ⟨r, hr⟩).val, by omega⟩ := σ.injective (h1.trans hσr.symm)
          rw [h1, hx, Equiv.swap_apply_left, Equiv.swap_apply_left, hσj]
        · by_cases h2 : σ x = j
          · have hx : x = ⟨R.card, hR_lt⟩ := σ.injective (h2.trans hσj.symm)
            rw [h2, hx, Equiv.swap_apply_right, Equiv.swap_apply_right, hσr]
          · have hx1 : x ≠ ⟨(eR.symm ⟨r, hr⟩).val, by omega⟩ := fun e => h1 (by rw [e, hσr])
            have hx2 : x ≠ ⟨R.card, hR_lt⟩ := fun e => h2 (by rw [e, hσj])
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
      rw [hsw, permCongr_swap]; rfl
  exact ⟨hR_lt, σ, hconj⟩

/-- **Subset star-sum operator norm bound on `V^μ`** (used in Section 6 split-pair bound):
for any subset `R ⊆ Fin N` and `j ∉ R`,
`‖(∑_{r ∈ R} yMatN μ (swap r j)) *ᵥ v‖² ≤ max(height μ, width μ)² * ‖v‖²`. -/
theorem subset_star_norm_sq_le {N : ℕ} (μ : YDiag N) (R : Finset (Fin N)) (j : Fin N)
    (hj : j ∉ R) (v : SYT μ.1 → ℂ) :
    ∑ T : SYT μ.1, Complex.normSq (((∑ r ∈ R, yMatN μ (Equiv.swap r j)) *ᵥ v) T) ≤
      (max (height μ.1 : ℝ) (width μ.1 : ℝ)) ^ 2 * ∑ T : SYT μ.1, Complex.normSq (v T) := by
  obtain ⟨hR_lt, σ, hconj⟩ := subset_star_conj μ R j hj
  -- Use unitarity of `yMatN μ σ` and diagonalization `jmMat = diagonal (T.content R.card)`!
  have hunit_norm : ∀ (U : Matrix (SYT μ.1) (SYT μ.1) ℂ) (w : SYT μ.1 → ℂ),
      Uᴴ * U = 1 → ∑ T, Complex.normSq ((U *ᵥ w) T) = ∑ T, Complex.normSq (w T) := by
    intro U w hU
    have hc : ∑ T, conj ((U *ᵥ w) T) * (U *ᵥ w) T = ∑ T, conj (w T) * w T := by
      have hL : ∑ T, conj ((U *ᵥ w) T) * (U *ᵥ w) T =
          dotProduct (star w) ((Uᴴ * U) *ᵥ w) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Finset.mul_sum, Finset.sum_mul, map_sum, map_mul, Pi.star_apply, RCLike.star_def]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext B; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A _ => ?_
        refine Finset.sum_congr rfl fun B _ => ?_
        refine Finset.sum_congr rfl fun T _ => by ring
      rw [hL, hU, Matrix.one_mulVec]
      simp [dotProduct, Pi.star_apply, RCLike.star_def]
    have hre := congrArg Complex.re hc
    simpa [Complex.re_sum, mul_comm, Complex.mul_conj] using hre
  let u := (yMatN μ σ)ᴴ *ᵥ v
  have hnorm_u : ∑ T, Complex.normSq (u T) = ∑ T, Complex.normSq (v T) :=
    hunit_norm (yMatN μ σ)ᴴ v (by rw [Matrix.conjTranspose_conjTranspose, yMatN_unitary_right])
  have hnorm_lhs : ∑ T, Complex.normSq (((∑ r ∈ R, yMatN μ (Equiv.swap r j)) *ᵥ v) T) =
      ∑ T, Complex.normSq ((jmMat μ.1 R.card (by rw [μ.2]; exact hR_lt) *ᵥ u) T) := by
    have hvec : jmMat μ.1 R.card (by rw [μ.2]; exact hR_lt) *ᵥ u =
        (yMatN μ σ)ᴴ *ᵥ ((∑ r ∈ R, yMatN μ (Equiv.swap r j)) *ᵥ v) := by
      dsimp only [u]
      rw [← hconj, Matrix.mulVec_mulVec, Matrix.mul_assoc ((yMatN μ σ)ᴴ * _),
        yMatN_unitary_right, Matrix.mul_one, Matrix.mulVec_mulVec]
    rw [hvec]
    exact (hunit_norm (yMatN μ σ)ᴴ _ (by rw [Matrix.conjTranspose_conjTranspose, yMatN_unitary_right])).symm
  rw [hnorm_lhs, ← hnorm_u, jmMat_eq_diagonal, Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ => ?_
  rw [Matrix.mulVec_diagonal, Complex.normSq_mul]
  have hbd : Complex.normSq (T.content ⟨R.card, by rw [μ.2]; exact hR_lt⟩ : ℂ) ≤
      (max (height μ.1 : ℝ) (width μ.1 : ℝ)) ^ 2 := by
    rw [Complex.normSq_intCast]
    have h1 := cellContent_abs_le (T.pos_mem ⟨R.card, by rw [μ.2]; exact hR_lt⟩)
    have h2 : |(T.content ⟨R.card, by rw [μ.2]; exact hR_lt⟩ : ℝ)| ≤
        max (height μ.1 : ℝ) (width μ.1 : ℝ) := by
      have : (|cellContent (T.pos ⟨R.card, by rw [μ.2]; exact hR_lt⟩)| : ℝ) ≤
          ((max (height μ.1 : ℤ) (width μ.1 : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
      simpa [SYT.content, Int.cast_abs, Int.cast_max] using this
    have hsq : ((T.content ⟨R.card, by rw [μ.2]; exact hR_lt⟩ : ℝ)) ^ 2 ≤
        (max (height μ.1 : ℝ) (width μ.1 : ℝ)) ^ 2 := by
      rw [← sq_abs (T.content ⟨R.card, by rw [μ.2]; exact hR_lt⟩ : ℝ)]
      nlinarith [abs_nonneg (T.content ⟨R.card, by rw [μ.2]; exact hR_lt⟩ : ℝ)]
    simpa [sq] using hsq
  exact mul_le_mul_of_nonneg_right hbd (Complex.normSq_nonneg _)

end YoungIdem
end SecantCubic
