import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic

open scoped Matrix ComplexOrder
open Matrix WithLp

namespace Sp07

section JointDiagonalization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma restrict_isSymmetric {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric)
    {V : Submodule ℂ E} (hV : ∀ x ∈ V, T x ∈ V) :
    (T.restrict hV).IsSymmetric := by
  intro x y
  exact hT x.1 y.1

private lemma orthogonal_invariant_of_isSymmetric {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric)
    {V : Submodule ℂ E} (hV : ∀ x ∈ V, T x ∈ V) :
    ∀ x ∈ Vᗮ, T x ∈ Vᗮ := by
  intro x hx y hy
  rw [← hT y x]
  exact hx (T y) (hV y hy)

private lemma exists_joint_orthonormalBasis_aux :
    ∀ (d : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E],
      Module.finrank ℂ E = d →
      ∀ (TX TY : E →ₗ[ℂ] E), TX.IsSymmetric → TY.IsSymmetric → TX ∘ₗ TY = TY ∘ₗ TX →
      ∃ (b : OrthonormalBasis (Fin d) ℂ E) (lamX lamY : Fin d → ℝ),
        ∀ i, TX (b i) = (lamX i : ℂ) • b i ∧ TY (b i) = (lamY i : ℂ) • b i := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro E _ _ _ hd TX TY hX hY hcomm
    by_cases hd0 : d = 0
    · subst hd0
      have : Subsingleton E := Module.finrank_zero_iff.mp hd
      let b : OrthonormalBasis (Fin 0) ℂ E :=
        OrthonormalBasis.mkOfOrthogonalEqBot (v := fun i => Fin.elim0 i)
          (orthonormal_iff_ite.mpr fun i => Fin.elim0 i)
          (by
            ext x
            simp [Subsingleton.elim x 0])
      exact ⟨b, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i⟩
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      let μ : ℝ := hX.eigenvalues hd ⟨0, hdpos⟩
      let V : Submodule ℂ E := Module.End.eigenspace TX (μ : ℂ)
      have hμ : Module.End.HasEigenvalue TX (μ : ℂ) := hX.hasEigenvalue_eigenvalues hd ⟨0, hdpos⟩
      have hV_ne : V ≠ ⊥ := hμ
      have hV_pos : 0 < Module.finrank ℂ V := by
        obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_ne
        exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv⟩, fun h => hv0 (congrArg Subtype.val h)⟩
      have hVX : ∀ x ∈ V, TX x ∈ V := by
        intro x hx
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        rw [hx, map_smul, hx]
      have hVY : ∀ x ∈ V, TY x ∈ V := by
        intro x hx
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        have h1 : TX (TY x) = TY (TX x) := by
          simpa [LinearMap.comp_apply] using LinearMap.congr_fun hcomm x
        rw [h1, hx, map_smul]
      have hWX : ∀ x ∈ Vᗮ, TX x ∈ Vᗮ := orthogonal_invariant_of_isSymmetric hX hVX
      have hWY : ∀ x ∈ Vᗮ, TY x ∈ Vᗮ := orthogonal_invariant_of_isSymmetric hY hVY
      let dV := Module.finrank ℂ V
      let dW := Module.finrank ℂ Vᗮ
      have hsum : dV + dW = d := by
        rw [← hd]
        exact Submodule.finrank_add_finrank_orthogonal V
      have hdW_lt : dW < d := by omega
      -- Diagonalize TY on V
      let TYV : V →ₗ[ℂ] V := TY.restrict hVY
      have hTYV : TYV.IsSymmetric := restrict_isSymmetric hY hVY
      let bV : OrthonormalBasis (Fin dV) ℂ V := hTYV.eigenvectorBasis rfl
      let lamYV : Fin dV → ℝ := hTYV.eigenvalues rfl
      -- Apply IH to Vᗮ
      have hcommW : TX.restrict hWX ∘ₗ TY.restrict hWY = TY.restrict hWY ∘ₗ TX.restrict hWX := by
        ext ⟨x, hx⟩
        simpa [LinearMap.comp_apply] using congrArg Subtype.val
          (show (⟨TX (TY x), hWX _ (hWY _ hx)⟩ : Vᗮ) = ⟨TY (TX x), hWY _ (hWX _ hx)⟩ from
            Subtype.ext (by simpa [LinearMap.comp_apply] using LinearMap.congr_fun hcomm x))
      obtain ⟨bW, lamXW, lamYW, hbW⟩ :=
        ih dW hdW_lt rfl (TX.restrict hWX) (TY.restrict hWY)
          (restrict_isSymmetric hX hWX) (restrict_isSymmetric hY hWY) hcommW
      -- Combine bV and bW into an OrthonormalBasis of E
      let e : Fin dV ⊕ Fin dW ≃ Fin d := finSumFinEquiv.trans (finCongr hsum)
      let vecs : Fin dV ⊕ Fin dW → E := Sum.elim (fun i => (bV i : E)) (fun j => (bW j : E))
      have horth : Orthonormal ℂ vecs := by
        rw [orthonormal_iff_ite]
        intro a b
        rcases a with i | i <;> rcases b with j | j
        · simpa [vecs] using orthonormal_iff_ite.mp bV.orthonormal i j
        · simp only [vecs, Sum.elim_inl, Sum.elim_inr, Sum.inl_ne_inr, ↓reduceIte]
          exact (bW j).2 (bV i).1 (bV i).2
        · simp only [vecs, Sum.elim_inr, Sum.elim_inl, Sum.inr_ne_inl, ↓reduceIte]
          rw [← inner_conj_symm]
          have h0 : @inner ℂ E _ (bV j : E) (bW i : E) = 0 := (bW i).2 (bV j).1 (bV j).2
          rw [h0, map_zero]
        · simpa [vecs] using orthonormal_iff_ite.mp bW.orthonormal i j
      let bSum : OrthonormalBasis (Fin dV ⊕ Fin dW) ℂ E :=
        OrthonormalBasis.mkOfOrthogonalEqBot horth (by
          rw [Submodule.eq_bot_iff]
          intro x hx
          have hxV : x ∈ Vᗮ := by
            intro y hy
            have hy_sum : y = ∑ i, (bV.repr ⟨y, hy⟩).ofLp i • (bV i : E) := by
              have := bV.sum_repr ⟨y, hy⟩
              simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val this.symm
            rw [hy_sum, sum_inner]
            apply Finset.sum_eq_zero
            intro i _
            rw [inner_smul_left]
            have h0 : @inner ℂ E _ (vecs (Sum.inl i)) x = 0 :=
              hx (vecs (Sum.inl i)) (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
            simp [vecs] at h0
            rw [h0, mul_zero]
          have hxW : x ∈ Vᗮᗮ := by
            intro y hy
            have hy_sum : y = ∑ j, (bW.repr ⟨y, hy⟩).ofLp j • (bW j : E) := by
              have := bW.sum_repr ⟨y, hy⟩
              simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val this.symm
            rw [hy_sum, sum_inner]
            apply Finset.sum_eq_zero
            intro j _
            rw [inner_smul_left]
            have h0 : @inner ℂ E _ (vecs (Sum.inr j)) x = 0 :=
              hx (vecs (Sum.inr j)) (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
            simp [vecs] at h0
            rw [h0, mul_zero]
          have hself : @inner ℂ E _ x x = 0 := hxW x hxV
          exact inner_self_eq_zero.mp hself)
      let b : OrthonormalBasis (Fin d) ℂ E := bSum.reindex e
      let lamX : Fin d → ℝ := fun k => Sum.elim (fun _ => μ) lamXW (e.symm k)
      let lamY : Fin d → ℝ := fun k => Sum.elim lamYV lamYW (e.symm k)
      refine ⟨b, lamX, lamY, fun k => ?_⟩
      simp only [b, lamX, lamY, OrthonormalBasis.reindex_apply]
      have hbSum_apply : ∀ s, bSum s = vecs s := fun s => by
        simp [bSum]
      rw [hbSum_apply]
      rcases e.symm k with i | j
      · simp only [vecs, Sum.elim_inl]
        constructor
        · exact (Module.End.mem_eigenspace_iff.mp (bV i).2)
        · have h1 := hTYV.apply_eigenvectorBasis rfl i
          have h2 : ((TYV (bV i) : V) : E) = ((lamYV i : ℂ) • (bV i : E)) := by
            simp [bV, lamYV]
          exact h2
      · simp only [vecs, Sum.elim_inr]
        obtain ⟨h1, h2⟩ := hbW j
        exact ⟨by simpa [Submodule.coe_smul] using congrArg Subtype.val h1,
               by simpa [Submodule.coe_smul] using congrArg Subtype.val h2⟩

end JointDiagonalization

/-- Spectral theorem for normal complex matrices: every normal matrix is unitarily diagonalizable. -/
theorem isStarNormal_spectral_theorem {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsStarNormal A) :
    ∃ (U : Matrix.unitaryGroup (Fin n) ℂ) (α : Fin n → ℂ),
      A = U.1 * Matrix.diagonal α * U.1ᴴ := by
  let X : Matrix (Fin n) (Fin n) ℂ := ((1 / 2 : ℂ)) • (A + Aᴴ)
  let Y : Matrix (Fin n) (Fin n) ℂ := ((1 / (2 * Complex.I) : ℂ)) • (A - Aᴴ)
  have hXH : X.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
        add_comm]
    simp [X]
  have hYH : Y.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    have hstar : star (1 / (2 * Complex.I) : ℂ) = -(1 / (2 * Complex.I)) := by
      simp [Complex.conj_I, div_eq_mul_inv]
    rw [hstar, neg_smul, ← smul_neg, neg_sub]
  have hA_eq : A = X + Complex.I • Y := by
    ext i j
    simp only [X, Y, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    ring
  have hcomm_mat : X * Y = Y * X := by
    have hnorm : Aᴴ * A = A * Aᴴ := hA.star_comm_self
    simp only [X, Y, Matrix.smul_mul, Matrix.mul_smul]
    rw [smul_comm]
    congr 2
    rw [mul_sub, sub_mul, add_mul, mul_add, add_mul, mul_add, hnorm]
  let TX := Matrix.toEuclideanLin X
  let TY := Matrix.toEuclideanLin Y
  have hTX : TX.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hXH
  have hTY : TY.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hYH
  have hcomm_lin : TX ∘ₗ TY = TY ∘ₗ TX := by
    ext v i
    change (X *ᵥ (Y *ᵥ v.ofLp)) i = (Y *ᵥ (X *ᵥ v.ofLp)) i
    rw [mulVec_mulVec, mulVec_mulVec, hcomm_mat]
  obtain ⟨b, lamX, lamY, hb⟩ :=
    exists_joint_orthonormalBasis_aux n (by simp [finrank_euclideanSpace]) TX TY hTX hTY hcomm_lin
  let U : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨(EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  let α : Fin n → ℂ := fun i => (lamX i : ℂ) + Complex.I * (lamY i : ℂ)
  refine ⟨U, α, ?_⟩
  -- Check A * U = U * diagonal α, then multiply on the right by Uᴴ
  have hAU : A * U.1 = U.1 * Matrix.diagonal α := by
    ext r c
    have hUcol : ∀ j, U.1 *ᵥ Pi.single j (1 : ℂ) = (b j).ofLp := by
      intro j
      ext i
      rw [Matrix.mulVec_single_one]
      rfl
    have hmul : (A * U.1) *ᵥ Pi.single c 1 = (U.1 * Matrix.diagonal α) *ᵥ Pi.single c 1 := by
      rw [← mulVec_mulVec, hUcol c, ← mulVec_mulVec, Matrix.diagonal_mulVec_single, mul_one]
      have hsingle : Pi.single c (α c) = α c • Pi.single c (1 : ℂ) := by
        ext i; by_cases h : i = c <;> simp [h]
      rw [hsingle, mulVec_smul, hUcol c]
      have h1' : X *ᵥ (b c).ofLp = (lamX c : ℂ) • (b c).ofLp := by
        simpa [TX, toLpLin_apply] using congrArg WithLp.ofLp (hb c).1
      have h2' : Y *ᵥ (b c).ofLp = (lamY c : ℂ) • (b c).ofLp := by
        simpa [TY, toLpLin_apply] using congrArg WithLp.ofLp (hb c).2
      have hIY : (Complex.I • Y) *ᵥ (b c).ofLp = Complex.I • (Y *ᵥ (b c).ofLp) := by
        ext k; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      calc A *ᵥ (b c).ofLp = (X + Complex.I • Y) *ᵥ (b c).ofLp := by rw [hA_eq]
        _ = X *ᵥ (b c).ofLp + Complex.I • (Y *ᵥ (b c).ofLp) := by rw [add_mulVec, hIY]
        _ = ((lamX c : ℂ) + Complex.I * (lamY c : ℂ)) • (b c).ofLp := by
            rw [h1', h2', smul_smul, add_smul]
        _ = α c • (b c).ofLp := rfl
    have := congrFun hmul r
    simpa [Matrix.mulVec_single_one] using this
  have hUU : U.1 * U.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  calc A = A * 1 := (Matrix.mul_one A).symm
    _ = A * (U.1 * U.1ᴴ) := by rw [hUU]
    _ = (A * U.1) * U.1ᴴ := (Matrix.mul_assoc A U.1 U.1ᴴ).symm
    _ = U.1 * Matrix.diagonal α * U.1ᴴ := by rw [hAU]

/-- Parallelogram identity linking E = X + i Y to symmetrized energy J(E)² = ‖X² + Y²‖. -/
theorem norm_sq_add_conjTranspose_eq_two_mul_hermitian_parts
    {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    let X : Matrix (Fin n) (Fin n) ℂ := ((1 / 2 : ℂ)) • (E + Eᴴ)
    let Y : Matrix (Fin n) (Fin n) ℂ := ((1 / (2 * Complex.I) : ℂ)) • (E - Eᴴ)
    ‖toEuclideanLin E x‖ ^ 2 + ‖toEuclideanLin Eᴴ x‖ ^ 2 =
      2 * (‖toEuclideanLin X x‖ ^ 2 + ‖toEuclideanLin Y x‖ ^ 2) := by
  intro X Y
  have hE1 : toEuclideanLin E x = toEuclideanLin X x + Complex.I • toEuclideanLin Y x := by
    apply PiLp.ext; intro i
    simp only [X, Y, toLpLin_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply,
      add_mulVec, sub_mulVec, smul_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    ring
  have hE2 : toEuclideanLin Eᴴ x = toEuclideanLin X x - Complex.I • toEuclideanLin Y x := by
    apply PiLp.ext; intro i
    simp only [X, Y, toLpLin_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.toLp_apply,
      add_mulVec, sub_mulVec, smul_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    ring
  rw [hE1, hE2]
  have hpar := parallelogram_law_with_norm (𝕜 := ℂ) (toEuclideanLin X x) (Complex.I • toEuclideanLin Y x)
  have hI_norm : ‖Complex.I • toEuclideanLin Y x‖ = ‖toEuclideanLin Y x‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
  rw [hI_norm] at hpar
  nlinarith

/-- If no bijection matches α and β strictly within distance 1, then any Schur-filtered
    matrix M supported strictly inside the open unit disk is singular and has a unit vector
    in the kernel of G * M * Fᴴ. -/
theorem exists_unit_kernel_of_no_matching
    {n : ℕ} (α β : Fin n → ℂ)
    (F G : Matrix.unitaryGroup (Fin n) ℂ)
    (W : ℂ → ℝ) (hW_supp : ∀ z : ℂ, 1 ≤ ‖z‖ → W z = 0)
    (hno : ∀ σ : Equiv.Perm (Fin n), ∃ i : Fin n, 1 ≤ ‖β (σ i) - α i‖) :
    let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j i => (W (β j - α i) : ℂ) * (G.1ᴴ * F.1) j i
    ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧ toEuclideanLin (G.1 * M * F.1ᴴ) x = 0 := by
  intro M
  have hdet : M.det = 0 := by
    rw [Matrix.det_apply']
    apply Finset.sum_eq_zero
    intro σ _
    obtain ⟨i, hi⟩ := hno σ
    have hzero : M (σ i) i = 0 := by
      simp [M, hW_supp (β (σ i) - α i) hi]
    have hprod : ∏ j : Fin n, M (σ j) j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    rw [hprod, mul_zero]
  obtain ⟨v, hv_ne, hv_ker⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M)).mpr hdet
  let vE : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v
  have hvE_ne : vE ≠ 0 := by
    intro h
    apply hv_ne
    exact congrArg WithLp.ofLp h
  have hvE_norm_pos : 0 < ‖vE‖ := norm_pos_iff.mpr hvE_ne
  let yE : EuclideanSpace ℂ (Fin n) := ((‖vE‖ : ℂ)⁻¹) • vE
  have hyE_norm : ‖yE‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hvE_norm_pos.le,
        inv_mul_cancel₀ hvE_norm_pos.ne']
  let x : EuclideanSpace ℂ (Fin n) := toEuclideanLin F.1 yE
  have hx_norm : ‖x‖ = 1 := by
    have hF_iso : ‖toEuclideanLin F.1 yE‖ = ‖yE‖ := by
      have hinner : @inner ℂ _ _ (toEuclideanLin F.1 yE) (toEuclideanLin F.1 yE) =
          @inner ℂ _ _ yE yE := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, star_mulVec]
        rw [dotProduct_comm (F.1 *ᵥ yE.ofLp), dotProduct_mulVec, vecMul_vecMul]
        have hFF : F.1ᴴ * F.1 = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self F
        rw [hFF, Matrix.vecMul_one, dotProduct_comm]
      have hsq : ‖toEuclideanLin F.1 yE‖ ^ 2 = ‖yE‖ ^ 2 := by
        have h1 := congrArg Complex.re hinner
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
        have h2 : (↑‖toEuclideanLin F.1 yE‖ ^ 2 : ℂ).re = ‖toEuclideanLin F.1 yE‖ ^ 2 := by
          norm_cast
        have h3 : (↑‖yE‖ ^ 2 : ℂ).re = ‖yE‖ ^ 2 := by norm_cast
        rw [← h2, ← h3]
        exact h1
      nlinarith [norm_nonneg (toEuclideanLin F.1 yE), norm_nonneg yE]
    rw [hF_iso, hyE_norm]
  refine ⟨x, hx_norm, ?_⟩
  apply PiLp.ext; intro r
  simp only [x, toLpLin_apply, PiLp.toLp_apply, PiLp.zero_apply]
  rw [mulVec_mulVec, Matrix.mul_assoc (G.1 * M) F.1ᴴ F.1]
  have hFF : F.1ᴴ * F.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self F
  rw [hFF, Matrix.mul_one, ← mulVec_mulVec]
  have hMy : M *ᵥ yE.ofLp = 0 := by
    change M *ᵥ ((‖vE‖ : ℂ)⁻¹ • v) = 0
    rw [mulVec_smul, hv_ker, smul_zero]
  rw [hMy, mulVec_zero]
  rfl

end Sp07
