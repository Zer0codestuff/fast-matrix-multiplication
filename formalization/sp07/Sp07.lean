import Sp07.NormalSpectral
import Sp07.FourierInversion
import Sp07.PolarEnergy
import Sp07.Certificate

open MeasureTheory Set Matrix
open scoped Matrix BigOperators

namespace Sp07

/-- Smallest-singular-value lower bound for the Schur-filtered unitary operator `G M Fᴴ`
    at the normalized threshold `DConst = 100000 / 148999`. -/
theorem sigma_min_filtered_unitary {n : ℕ}
    (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (hx : ‖x‖ = 1)
    (hJ : ∀ w : EuclideanSpace ℂ (Fin n),
      let E := F.1 * Matrix.diagonal α * F.1ᴴ - G.1 * Matrix.diagonal β * G.1ᴴ
      ‖Matrix.toEuclideanLin E w‖ ^ 2 + ‖Matrix.toEuclideanLin Eᴴ w‖ ^ 2 ≤ 2 * DConst ^ 2 * ‖w‖ ^ 2) :
    let M : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun j i => (W (β j - α i) : ℂ) * (G.1ᴴ * F.1) j i
    (1 : ℝ) / 10 ^ 5 < ‖Matrix.toEuclideanLin (G.1 * M * F.1ᴴ) x‖ := by
  intro M
  have hinv : ∫ t in Ioi (0 : ℝ), k t • mFlow F G α β x t =
      Matrix.toEuclideanLin (G.1 * M * F.1ᴴ) x :=
    integral_k_mean_unitaryFlow F G α β x
  rw [← hinv]
  exact certified_vector_lemma F G α β x hx hJ

/-- Rescaled spectral matching theorem: for any `d > 0` with `J ≤ DConst * d`,
    there exists a permutation matching `α` and `β` strictly within distance `d`. -/
private theorem exists_matching_lt_of_J_le {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ}
    {F G : Matrix.unitaryGroup (Fin n) ℂ} {α β : Fin n → ℂ}
    (hA : A = F.1 * Matrix.diagonal α * F.1ᴴ)
    (hB : B = G.1 * Matrix.diagonal β * G.1ᴴ)
    {J d : ℝ} (hJ0 : 0 ≤ J) (hd : 0 < d) (hJd : J ≤ DConst * d)
    (hJ : ∀ w : EuclideanSpace ℂ (Fin n),
      ‖Matrix.toEuclideanLin (A - B) w‖ ^ 2 + ‖Matrix.toEuclideanLin (A - B)ᴴ w‖ ^ 2 ≤
        2 * J ^ 2 * ‖w‖ ^ 2) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, ‖β (σ i) - α i‖ < d := by
  by_contra hno
  push Not at hno
  let α' : Fin n → ℂ := fun i => ((d : ℂ)⁻¹) * α i
  let β' : Fin n → ℂ := fun j => ((d : ℂ)⁻¹) * β j
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hno' : ∀ σ : Equiv.Perm (Fin n), ∃ i : Fin n, 1 ≤ ‖β' (σ i) - α' i‖ := by
    intro σ
    obtain ⟨i, hi⟩ := hno σ
    refine ⟨i, ?_⟩
    have hdiff : β' (σ i) - α' i = ((d : ℂ)⁻¹) * (β (σ i) - α i) := by
      dsimp only [α', β']; ring
    rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hd.le]
    have := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hd.le)
    rwa [inv_mul_cancel₀ hd.ne'] at this
  obtain ⟨x, hx, hker⟩ := exists_unit_kernel_of_no_matching α' β' F G W
    (fun z hz => W_eq_zero_of_one_le hz) hno'
  have hE' : F.1 * Matrix.diagonal α' * F.1ᴴ - G.1 * Matrix.diagonal β' * G.1ᴴ =
      ((d : ℂ)⁻¹) • (A - B) := by
    rw [hA, hB, smul_sub]
    have hdiagA : Matrix.diagonal α' = ((d : ℂ)⁻¹) • Matrix.diagonal α := by
      ext i j; by_cases h : i = j <;> simp [α', h]
    have hdiagB : Matrix.diagonal β' = ((d : ℂ)⁻¹) • Matrix.diagonal β := by
      ext i j; by_cases h : i = j <;> simp [β', h]
    rw [hdiagA, hdiagB, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hE'H : (F.1 * Matrix.diagonal α' * F.1ᴴ - G.1 * Matrix.diagonal β' * G.1ᴴ)ᴴ =
      ((d : ℂ)⁻¹) • (A - B)ᴴ := by
    rw [hE', Matrix.conjTranspose_smul]
    congr 1
    simp [star_inv₀]
  have hJ' : ∀ w : EuclideanSpace ℂ (Fin n),
      let E := F.1 * Matrix.diagonal α' * F.1ᴴ - G.1 * Matrix.diagonal β' * G.1ᴴ
      ‖Matrix.toEuclideanLin E w‖ ^ 2 + ‖Matrix.toEuclideanLin Eᴴ w‖ ^ 2 ≤ 2 * DConst ^ 2 * ‖w‖ ^ 2 := by
    intro w E
    have h1 : Matrix.toEuclideanLin E w = ((d : ℂ)⁻¹) • Matrix.toEuclideanLin (A - B) w := by
      dsimp only [E]; rw [hE']
      apply PiLp.ext; intro r
      simp [Matrix.toLpLin_apply]
    have h2 : Matrix.toEuclideanLin Eᴴ w = ((d : ℂ)⁻¹) • Matrix.toEuclideanLin (A - B)ᴴ w := by
      dsimp only [E]; rw [hE'H]
      apply PiLp.ext; intro r
      simp [Matrix.toLpLin_apply]
    rw [h1, h2, norm_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hd.le,
        mul_pow, mul_pow, ← mul_add]
    have hJw := hJ w
    have hJ2 : (d⁻¹) ^ 2 * (2 * J ^ 2 * ‖w‖ ^ 2) ≤ 2 * DConst ^ 2 * ‖w‖ ^ 2 := by
      have hsq : J ^ 2 ≤ (DConst * d) ^ 2 :=
        sq_le_sq' (by nlinarith [DConst_pos, hd]) hJd
      have h1 : (d⁻¹) ^ 2 * J ^ 2 ≤ DConst ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hsq (sq_nonneg d⁻¹)
        have hc : (d⁻¹) ^ 2 * (DConst * d) ^ 2 = DConst ^ 2 := by
          field_simp [hd.ne']
        linarith
      nlinarith [sq_nonneg ‖w‖]
    exact le_trans (mul_le_mul_of_nonneg_left hJw (sq_nonneg d⁻¹)) hJ2
  have hpos := sigma_min_filtered_unitary F G α' β' x hx hJ'
  dsimp only at hpos hker
  rw [hker, norm_zero] at hpos
  norm_num at hpos

/-- Adjoint Euclidean operator norm bound: `‖Eᴴ w‖ ≤ ‖E‖_op * ‖w‖`. -/
private lemma norm_toEuclideanLin_conjTranspose_le {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℂ) (w : EuclideanSpace ℂ (Fin n)) :
    ‖Matrix.toEuclideanLin Eᴴ w‖ ≤ ‖(Matrix.toEuclideanLin E).toContinuousLinearMap‖ * ‖w‖ := by
  set u := Matrix.toEuclideanLin Eᴴ w
  have hadj : @inner ℂ _ _ u u = @inner ℂ _ _ w (Matrix.toEuclideanLin E u) := by
    simp only [u, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
      Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm]
  have hsq : ‖u‖ ^ 2 ≤ ‖w‖ * (‖(Matrix.toEuclideanLin E).toContinuousLinearMap‖ * ‖u‖) := by
    have hnorm_in : ‖@inner ℂ _ _ u u‖ = ‖u‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow]; simp
    have hcs : ‖@inner ℂ _ _ w (Matrix.toEuclideanLin E u)‖ ≤ ‖w‖ * ‖Matrix.toEuclideanLin E u‖ :=
      norm_inner_le_norm w (Matrix.toEuclideanLin E u)
    have hop : ‖Matrix.toEuclideanLin E u‖ ≤
        ‖(Matrix.toEuclideanLin E).toContinuousLinearMap‖ * ‖u‖ :=
      (Matrix.toEuclideanLin E).toContinuousLinearMap.le_opNorm u
    have hmul := mul_le_mul_of_nonneg_left hop (norm_nonneg w)
    rw [← hadj, hnorm_in] at hcs
    exact hcs.trans hmul
  by_cases hu : ‖u‖ = 0
  · rw [hu]; positivity
  · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    nlinarith

/-- Theorem 4 (Symmetrized energy form `J(A - B)`): for all complex normal matrices
    `A = F D_α Fᴴ` and `B = G D_β Gᴴ`, if `‖(A - B) w‖² + ‖(A - B)ᴴ w‖² ≤ 2 J² ‖w‖²`
    for all `w`, then there is a bijection `σ` matching eigenvalues within `(148999/100000) * J`
    (with strict inequality whenever `J > 0`). -/
theorem theorem4_normal_matching_J {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ}
    {F G : Matrix.unitaryGroup (Fin n) ℂ} {α β : Fin n → ℂ}
    (hA : A = F.1 * Matrix.diagonal α * F.1ᴴ)
    (hB : B = G.1 * Matrix.diagonal β * G.1ᴴ)
    {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ w : EuclideanSpace ℂ (Fin n),
      ‖Matrix.toEuclideanLin (A - B) w‖ ^ 2 + ‖Matrix.toEuclideanLin (A - B)ᴴ w‖ ^ 2 ≤
        2 * J ^ 2 * ‖w‖ ^ 2) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n,
      ‖β (σ i) - α i‖ ≤ (148999 / 100000 : ℝ) * J := by
  rcases eq_or_lt_of_le hJ0 with rfl | hJpos
  · by_contra hno
    push Not at hno
    have hpos_ex : ∀ σ : Equiv.Perm (Fin n), ∃ i : Fin n, 0 < ‖β (σ i) - α i‖ := by
      intro σ
      obtain ⟨i, hi⟩ := hno σ
      refine ⟨i, by linarith⟩
    choose idx hidx using hpos_ex
    let vals : Finset ℝ := Finset.univ.image (fun σ : Equiv.Perm (Fin n) => ‖β (σ (idx σ)) - α (idx σ)‖)
    have hne : vals.Nonempty := ⟨‖β ((Equiv.refl (Fin n)) (idx (Equiv.refl (Fin n)))) - α (idx (Equiv.refl (Fin n)))‖,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    let d : ℝ := vals.min' hne
    have hd_pos : 0 < d := by
      obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp (Finset.min'_mem vals hne)
      dsimp only [d]; rw [← hσ]; exact hidx σ
    have hJd : (0 : ℝ) ≤ DConst * d := mul_nonneg DConst_pos.le hd_pos.le
    obtain ⟨σ, hσ⟩ := exists_matching_lt_of_J_le hA hB le_rfl hd_pos hJd hJ
    have hle : d ≤ ‖β (σ (idx σ)) - α (idx σ)‖ :=
      Finset.min'_le vals _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ))
    linarith [hσ (idx σ)]
  · let d : ℝ := (148999 / 100000 : ℝ) * J
    have hd_pos : 0 < d := by dsimp only [d]; positivity
    have hJd : J ≤ DConst * d := by
      dsimp only [d]; unfold DConst; linarith
    obtain ⟨σ, hσ⟩ := exists_matching_lt_of_J_le hA hB hJpos.le hd_pos hJd hJ
    exact ⟨σ, fun i => (hσ i).le⟩

/-- Theorem 4 (Operator-norm form for explicit spectral decompositions):
    `C_normal ≤ 148999 / 100000 < 1.49 < π / 2`. -/
theorem theorem4_normal_matching_opNorm_of_diag {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ}
    {F G : Matrix.unitaryGroup (Fin n) ℂ} {α β : Fin n → ℂ}
    (hA : A = F.1 * Matrix.diagonal α * F.1ᴴ)
    (hB : B = G.1 * Matrix.diagonal β * G.1ᴴ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n,
      ‖β (σ i) - α i‖ ≤ (148999 / 100000 : ℝ) * ‖(Matrix.toEuclideanLin (A - B)).toContinuousLinearMap‖ := by
  let J : ℝ := ‖(Matrix.toEuclideanLin (A - B)).toContinuousLinearMap‖
  have hJ0 : 0 ≤ J := norm_nonneg _
  have hJ : ∀ w : EuclideanSpace ℂ (Fin n),
      ‖Matrix.toEuclideanLin (A - B) w‖ ^ 2 + ‖Matrix.toEuclideanLin (A - B)ᴴ w‖ ^ 2 ≤
        2 * J ^ 2 * ‖w‖ ^ 2 := by
    intro w
    have h1 : ‖Matrix.toEuclideanLin (A - B) w‖ ≤ J * ‖w‖ :=
      (Matrix.toEuclideanLin (A - B)).toContinuousLinearMap.le_opNorm w
    have h2 : ‖Matrix.toEuclideanLin (A - B)ᴴ w‖ ≤ J * ‖w‖ :=
      norm_toEuclideanLin_conjTranspose_le (A - B) w
    have hs1 : ‖Matrix.toEuclideanLin (A - B) w‖ ^ 2 ≤ (J * ‖w‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (Matrix.toEuclideanLin (A - B) w)]) h1
    have hs2 : ‖Matrix.toEuclideanLin (A - B)ᴴ w‖ ^ 2 ≤ (J * ‖w‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (Matrix.toEuclideanLin (A - B)ᴴ w)]) h2
    linarith [show (J * ‖w‖) ^ 2 = J ^ 2 * ‖w‖ ^ 2 by ring]
  exact theorem4_normal_matching_J hA hB hJ0 hJ

/-- Theorem 4 (Main self-contained theorem for all finite-dimensional complex normal matrices):
    every pair of normal complex `n × n` matrices `A, B` admits unitary diagonalizations
    `A = F D_α Fᴴ`, `B = G D_β Gᴴ` and a permutation `σ : Equiv.Perm (Fin n)` with
    `∀ i, ‖β (σ i) - α i‖ ≤ (148999 / 100000) * ‖A - B‖_2`. -/
theorem theorem4_normal_matching_opNorm {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsStarNormal A) (hB : IsStarNormal B) :
    ∃ (F G : Matrix.unitaryGroup (Fin n) ℂ) (α β : Fin n → ℂ),
      A = F.1 * Matrix.diagonal α * F.1ᴴ ∧
      B = G.1 * Matrix.diagonal β * G.1ᴴ ∧
      ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n,
        ‖β (σ i) - α i‖ ≤ (148999 / 100000 : ℝ) * ‖(Matrix.toEuclideanLin (A - B)).toContinuousLinearMap‖ := by
  obtain ⟨F, α, hFA⟩ := isStarNormal_spectral_theorem hA
  obtain ⟨G, β, hGB⟩ := isStarNormal_spectral_theorem hB
  exact ⟨F, G, α, β, hFA, hGB, theorem4_normal_matching_opNorm_of_diag hFA hGB⟩

end Sp07
