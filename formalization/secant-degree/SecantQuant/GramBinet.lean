import SecantQuant.Potential
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace SecantQuant
open Finset Matrix
open scoped Classical ComplexOrder

/-! ## Cauchy-Binet Gram determinant identity, greedy orthogonal scan, and Eq. (10) -/

/-- Exact Cauchy-Binet identity for the Gram matrix `B * Bᴴ` of any `r × N` complex matrix `B`:
`(B * Bᴴ).det = sum_{|I| = r} ‖det (B.submatrix id (I.orderEmbOfFin hI))‖^2`. -/
theorem cauchy_binet_gram {r N : ℕ} (B : Matrix (Fin r) (Fin N) ℂ) :
    (B * Bᴴ).det =
      ∑ I : {I : Finset (Fin N) // I.card = r},
        ((‖(B.submatrix id (I.1.orderEmbOfFin I.2)).det‖ ^ 2 : ℝ) : ℂ) := by
  -- Expand det(B * Bᴴ) = ∑ f : Fin r -> Fin N, (∏ a, star (B a (f a))) * det(B[:, f])
  have hexp1 : (B * Bᴴ).det =
      ∑ f : Fin r → Fin N,
        (∏ a : Fin r, star (B a (f a))) * (B.submatrix id f).det := by
    rw [Matrix.det_apply]
    have hterm : ∀ σ : Equiv.Perm (Fin r),
        (Equiv.Perm.sign σ : ℤ) • (∏ a : Fin r, (B * Bᴴ) (σ a) a) =
        ∑ f : Fin r → Fin N,
          (∏ a : Fin r, star (B a (f a))) *
            ((Equiv.Perm.sign σ : ℤ) • ∏ a : Fin r, B (σ a) (f a)) := by
      intro σ
      have hprod : ∏ a : Fin r, (B * Bᴴ) (σ a) a =
          ∑ f : Fin r → Fin N, ∏ a : Fin r, B (σ a) (f a) * star (B a (f a)) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [Fintype.prod_sum]
      rw [hprod, Finset.smul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib]
      simp only [zsmul_eq_mul]
      ring
    simp only [Units.smul_def]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_sum, Matrix.det_apply]
    simp only [Units.smul_def, submatrix_apply, id_eq]
  rw [hexp1]
  -- Non-injective f have duplicate columns in B.submatrix id f, hence det = 0
  have hinj_only : ∑ f : Fin r → Fin N, (∏ a : Fin r, star (B a (f a))) * (B.submatrix id f).det =
      ∑ f ∈ Finset.univ.filter (Function.Injective (α := Fin r) (β := Fin N)),
        (∏ a : Fin r, star (B a (f a))) * (B.submatrix id f).det := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hnot => ?_
    have hni : ¬ Function.Injective f := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨a, b, hfab, hab⟩ := hni
    have hdet0 : (B.submatrix id f).det = 0 :=
      Matrix.det_zero_of_column_eq hab (fun i => by simp [Matrix.submatrix_apply, hfab])
    rw [hdet0, mul_zero]
  rw [hinj_only]
  -- Bijection between injective f : Fin r -> Fin N and pairs (I, τ) with |I| = r, τ : Perm (Fin r)
  let emb : {I : Finset (Fin N) // I.card = r} × Equiv.Perm (Fin r) → (Fin r → Fin N) :=
    fun p => (p.1.1.orderEmbOfFin p.1.2 : Fin r → Fin N) ∘ p.2
  have hreidx : ∑ f ∈ Finset.univ.filter (Function.Injective (α := Fin r) (β := Fin N)),
      (∏ a : Fin r, star (B a (f a))) * (B.submatrix id f).det =
      ∑ p : {I : Finset (Fin N) // I.card = r} × Equiv.Perm (Fin r),
        (∏ a : Fin r, star (B a (emb p a))) * (B.submatrix id (emb p)).det := by
    symm
    refine Finset.sum_bij (fun p _ => emb p) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (p.1.1.orderEmbOfFin p.1.2).injective.comp p.2.injective⟩
    · intro ⟨I₁, τ₁⟩ _ ⟨I₂, τ₂⟩ _ heq
      have himg : I₁.1 = I₂.1 := by
        have h1 : Finset.univ.image (emb (I₁, τ₁)) = I₁.1 := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, emb, Function.comp_apply]
          constructor
          · rintro ⟨a, rfl⟩
            have h := Set.mem_range_self (f := I₁.1.orderEmbOfFin I₁.2) (τ₁ a)
            rwa [Finset.range_orderEmbOfFin] at h
          · intro hx
            have : x ∈ Set.range (I₁.1.orderEmbOfFin I₁.2) := by
              rw [Finset.range_orderEmbOfFin]; exact hx
            obtain ⟨b, rfl⟩ := this
            exact ⟨τ₁.symm b, by simp⟩
        have h2 : Finset.univ.image (emb (I₂, τ₂)) = I₂.1 := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, emb, Function.comp_apply]
          constructor
          · rintro ⟨a, rfl⟩
            have h := Set.mem_range_self (f := I₂.1.orderEmbOfFin I₂.2) (τ₂ a)
            rwa [Finset.range_orderEmbOfFin] at h
          · intro hx
            have : x ∈ Set.range (I₂.1.orderEmbOfFin I₂.2) := by
              rw [Finset.range_orderEmbOfFin]; exact hx
            obtain ⟨b, rfl⟩ := this
            exact ⟨τ₂.symm b, by simp⟩
        rw [← h1, heq, h2]
      have hI : I₁ = I₂ := Subtype.ext himg
      subst hI
      refine Prod.ext rfl (Equiv.ext fun a => ?_)
      exact (I₁.1.orderEmbOfFin I₁.2).injective (congrFun heq a)
    · intro f hf
      have hf_inj := (Finset.mem_filter.mp hf).2
      let I : Finset (Fin N) := Finset.univ.image f
      have hIcard : I.card = r := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
      let eI := I.orderEmbOfFin hIcard
      have hrange : ∀ a : Fin r, ∃ b : Fin r, eI b = f a := fun a => by
        have : f a ∈ Set.range eI := by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
        exact this
      let g : Fin r → Fin r := fun a => (hrange a).choose
      have hg_spec : ∀ a, eI (g a) = f a := fun a => (hrange a).choose_spec
      have hg_inj : Function.Injective g := fun a₁ a₂ h => hf_inj (by rw [← hg_spec a₁, ← hg_spec a₂, h])
      let τ : Equiv.Perm (Fin r) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
      exact ⟨(⟨I, hIcard⟩, τ), Finset.mem_univ _, funext fun a => hg_spec a⟩
  rw [hreidx, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ => ?_
  set M : Matrix (Fin r) (Fin r) ℂ := B.submatrix id (I.1.orderEmbOfFin I.2)
  have hcol : ∀ τ : Equiv.Perm (Fin r),
      (B.submatrix id (emb (I, τ))).det = ((Equiv.Perm.sign τ : ℤ) : ℂ) * M.det := by
    intro τ
    have hsub : B.submatrix id (emb (I, τ)) = M.submatrix id τ := by
      ext i j; simp [M, emb, Matrix.submatrix_apply]
    rw [hsub, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose]
  simp_rw [hcol, ← mul_assoc]
  rw [← Finset.sum_mul]
  have hstar_det : ∑ τ : Equiv.Perm (Fin r),
      (∏ a : Fin r, star (B a (emb (I, τ) a))) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = star M.det := by
    rw [← Matrix.det_transpose, Matrix.det_apply, star_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul, star_mul', star_intCast, star_prod,
      Matrix.transpose_apply, M, emb, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    ring
  rw [hstar_det, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

end SecantQuant
