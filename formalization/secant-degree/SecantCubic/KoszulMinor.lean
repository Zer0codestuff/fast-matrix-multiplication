import SecantCubic.KoszulPacking

/-!
# A minor criterion for a family of slices

The positions may repeat. A pure input need only factor on the chosen
slices, and one ambient specialization must give the symmetric blocks.
-/

noncomputable section

namespace SecantCubic

open Finset Matrix MvPolynomial SecantThreshold.Koszul
open scoped Kronecker

variable {a b : ℕ}

abbrev Physical (a b : ℕ) := KoszulLabels a × Fin b

def blockValue (b : ℕ) (i : Fin (2 * a + 1)) (p q : Physical a b) : ℂ :=
  if p.2 = q.2 then symKoszulSlice a i p.1 q.1 else 0

theorem blockValue_symm (i : Fin (2 * a + 1)) (p q : Physical a b) :
    blockValue b i p q = blockValue b i q p := by
  unfold blockValue
  by_cases h : p.2 = q.2
  · rw [ite_eq_left h, ite_eq_left h.symm]
    exact congrArg (fun M : Matrix (KoszulLabels a) (KoszulLabels a) ℂ => M q.1 p.1)
      (symKoszulSlice_symmetric a i)
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

abbrev SlicePositions (a b : ℕ) (σ : Type) :=
  Fin (2 * a + 1) → Physical a b → Physical a b → σ

variable {σ : Type}

def koszulMatrix (s : SlicePositions a b σ) :
    Matrix ((Blade (2 * a + 1) (a + 1) × KoszulLabels a) × Fin b)
      ((Blade (2 * a + 1) a × KoszulLabels a) × Fin b) (MvPolynomial σ ℂ) :=
  Matrix.of fun r t => ∑ i : Fin (2 * a + 1),
    C (create a i r.1.1 t.1.1) * X (s i (r.1.2, r.2) (t.1.2, t.2))

theorem koszul_witness_rank (s : SlicePositions a b σ) (ha : 1 ≤ a)
    (T : σ → ℂ) (ht : ∀ i p q, T (s i p q) = blockValue b i p q) :
    2 * ((2 * a + 1).choose a) ^ 2 * b ≤ ((koszulMatrix s).map (eval T)).rank := by
  have he : (koszulMatrix s).map (eval T) = symKoszulBlock a ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℂ) := by
    ext ⟨⟨r₁, r₂⟩, j⟩ ⟨⟨s₁, s₂⟩, k⟩
    simp only [Matrix.map_apply, koszulMatrix, of_apply, map_sum, map_mul, eval_C, eval_X, ht,
      blockValue, kronecker_apply, symKoszulBlock, Matrix.sum_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero]
    by_cases h : j = k <;> simp [h]
  rw [he, ← symKoszulBlock_rank a ha]
  exact rank_kron_id_ge _ _

theorem koszul_pure_rank (s : SlicePositions a b σ) (u : σ → ℂ)
    (x : Fin (2 * a + 1) → ℂ) (y z : Physical a b → ℂ)
    (hu : ∀ i p q, u (s i p q) = x i * y p * z q) (t : ℂ) :
    (t • (koszulMatrix s).map (eval u)).rank ≤ (2 * a).choose a := by
  classical
  let n := 2 * a + 1
  let A : Matrix ((Blade n (a + 1) × KoszulLabels a) × Fin b) (Blade n (a + 1)) ℂ :=
    Matrix.of fun r j => if r.1.1 = j then t * y (r.1.2, r.2) else 0
  let B : Matrix (Blade n a) ((Blade n a × KoszulLabels a) × Fin b) ℂ :=
    Matrix.of fun j r => if j = r.1.1 then z (r.1.2, r.2) else 0
  have he : t • (koszulMatrix s).map (eval u) = A * wedge a x * B := by
    ext r c
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, koszulMatrix, of_apply,
      map_sum, map_mul, eval_C, eval_X, hu, Matrix.mul_apply, A, B, wedge, Matrix.sum_apply,
      ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq',
      ite_true, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, mem_univ, ite_true]
    exact sum_congr rfl fun i _ => by ring
  rw [he]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (wedge_rank _ _))

/-- The order of the certified minor is one plus the maximal secant rank bound. -/
theorem koszul_equation {r : ℕ} {V : Type} (s : SlicePositions a b σ)
    (ha : 1 ≤ a) (hr : r * (2 * a).choose a < 2 * ((2 * a + 1).choose a) ^ 2 * b)
    (T : σ → ℂ) (ht : ∀ i p q, T (s i p q) = blockValue b i p q)
    (X₀ : V → σ → ℂ) (hu : ∀ v, ∃ (x : Fin (2 * a + 1) → ℂ) (y z : Physical a b → ℂ),
      ∀ i p q, X₀ v (s i p q) = x i * y p * z q) :
    ∃ P : MvPolynomial σ ℂ, P ≠ 0 ∧ P.IsHomogeneous (r * (2 * a).choose a + 1) ∧
      ∀ (z : Fin r → ℂ) (v : Fin r → V), eval (fun j => ∑ i, z i * X₀ (v i) j) P = 0 := by
  classical
  have hM : ∀ i j, ((koszulMatrix s) i j).IsHomogeneous 1 := by
    intro i j
    unfold koszulMatrix
    rw [of_apply]
    apply IsHomogeneous.sum
    exact fun _ _ => (isHomogeneous_X ℂ _).C_mul _
  obtain ⟨rows, cols, hne, hhom, hvan⟩ := equation_from_linear_matrix _ hM
    (hr.trans_le (koszul_witness_rank s ha T ht))
  refine ⟨((koszulMatrix s).submatrix rows cols).det, hne, hhom, fun z v => hvan _ ?_⟩
  have hsum : (koszulMatrix s).map (eval (fun j => ∑ i, z i * X₀ (v i) j)) =
      ∑ i, z i • (koszulMatrix s).map (eval (X₀ (v i))) := by
    ext t w
    simp only [Matrix.map_apply, koszulMatrix, of_apply, map_sum, map_mul, eval_C, eval_X,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [hsum]
  have h (i : Fin r) :
      (z i • (koszulMatrix s).map (eval (X₀ (v i)))).rank ≤ (2 * a).choose a := by
    obtain ⟨x, y, w, hv⟩ := hu (v i)
    exact koszul_pure_rank s _ x y w hv _
  simpa using SecantThreshold.rank_sum_bound univ
    (fun i => z i • (koszulMatrix s).map (eval (X₀ (v i)))) h

end SecantCubic
