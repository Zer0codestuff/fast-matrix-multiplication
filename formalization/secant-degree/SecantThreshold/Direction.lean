import SecantThreshold.Flattening

noncomputable section
namespace SecantThreshold
open Matrix Finset SecantDegree

/-- Polynomial degree on every affine line in a pure direction. -/
def Budget {D : Fin 3 → ℕ} (a : ℕ) (F : Poly D) : Prop :=
  ∀ (T : Tensor D) (v : Factors D), ∃ g : Polynomial ℂ, g.natDegree ≤ a ∧
    ∀ z : ℂ, MvPolynomial.eval (T + z • rankOne v) F = g.eval z

theorem Budget.mul {D : Fin 3 → ℕ} {a b : ℕ} {F G : Poly D}
    (hf : Budget a F) (hg : Budget b G) : Budget (a+b) (F*G) := by
  intro T v
  obtain ⟨f,hf,ef⟩ := hf T v
  obtain ⟨g,hg,eg⟩ := hg T v
  exact ⟨f*g,Polynomial.natDegree_mul_le.trans (Nat.add_le_add hf hg),
    fun z => by rw [map_mul,ef,eg,Polynomial.eval_mul]⟩

theorem Budget.pow {D : Fin 3 → ℕ} {a : ℕ} {F : Poly D}
    (hf : Budget a F) (k : ℕ) : Budget (a*k) (F^k) := by
  intro T v
  obtain ⟨f,hf,ef⟩ := hf T v
  exact ⟨f^k,by rw [Polynomial.natDegree_pow,mul_comm];gcongr,
    fun z => by rw [map_pow,ef,Polynomial.eval_pow]⟩

variable {I : Type} [Fintype I] [DecidableEq I]

def mixedRows (A B : Matrix I I ℂ) (s : Finset I) : Matrix I I ℂ :=
  Matrix.of (s.piecewise B.row A.row)

theorem det_line (A B : Matrix I I ℂ) (z : ℂ) :
    (A + z • B).det = ∑ s : Finset I, (mixedRows A B s).det * z^s.card := by
  rw [add_comm]
  change detRowAlternating.toMultilinearMap ((z • B).row + A.row) = _
  rw [MultilinearMap.map_add_univ]
  refine sum_congr rfl fun s _ => ?_
  let v (i : I) := if i ∈ s then z else 1
  have he : Matrix.of (s.piecewise (z • B).row A.row) =
      Matrix.of (fun i j => v i * mixedRows A B s i j) := by
    ext i j
    by_cases h : i ∈ s <;> simp [mixedRows,v,h,Finset.piecewise,Matrix.row]
  change (Matrix.of (s.piecewise (z • B).row A.row)).det = _
  rw [he,det_mul_column,mul_comm]
  congr 1
  simp [v,prod_ite_mem]

theorem mixedRows_zero (A B : Matrix I I ℂ) (s : Finset I) (h : B.rank < s.card) :
    (mixedRows A B s).det = 0 := by
  by_contra hn
  have hi := (linearIndependent_rows_of_det_ne_zero hn).comp
    (fun i : s => i.val) Subtype.val_injective
  let R := B.submatrix (fun i : s => i.val) id
  have he : R.row = (mixedRows A B s).row ∘ (fun i : s => i.val) := by
    funext i j
    change B i j = (s.piecewise B.row A.row) i j
    rw [piecewise_eq_of_mem _ _ _ i.property]
    rfl
  rw [← he] at hi
  have hr := B.rank_submatrix_le_of_finite_width (fun i : s => i.val) id
  change R.rank ≤ _ at hr
  rw [hi.rank_matrix,Fintype.card_coe] at hr
  exact h.not_ge hr

theorem det_budget (A B : Matrix I I ℂ) {a : ℕ} (h : B.rank ≤ a) :
    ∃ g : Polynomial ℂ, g.natDegree ≤ a ∧ ∀ z : ℂ, (A + z • B).det = g.eval z := by
  refine ⟨∑ s : Finset I, Polynomial.C (mixedRows A B s).det * Polynomial.X^s.card,?_,?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro s _
    by_cases hs : s.card ≤ a
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simpa)
    · simp [mixedRows_zero _ _ _ (lt_of_le_of_lt h (not_le.mp hs))]
  · intro z
    simp [det_line,Polynomial.eval_finsetSum]
end SecantThreshold
