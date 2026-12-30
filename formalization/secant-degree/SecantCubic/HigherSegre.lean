import SecantCubic.HigherSpaces
import SecantCubic.LinearMinor

noncomputable section

namespace SecantCubic

open Finset Matrix MvPolynomial Filter
open scoped Kronecker

/-- Exact theorem in order `k >= 4` for Segre (Section 10):
for every `k >= 4` and `r < d^2`, `segreAlpha k d r = r + 1` (and hence for every fixed `c > 0`,
`segreAlpha k d ⌊c * d⌋ = ⌊c * d⌋ + 1` for all sufficiently large `d`). -/
theorem segre_ge_four_exact {k d r : ℕ} (hk : 4 ≤ k) (hr : r < d ^ 2) :
    segreAlpha k d r = ((r + 1 : ℕ) : WithTop ℕ) := by
  classical
  have hd : 0 < d := by
    by_contra h0; push Not at h0; interval_cases d; simp at hr
  -- Flatten first 2 factors `(Fin d x Fin d)` against remaining `k - 2` factors `(Fin (k - 2) -> Fin d)`!
  let splitIdx (p : Fin d × Fin d) (q : Fin (k - 2) → Fin d) : Fin k → Fin d := fun j =>
    if h0 : j.val = 0 then p.1
    else if h1 : j.val = 1 then p.2
    else q ⟨j.val - 2, by omega⟩
  let M : Matrix (Fin d × Fin d) (Fin (k - 2) → Fin d) (SegrePoly k d) :=
    Matrix.of fun p q => X (splitIdx p q)
  -- Embed `Fin d x Fin d` into `Fin (k - 2) -> Fin d` using first two remaining coordinates (since `k - 2 >= 2`)!
  let emb (p : Fin d × Fin d) : Fin (k - 2) → Fin d := fun j =>
    if j.val = 0 then p.1 else if j.val = 1 then p.2 else ⟨0, hd⟩
  -- Construct `T₀` so `(M(T₀)).submatrix id emb = 1` (identity of size `d^2`)!
  let T₀ : SegreTensor k d := fun idx =>
    if idx ⟨0, by omega⟩ = idx ⟨2, by omega⟩ ∧
       idx ⟨1, by omega⟩ = idx ⟨3, by omega⟩
    then 1 else 0
  have hM_T₀ : (M.map (eval T₀)).submatrix id emb = 1 := by
    ext p₁ p₂
    simp only [Matrix.submatrix_apply, id_eq, Matrix.map_apply, M, of_apply, eval_X,
      Matrix.one_apply, T₀, splitIdx, emb]
    by_cases h : p₁ = p₂
    · subst h; simp
    · rw [ite_eq_right h]
      apply ite_eq_right
      rintro ⟨h1, h2⟩
      exact h (Prod.ext h1 h2)
  have hT₀_rank : r < (M.map (eval T₀)).rank := by
    have h1 : ((M.map (eval T₀)).submatrix id emb).rank = d ^ 2 := by
      rw [hM_T₀, rank_one, Fintype.card_prod, Fintype.card_fin, sq]
    have hle : ((M.map (eval T₀)).submatrix id emb).rank ≤ (M.map (eval T₀)).rank :=
      rank_submatrix_le_of_finite_width _ _ _
    omega
  -- On every pure tensor, `M` has rank `<= 1`, so on `segreSecantSum r`, rank `<= r`!
  have hpure_rank : ∀ (v : SegreFactors k d) (c : ℂ), (c • M.map (eval (segrePure v))).rank ≤ 1 := by
    intro v c
    let u : Fin d × Fin d → ℂ := fun p => c * v ⟨0, by omega⟩ p.1 * v ⟨1, by omega⟩ p.2
    let w : (Fin (k - 2) → Fin d) → ℂ := fun q =>
      ∏ j : Fin (k - 2), v ⟨j.val + 2, by omega⟩ (q j)
    have hfac : c • M.map (eval (segrePure v)) =
        (Matrix.of fun p (_ : Unit) => u p) * (Matrix.of fun (_ : Unit) q => w q) := by
      ext p q
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, M, of_apply, eval_X,
        Matrix.mul_apply, Fintype.sum_unique, segrePure, u, w]
      -- Split `∏ j : Fin k` into `j = 0`, `j = 1`, and `j >= 2`
      let e : Fin k ≃ Unit ⊕ Unit ⊕ Fin (k - 2) :=
        { toFun := fun j =>
            if h0 : j.val = 0 then Sum.inl ()
            else if h1 : j.val = 1 then Sum.inr (Sum.inl ())
            else Sum.inr (Sum.inr ⟨j.val - 2, by omega⟩)
          invFun := Sum.elim (fun _ => ⟨0, by omega⟩)
            (Sum.elim (fun _ => ⟨1, by omega⟩) (fun j => ⟨j.val + 2, by omega⟩))
          left_inv := fun j => by
            by_cases h0 : j.val = 0
            · simp [h0]; exact Fin.ext h0.symm
            · by_cases h1 : j.val = 1
              · simp [h0, h1]; exact Fin.ext h1.symm
              · simp [h0, h1]; exact Fin.ext (show j.val - 2 + 2 = j.val by omega)
          right_inv := fun x => by
            rcases x with ⟨⟩ | (⟨⟩ | ⟨j, hj⟩) <;> simp }
      have hprod := Equiv.prod_comp e.symm (fun j : Fin k => v j (splitIdx p q j))
      rw [← hprod, Fintype.prod_sum_type, Fintype.prod_sum_type]
      simp only [Fintype.prod_unique, Sum.elim_inl, Sum.elim_inr, e, splitIdx,
        Equiv.coe_fn_symm_mk, dite_true, show (1 : ℕ) ≠ 0 by omega, dite_false]
      have hrest : (∏ x : Fin (k - 2), v ⟨x.val + 2, by omega⟩
          (if h0 : x.val + 2 = 0 then p.1 else if h1 : x.val + 2 = 1 then p.2 else q ⟨x.val + 2 - 2, by omega⟩)) =
          ∏ x : Fin (k - 2), v ⟨x.val + 2, by omega⟩ (q x) := by
        refine prod_congr rfl fun x _ => ?_
        simp [show x.val + 2 ≠ 0 by omega, show x.val + 2 ≠ 1 by omega]
      rw [hrest]
      ring
    rw [hfac]
    exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width (Matrix.of fun p (_ : Unit) => u p))
  obtain ⟨rows, cols, hne, hhom, hvan⟩ :=
    equation_from_linear_matrix M (fun _ _ => isHomogeneous_X ℂ _) hT₀_rank
  have hEq : SegreEquation k d r (r + 1) (M.submatrix rows cols).det := by
    refine ⟨hhom, fun z v => hvan _ ?_⟩
    have hsum : M.map (eval (segreSecantSum r z v)) =
        ∑ i : Fin r, z i • M.map (eval (segrePure (v i))) := by
      ext p q
      simp [M, segreSecantSum, Matrix.sum_apply]
    rw [hsum]
    simpa using SecantThreshold.rank_sum_bound univ
      (fun i : Fin r => z i • M.map (eval (segrePure (v i)))) (fun i => hpure_rank (v i) (z i))
  -- Assemble `segreAlpha k d r = r + 1`
  apply le_antisymm
  · exact sInf_le ⟨r + 1, rfl, _, hne, hEq⟩
  · apply le_sInf
    rintro q ⟨n, rfl, P, hPne, hPEq⟩
    by_contra hlt
    push Not at hlt
    exact hPne (segre_elementary k d r n (Nat.lt_succ_iff.mp (WithTop.coe_lt_coe.mp hlt)) P hPEq)

/-- Section 10 higher-order Segre theorem: for every `k >= 4` and fixed `c > 0`,
`segreAlpha k d ⌊c * d⌋ = ⌊c * d⌋ + 1` for all sufficiently large `d`. -/
theorem segre_ge_four_asymptotic {k : ℕ} (hk : 4 ≤ k) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, segreAlpha k d ⌊c * (d : ℝ)⌋₊ = ((⌊c * (d : ℝ)⌋₊ + 1 : ℕ) : WithTop ℕ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop c),
    eventually_ge_atTop 1] with d hd hd1
  apply segre_ge_four_exact hk
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hlt : (⌊c * (d : ℝ)⌋₊ : ℝ) < (d : ℝ) ^ 2 := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ c * (d : ℝ))
    have : c * (d : ℝ) < (d : ℝ) * (d : ℝ) := mul_lt_mul_of_pos_right hd hd0
    linarith [sq (d : ℝ)]
  exact_mod_cast hlt

/-- Even-order `k = 2*m` (`m >= 1`) Segre catalecticant theorem (Section 10):
for every `r < d^m`, `segreAlpha (2*m) d r = r + 1`. -/
theorem segre_even_exact {m d r : ℕ} (hm : 1 ≤ m) (hr : r < d ^ m) :
    segreAlpha (2 * m) d r = ((r + 1 : ℕ) : WithTop ℕ) := by
  classical
  let splitIdx (p q : Fin m → Fin d) : Fin (2 * m) → Fin d := fun j =>
    if h : j.val < m then p ⟨j.val, h⟩ else q ⟨j.val - m, by omega⟩
  let M : Matrix (Fin m → Fin d) (Fin m → Fin d) (SegrePoly (2 * m) d) :=
    Matrix.of fun p q => X (splitIdx p q)
  let T₀ : SegreTensor (2 * m) d := fun idx =>
    if ∀ j : Fin m, idx ⟨j.val, by omega⟩ = idx ⟨j.val + m, by omega⟩ then 1 else 0
  have hMT₀ : M.map (eval T₀) = 1 := by
    ext p q
    simp only [Matrix.map_apply, M, of_apply, eval_X, Matrix.one_apply, T₀, splitIdx]
    by_cases h : p = q
    · subst h
      rw [ite_eq_left rfl]
      apply ite_eq_left
      intro j
      simp [j.isLt, show ¬ (j.val + m < m) by omega]
    · rw [ite_eq_right h]
      apply ite_eq_right
      intro hall
      apply h; funext j
      have hj := hall j
      simpa [j.isLt, show ¬ (j.val + m < m) by omega] using hj
  have hT₀_rank : r < (M.map (eval T₀)).rank := by
    rw [hMT₀, rank_one, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hr
  have hpure_rank : ∀ (v : SegreFactors (2 * m) d) (c : ℂ), (c • M.map (eval (segrePure v))).rank ≤ 1 := by
    intro v c
    let u : (Fin m → Fin d) → ℂ := fun p => c * ∏ j : Fin m, v ⟨j.val, by omega⟩ (p j)
    let w : (Fin m → Fin d) → ℂ := fun q => ∏ j : Fin m, v ⟨j.val + m, by omega⟩ (q j)
    have hfac : c • M.map (eval (segrePure v)) =
        (Matrix.of fun p (_ : Unit) => u p) * (Matrix.of fun (_ : Unit) q => w q) := by
      ext p q
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, M, of_apply, eval_X,
        Matrix.mul_apply, Fintype.sum_unique, segrePure, u, w]
      let e : Fin (2 * m) ≃ Fin m ⊕ Fin m :=
        { toFun := fun j => if h : j.val < m then Sum.inl ⟨j.val, h⟩ else Sum.inr ⟨j.val - m, by omega⟩
          invFun := Sum.elim (fun j => ⟨j.val, by omega⟩) (fun j => ⟨j.val + m, by omega⟩)
          left_inv := fun j => by
            by_cases h : j.val < m
            · simp [h]
            · simp [h]; exact Fin.ext (show j.val - m + m = j.val by omega)
          right_inv := fun x => by rcases x with ⟨j, hj⟩ | ⟨j, hj⟩ <;> simp [hj, show ¬ (j + m < m) by omega] }
      rw [← Equiv.prod_comp e.symm (fun j => v j (splitIdx p q j)), Fintype.prod_sum_type]
      have h1 : (∏ j : Fin m, v (e.symm (Sum.inl j)) (splitIdx p q (e.symm (Sum.inl j)))) =
          ∏ j : Fin m, v ⟨j.val, by omega⟩ (p j) :=
        prod_congr rfl fun j _ => by simp [e, splitIdx, j.isLt]
      have h2 : (∏ j : Fin m, v (e.symm (Sum.inr j)) (splitIdx p q (e.symm (Sum.inr j)))) =
          ∏ j : Fin m, v ⟨j.val + m, by omega⟩ (q j) :=
        prod_congr rfl fun j _ => by simp [e, splitIdx, show ¬ (j.val + m < m) by omega]
      rw [h1, h2]; ring
    rw [hfac]
    exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width (Matrix.of fun p (_ : Unit) => u p))
  obtain ⟨rows, cols, hne, hhom, hvan⟩ :=
    equation_from_linear_matrix M (fun _ _ => isHomogeneous_X ℂ _) hT₀_rank
  have hEq : SegreEquation (2 * m) d r (r + 1) (M.submatrix rows cols).det := by
    refine ⟨hhom, fun z v => hvan _ ?_⟩
    have hsum : M.map (eval (segreSecantSum r z v)) =
        ∑ i : Fin r, z i • M.map (eval (segrePure (v i))) := by
      ext p q; simp [M, segreSecantSum, Matrix.sum_apply]
    rw [hsum]
    simpa using SecantThreshold.rank_sum_bound univ
      (fun i : Fin r => z i • M.map (eval (segrePure (v i)))) (fun i => hpure_rank (v i) (z i))
  apply le_antisymm
  · exact sInf_le ⟨r + 1, rfl, _, hne, hEq⟩
  · apply le_sInf
    rintro q ⟨n, rfl, P, hPne, hPEq⟩
    by_contra hlt
    push Not at hlt
    exact hPne (segre_elementary (2 * m) d r n (Nat.lt_succ_iff.mp (WithTop.coe_lt_coe.mp hlt)) P hPEq)

end SecantCubic
