import SecantCubic.VeroneseChart
import SecantCubic.HigherSingleton
import SecantCubic.TupleCard
import SecantCubic.LinearMinor

noncomputable section

namespace SecantCubic

open Finset Matrix MvPolynomial Filter
open scoped Kronecker

/-- Use a common affine chart on the unused positions of a catalecticant.
This works for all positive m with 2m at most the order, including odd orders. -/
theorem veronese_flattening_exact {k m d r : ℕ} (hm : 1 ≤ m) (hk : 2 * m ≤ k)
    (hr : r < Fintype.card (MonotoneTuple d m)) :
    veroneseAlpha k d r = ((r + 1 : ℕ) : WithTop ℕ) := by
  classical
  obtain ⟨idx⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hr)
  let a := idx.val ⟨0, hm⟩
  let e : (Fin m ⊕ Fin m ⊕ Fin (k - 2 * m)) ≃ Fin k :=
    Fintype.equivOfCardEq (by simp; omega)
  let raw (p q : MonotoneTuple d m) : Fin k → Fin d :=
    Sum.elim p.val (Sum.elim q.val (fun _ => a)) ∘ e.symm
  let M : Matrix (MonotoneTuple d m) (MonotoneTuple d m) (VeronesePoly k d) :=
    Matrix.of fun p q => X (sortTuple (raw p q))
  have hpure_eval (v : Fin d → ℂ) (p q : MonotoneTuple d m) :
      M.map (eval (veronesePure v)) p q =
        veronesePure v p * veronesePure v q * (v a) ^ (k - 2 * m) := by
    simp only [Matrix.map_apply, M, of_apply, eval_X]
    have hsort := Equiv.prod_comp (Tuple.sort (raw p q)) (fun j => v (raw p q j))
    refine hsort.trans ?_
    rw [← Equiv.prod_comp e (fun j => v (raw p q j)), Fintype.prod_sum_type,
      Fintype.prod_sum_type]
    simp [raw, veronesePure, mul_assoc]
  have hpure_rank : ∀ (v : Fin d → ℂ) (c : ℂ), (c • M.map (eval (veronesePure v))).rank ≤ 1 := by
    intro v c
    let u : MonotoneTuple d m → ℂ := fun p => c * veronesePure v p
    let w : MonotoneTuple d m → ℂ := fun q => veronesePure v q * (v a) ^ (k - 2 * m)
    have hfac : c • M.map (eval (veronesePure v)) =
        (Matrix.of fun p (_ : Unit) => u p) * (Matrix.of fun (_ : Unit) q => w q) := by
      ext p q
      simp only [Matrix.smul_apply, smul_eq_mul, hpure_eval, Matrix.mul_apply, Fintype.sum_unique,
        of_apply, u, w]
      ring
    rw [hfac]
    exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width (Matrix.of fun p (_ : Unit) => u p))
  obtain ⟨v, hv0, hvli⟩ := affine_power_basis m a
  let T₀ : VeroneseTensor k d := ∑ i : MonotoneTuple d m, veronesePure (v i)
  let W : Matrix (MonotoneTuple d m) (MonotoneTuple d m) ℂ :=
    Matrix.of fun p i => veronesePure (k := m) (v i) p
  have hMT₀ : M.map (eval T₀) = W * Wᵀ := by
    ext p q
    simp only [Matrix.map_apply, M, of_apply, eval_X, T₀, Finset.sum_apply, Matrix.mul_apply,
      transpose_apply, W]
    refine sum_congr rfl fun i _ => ?_
    have h1 := hpure_eval (v i) p q
    simp only [Matrix.map_apply, M, of_apply, eval_X, hv0 i, one_pow, mul_one] at h1
    exact h1
  have hW_unit : IsUnit W := by
    apply mulVec_injective_iff_isUnit.mp
    rw [mulVec_injective_iff]
    exact hvli
  have hT₀_rank : r < (M.map (eval T₀)).rank := by
    have hWW : IsUnit (W * Wᵀ) := hW_unit.mul (isUnit_iff_isUnit_det _ |>.mpr (by
      rw [det_transpose]; exact (isUnit_iff_isUnit_det _).mp hW_unit))
    rw [hMT₀, rank_of_isUnit _ hWW]
    exact hr
  obtain ⟨rows, cols, hne, hhom, hvan⟩ :=
    equation_from_linear_matrix M (fun _ _ => isHomogeneous_X ℂ _) hT₀_rank
  have hEq : VeroneseEquation k d r (r + 1) (M.submatrix rows cols).det := by
    refine ⟨hhom, fun z u => hvan _ ?_⟩
    have hsum : M.map (eval (veroneseSecantSum r z u)) =
        ∑ i : Fin r, z i • M.map (eval (veronesePure (u i))) := by
      ext p q
      simp [M, veroneseSecantSum, Matrix.sum_apply]
    rw [hsum]
    simpa using SecantThreshold.rank_sum_bound univ
      (fun i : Fin r => z i • M.map (eval (veronesePure (u i)))) (fun i => hpure_rank (u i) (z i))
  apply le_antisymm
  · exact sInf_le ⟨r + 1, rfl, _, hne, hEq⟩
  · apply le_sInf
    rintro q ⟨n, rfl, P, hPne, hPEq⟩
    by_contra hlt
    push Not at hlt
    exact hPne (veronese_elementary k d r n (Nat.lt_succ_iff.mp (WithTop.coe_lt_coe.mp hlt)) P hPEq)

/-- Even-order `k = 2*m` (`m >= 1`) Veronese middle catalecticant theorem (Section 10):
for every `r < Fintype.card (MonotoneTuple d m)`, `veroneseAlpha (2*m) d r = r + 1`. -/
theorem veronese_even_exact {m d r : ℕ} (hm : 1 ≤ m)
    (hr : r < Fintype.card (MonotoneTuple d m)) :
    veroneseAlpha (2 * m) d r = ((r + 1 : ℕ) : WithTop ℕ) := by
  exact veronese_flattening_exact hm le_rfl hr

/-- Exact theorem in order `k >= 4` for Veronese (Section 10):
for every `k >= 4` and `r < d * (d + 1) / 2`, `veroneseAlpha k d r = r + 1`. -/
theorem veronese_ge_four_exact {k d r : ℕ} (hk : 4 ≤ k) (hr : r < d * (d + 1) / 2) :
    veroneseAlpha k d r = ((r + 1 : ℕ) : WithTop ℕ) := by
  apply veronese_flattening_exact (m := 2) (by decide) hk
  rwa [card_monotoneTuple_two]

/-- Section 10 higher-order Veronese theorem: for every `k >= 4` and fixed `c > 0`,
`veroneseAlpha k d ⌊c * d⌋ = ⌊c * d⌋ + 1` for all sufficiently large `d`. -/
theorem veronese_ge_four_asymptotic {k : ℕ} (hk : 4 ≤ k) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, veroneseAlpha k d ⌊c * (d : ℝ)⌋₊ = ((⌊c * (d : ℝ)⌋₊ + 1 : ℕ) : WithTop ℕ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 * c)),
    eventually_ge_atTop 1] with d hd hd1
  apply veronese_ge_four_exact hk
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have h2 : 2 * ⌊c * (d : ℝ)⌋₊ + 2 ≤ d * (d + 1) := by
    have hlt : 2 * ⌊c * (d : ℝ)⌋₊ < d * d := by
      have hfl : (⌊c * (d : ℝ)⌋₊ : ℝ) ≤ c * (d : ℝ) := Nat.floor_le (by positivity)
      have := mul_lt_mul_of_pos_right hd hd0
      have hh : 2 * (⌊c * (d : ℝ)⌋₊ : ℝ) < (d : ℝ) * d := by nlinarith
      exact_mod_cast hh
    nlinarith
  omega

end SecantCubic
