import SecantCubic.Polarization
import SecantThreshold.Flattening
import SecantThreshold.Phase
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section

namespace SecantCubic

open Finset Matrix MvPolynomial Filter
open scoped Kronecker

/-- Helper: a linear matrix `M` over `MvPolynomial σ ℂ` of rank `<= r` on `secantSum r`
and rank `> r` at some witness `T₀` yields a nonzero homogeneous degree-`(r + 1)` equation! -/
theorem equation_from_linear_matrix {σ I J : Type} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial σ ℂ))
    (hM_hom : ∀ i j, (M i j).IsHomogeneous 1)
    {r : ℕ} {T₀ : σ → ℂ} (hT₀ : r < (M.map (eval T₀)).rank) :
    ∃ (rows : Fin (r + 1) → I) (cols : Fin (r + 1) → J),
      let P := (M.submatrix rows cols).det
      P ≠ 0 ∧ P.IsHomogeneous (r + 1) ∧
      ∀ T : σ → ℂ, (M.map (eval T)).rank ≤ r → eval T P = 0 := by
  classical
  obtain ⟨r0, c0, hdet0⟩ := SecantThreshold.rank_minor (M.map (eval T₀))
  let R := (M.map (eval T₀)).rank
  have hrR : r + 1 ≤ R := hT₀
  -- Invertible `R x R` matrix `B = (M(T₀)).submatrix r0 c0` has full rank `R >= r + 1`.
  -- Its first `r + 1` rows have rank `r + 1`, hence contain an invertible `(r + 1) x (r + 1)` minor!
  let emb : Fin (r + 1) → Fin R := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hrR⟩
  let rows : Fin (r + 1) → I := r0 ∘ emb
  let B := ((M.map (eval T₀)).submatrix rows c0)
  have hB_rank : B.rank = r + 1 := by
    have hli0 := linearIndependent_rows_of_det_ne_zero hdet0
    have hli : LinearIndependent ℂ B.row := hli0.comp emb (by
      intro a b h
      exact Fin.ext (show a.val = b.val from congrArg (fun u : Fin R => u.val) h))
    simpa [Fintype.card_fin] using hli.rank_matrix
  obtain ⟨r1, c1, hdet1⟩ := SecantThreshold.rank_minor B
  -- `r1 : Fin B.rank -> Fin (r + 1)` is a bijection since `B.rank = r + 1`!
  let eqvR : Fin (r + 1) ≃ Fin B.rank := Fintype.equivOfCardEq (by simp [hB_rank])
  let cols : Fin (r + 1) → J := c0 ∘ c1 ∘ eqvR
  let rs : Fin (r + 1) → I := rows ∘ r1 ∘ eqvR
  refine ⟨rs, cols, ?_, ?_, ?_⟩
  · intro hzero
    have hev := (eval T₀).map_det (M.submatrix rs cols)
    rw [hzero, map_zero] at hev
    change 0 = ((B.submatrix r1 c1).submatrix eqvR eqvR).det at hev
    rw [det_submatrix_equiv_self] at hev
    exact hdet1 hev.symm
  · -- Homogeneous of degree `r + 1`
    simpa [Fintype.card_fin] using SecantThreshold.det_homogeneous (M.submatrix rs cols)
      (fun i j => hM_hom (rs i) (cols j))
  · -- Vanishes whenever `rank (M(T)) <= r`
    intro T hTrank
    rw [RingHom.map_det]
    by_contra hne
    have hrk := rank_of_det_ne_zero hne
    rw [Fintype.card_fin] at hrk
    change ((M.map (eval T)).submatrix rs cols).rank = r + 1 at hrk
    have hle := (rank_submatrix_le_of_finite_width (M.map (eval T)) rs cols).trans hTrank
    omega

end SecantCubic
