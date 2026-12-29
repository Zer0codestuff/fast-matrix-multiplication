import SecantDegree.Polynomial
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section
namespace SecantThreshold
open Matrix Module Finset
open scoped Classical
variable {I J E : Type} [Fintype I] [Fintype J]

theorem rank_minor (A : Matrix I J ℂ) :
    ∃ (r : Fin A.rank → I) (c : Fin A.rank → J), (A.submatrix r c).det ≠ 0 := by
  obtain ⟨K,f,hf,hs,hi⟩ := exists_linearIndependent' ℂ A.row
  let := Fintype.ofInjective f hf
  let e := Fintype.equivOfCardEq (α := Fin A.rank) (β := K)
    (by rw [Fintype.card_fin,← A.finrank_span_range_row,← hs,finrank_span_eq_card hi])
  let r := f ∘ e
  let B := A.submatrix r id
  have hb : B.rank = Fintype.card (Fin A.rank) :=
    LinearIndependent.rank_matrix (M := B) (hi.comp e e.injective)
  obtain ⟨L,g,hg,ht,hj⟩ := exists_linearIndependent' ℂ B.col
  let := Fintype.ofInjective g hg
  let d := Fintype.equivOfCardEq (α := Fin A.rank) (β := L)
    (by rw [← hb,← B.finrank_span_range_col,← ht,finrank_span_eq_card hj])
  refine ⟨r,g ∘ d, isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp
    (mulVec_injective_iff_isUnit.mp (mulVec_injective_iff.mpr ?_)))⟩
  exact hj.comp d d.injective

open MvPolynomial in
private theorem preserveRank (A : Matrix I J (MvPolynomial E ℂ)) (z : E → ℂ) :
    ∃ p : MvPolynomial E ℂ, p ≠ 0 ∧ ∀ y, eval y p ≠ 0 →
      (A.map (eval z)).rank ≤ (A.map (eval y)).rank := by
  obtain ⟨r,c,h⟩ := rank_minor (A.map (eval z))
  refine ⟨(A.submatrix r c).det, ?_, ?_⟩
  · intro hz
    apply h
    have := (eval z).map_det (A.submatrix r c)
    rw [hz, map_zero] at this
    exact this.symm
  · intro y hy
    rw [RingHom.map_det] at hy
    have e : ((A.map (eval y)).submatrix r c).rank = _ := rank_of_det_ne_zero hy
    rw [Fintype.card_fin] at e
    exact e.symm.le.trans (rank_submatrix_le_of_finite_width _ _ _)

variable [Fintype E]
def pencil (S : E → Matrix I J ℂ) (z : E → ℂ) : Matrix I J ℂ :=
  ∑ e, z e • S e

def restrictRows (A : Matrix I J ℂ) (s : Finset I) := A.submatrix (fun i : s => i.val) id

open MvPolynomial in
/-- Simultaneous genericity even for all row subsets. -/
theorem generic_pencil (S : E → Matrix I J ℂ) :
    ∃ z, ∀ s y, (restrictRows (pencil S y) s).rank ≤ (restrictRows (pencil S z) s).rank := by
  let A (s : Finset I) : Matrix s J (MvPolynomial E ℂ) :=
    Matrix.of fun i j => ∑ e, X e * C (S e i j)
  have he (s : Finset I) (z : E → ℂ) :
      (A s).map (eval z) = restrictRows (pencil S z) s := by
    ext i j
    simp [A, restrictRows, pencil, Matrix.sum_apply]
  have one (s : Finset I) : ∃ p : MvPolynomial E ℂ, p ≠ 0 ∧ ∀ z, eval z p ≠ 0 →
      ∀ y, (restrictRows (pencil S y) s).rank ≤ (restrictRows (pencil S z) s).rank := by
    let P (n : ℕ) := ∃ y, ((A s).map (eval y)).rank = n
    obtain ⟨y,hy⟩ : P (Nat.findGreatest P (Fintype.card J)) :=
      Nat.findGreatest_spec ((A s).map (eval (0 : E → ℂ))).rank_le_card_width ⟨0,rfl⟩
    obtain ⟨p,hp,h⟩ := preserveRank (A s) y
    refine ⟨p,hp, fun z hz x => ?_⟩
    rw [← he, ← he]
    exact le_trans (by rw [hy]; exact Nat.le_findGreatest (rank_le_card_width _) ⟨x,rfl⟩)
      (h z hz)
  choose p hp h using one
  have hn : ∏ s, p s ≠ 0 := prod_ne_zero_iff.mpr (fun s _ => hp s)
  by_contra! hbad
  apply hn
  apply MvPolynomial.funext
  intro z
  rw [map_prod,map_zero]
  obtain ⟨s,y,hy⟩ := hbad z
  exact prod_eq_zero (mem_univ s) (by_contra fun hz => hy.not_ge (h s z hz y))

private def augment (A : Matrix I J ℂ) (v : I → ℂ) : Matrix I (Option J) ℂ :=
  Matrix.of fun i j => j.elim (v i) (A i)

omit [Fintype I] in
private theorem aug_le (A : Matrix I J ℂ) (v : I → ℂ)
    (h : v ∈ A.mulVecLin.range) : (augment A v).rank ≤ A.rank := by
  rw [← finrank_span_range_col, ← finrank_range_mulVecLin]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨_ | j,rfl⟩
  · exact h
  · rw [range_mulVecLin]
    exact Submodule.subset_span ⟨j,rfl⟩

/-- Adjoin Bx as a column. For t nonzero this does not increase rank, so
the same holds at zero by polynomial minors. This is the kernel-to-image form
of the compression identity (1-U) B (1-V) = 0. -/
theorem maximal_compression (A B : Matrix I J ℂ)
    (h : ∀ t : ℂ, (A + t • B).rank ≤ A.rank) (x : J → ℂ) (hx : A *ᵥ x = 0) :
    B *ᵥ x ∈ A.mulVecLin.range := by
  let v := B *ᵥ x
  let D : Matrix I (Option J) (MvPolynomial Unit ℂ) :=
    Matrix.of fun i j => j.elim (MvPolynomial.C (v i)) fun k =>
      MvPolynomial.C (A i k) + MvPolynomial.X () * MvPolynomial.C (B i k)
  have hd (z : Unit → ℂ) :
      D.map (MvPolynomial.eval z) = augment (A + z () • B) v := by
    ext i j
    cases j <;> simp [D, augment]
  obtain ⟨p,hp,hr⟩ := preserveRank D 0
  have ex : ∃ z : Unit → ℂ, z () ≠ 0 ∧ MvPolynomial.eval z p ≠ 0 := by
    by_contra! hf
    apply mul_ne_zero (MvPolynomial.X_ne_zero (R := ℂ) ()) hp
    apply MvPolynomial.funext
    intro z
    rw [map_mul,MvPolynomial.eval_X,map_zero]
    by_cases hz : z () = 0
    · rw [hz,zero_mul]
    · rw [hf z hz,mul_zero]
  obtain ⟨z,hz,hp'⟩ := ex
  have hv : v ∈ (A + z () • B).mulVecLin.range := by
    apply ((LinearMap.range _).smul_mem_iff hz).mp
    exact ⟨x, by rw [mulVecLin_apply,add_mulVec,hx,zero_add,smul_mulVec]⟩
  specialize hr z hp'
  rw [hd,hd,Pi.zero_apply,zero_smul,add_zero] at hr
  have le := hr.trans ((aug_le _ _ hv).trans (h _))
  have eq : A.mulVecLin.range = (augment A v).mulVecLin.range := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [range_mulVecLin,range_mulVecLin]
      exact Submodule.span_mono (by rintro _ ⟨j,rfl⟩; exact ⟨some j,rfl⟩)
    · rwa [finrank_range_mulVecLin,finrank_range_mulVecLin]
  rw [eq,range_mulVecLin]
  exact Submodule.subset_span ⟨none,rfl⟩
end SecantThreshold
