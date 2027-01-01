import PhysicalBound
import MMRank.LinearRankSum
/-! A rank lower bound for the full split-permutation flattening. -/
open scoped BigOperators
namespace M3Foundation
variable {K P Q S I : Type*} [Field K] [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

noncomputable def MatrixTape.splitLeft [DecidableEq Q] (T : MatrixTape K P Q S I) (i : I) :
    Matrix (P × Q × S) Q K :=
  fun x q => if x.2.1 = q then T.W i x.2.2 x.1 else 0

noncomputable def MatrixTape.splitRight [DecidableEq S] (T : MatrixTape K P Q S I) (i : I) :
    Matrix S (P × Q × S) K :=
  fun s x => if s = x.2.2 then T.U i x.1 x.2.1 else 0

theorem MatrixTape.split_apply [DecidableEq Q] [DecidableEq S]
    (T : MatrixTape K P Q S I) (i : I) (x y : P × Q × S) :
    (T.splitLeft i * T.V i * T.splitRight i) x y =
      T.U i y.1 y.2.1 * T.V i x.2.1 y.2.2 * T.W i x.2.2 x.1 := by
  simp [Matrix.mul_apply, MatrixTape.splitLeft, MatrixTape.splitRight, ite_mul, mul_ite]
  ring

theorem MatrixTape.BrentExact.split_sum_eq_one
    [DecidableEq P] [DecidableEq Q] [DecidableEq S]
    {T : MatrixTape K P Q S I} (h : T.BrentExact) :
    (∑ i, T.splitLeft i * T.V i * T.splitRight i) =
      1 := by
  ext x y
  simp only [Matrix.sum_apply, T.split_apply]
  rw [h y.1 y.2.1 x.2.1 y.2.2 x.2.2 x.1]
  simp [Matrix.one_apply, Prod.ext_iff, eq_comm]

theorem MatrixTape.BrentExact.split_rank_bound {T : MatrixTape K P Q S I}
    (h : T.BrentExact) :
    Fintype.card P * Fintype.card Q * Fintype.card S ≤ ∑ i, (T.V i).rank := by
  classical
  have hs := MMRank.matrix_rank_sum_le (fun i => T.splitLeft i * T.V i * T.splitRight i)
  rw [h.split_sum_eq_one, Matrix.rank_one] at hs
  rw [Fintype.card_prod, Fintype.card_prod, ← mul_assoc] at hs
  refine hs.trans (Finset.sum_le_sum (fun i _ => ?_))
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

#print axioms MatrixTape.BrentExact.split_sum_eq_one
#print axioms MatrixTape.BrentExact.split_rank_bound
end M3Foundation
