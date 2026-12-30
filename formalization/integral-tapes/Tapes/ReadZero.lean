module
public import Tapes.ReadBound

/-! The evaluation is zero on the relations contributed by the whole tensor. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Matrix
variable {n d : ℕ} {R : Type} [CommRing R]
namespace Normal
variable {P : Batch L n} {A : Chart L} {B : Chart (Red O)}
  (N : Normal O P A B) (f : L →+* R) (t : R)

theorem weighted (g : Ax → L) :
    ∑ a, f (g a) • (N.S.map f * (P.total a).map f * (N.Tᵀ).map f) =
      (N.S * P.slice g * N.Tᵀ).map f := by
  rw [P.slice_formula,Matrix.mul_sum,Matrix.sum_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul]
  ext i j
  simp only [Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum,map_mul,
    ← Matrix.map_mul (f:=f)]

theorem wh (g : Ax → L) :
    ∑ a, f (g a) • (N.S.map f * (P.total a).map f * (N.Tᵀ).map f) =
      (N.F.act (P.normed A g)).map f := by rw [N.weighted,N.act]

theorem read_zero {v : Raw L (Lane n) d} (h : Rel P.total v) :
    (N.reader f t).run f d v = 0 := by
  refine (N.reader f t).kill f _ ((N.Tᵀ).map f) ((N.S * P.slice A.q).map f)
    (by rw [← Matrix.map_mul,N.right_invertible]; simp) ?_ h
  intro b
  apply Test.annihilate
  · simp only [reader,Chart.forms,Chart.map_q,N.weighted,N.unit_pair]
    simp
  · simp only [reader,Chart.forms,Chart.map_r,Chart.map_y,add_smul,← smul_smul,sum_add_distrib,
      ← Finset.smul_sum,N.wh,N.testX]
    rfl
  · simp only [reader,Chart.forms,Chart.map_y,N.wh,N.testY]
    rfl
  · simp only [reader,Chart.forms,Chart.map_z,N.wh,N.testZ]
    rfl
  simp only [reader,N.testM,N.testJ,Matrix.mul_assoc,← Matrix.map_mul,N.inverse.2.1]
  simp
end Normal
end Tapes.Rect
